package com.example.multiviewbot

import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.drawable.GradientDrawable
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.util.Base64
import android.view.Gravity
import android.view.View
import android.view.WindowManager
import android.webkit.CookieManager
import android.webkit.WebResourceError
import android.webkit.WebResourceRequest
import android.webkit.WebSettings
import android.webkit.WebStorage
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.Button
import android.widget.CheckBox
import android.widget.EditText
import android.widget.GridLayout
import android.widget.LinearLayout
import android.widget.TextView
import android.widget.Toast
import androidx.appcompat.app.AppCompatActivity
import androidx.webkit.ProxyConfig
import androidx.webkit.ProxyController
import androidx.webkit.WebViewFeature
import java.io.ByteArrayOutputStream
import java.io.InputStream
import java.io.OutputStream
import java.net.HttpURLConnection
import java.net.InetSocketAddress
import java.net.ServerSocket
import java.net.Socket
import java.net.URL
import java.util.concurrent.CopyOnWriteArrayList
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import kotlin.random.Random

data class ProxyItem(
    val host: String,
    val port: Int,
    val username: String? = null,
    val password: String? = null
) {
    val hostPort: String get() = "$host:$port"
    fun toLine(): String = if (!username.isNullOrEmpty() && !password.isNullOrEmpty()) {
        "$host:$port:$username:$password"
    } else {
        "$host:$port"
    }
}

class MainActivity : AppCompatActivity() {

    private val userAgents = listOf(
        "Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.6478.122 Mobile Safari/537.36",
        "Mozilla/5.0 (Linux; Android 13; SM-S911B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/125.0.6422.165 Mobile Safari/537.36",
        "Mozilla/5.0 (Linux; Android 14; V2310) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.6478.71 Mobile Safari/537.36",
        "Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1",
        "Mozilla/5.0 (Linux; Android 12; Redmi Note 11) AppleWebKit/537.36 (KHTML, like Gecko) Firefox/126.0 Mobile",
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36 Edg/126.0.0.0"
    )

    private val antiDetectScript = """
        (function() {
            if (window.__farAntiDetect) return;
            window.__farAntiDetect = true;
            const noop = function() { throw new Error('WebRTC Disabled'); };
            window.RTCPeerConnection = noop;
            window.webkitRTCPeerConnection = noop;
            window.mozRTCPeerConnection = noop;
            if (navigator.mediaDevices) {
                navigator.mediaDevices.getUserMedia = function() { return Promise.reject('Blocked'); };
            }
            const cores = [4, 6, 8][Math.floor(Math.random() * 3)];
            const mem = [4, 8][Math.floor(Math.random() * 2)];
            Object.defineProperty(navigator, 'hardwareConcurrency', { get: () => cores });
            Object.defineProperty(navigator, 'deviceMemory', { get: () => mem });
            Object.defineProperty(navigator, 'webdriver', { get: () => false });
            Object.defineProperty(navigator, 'doNotTrack', { get: () => '1' });
            const origToDataURL = HTMLCanvasElement.prototype.toDataURL;
            HTMLCanvasElement.prototype.toDataURL = function(type) {
                const ctx = this.getContext('2d');
                if (ctx) {
                    ctx.fillStyle = 'rgba(' + Math.floor(Math.random()*255) + ',0,0,0.01)';
                    ctx.fillRect(0, 0, 1, 1);
                }
                return origToDataURL.apply(this, arguments);
            };
        })();
    """.trimIndent()

    private val autoInteractScript = """
        (function() {
            if (window.__farInteractDone) return;
            window.__farInteractDone = true;
            const delay = 5000 + Math.floor(Math.random() * 3000);
            setTimeout(() => {
                let scrolls = 0;
                const scrollTimer = setInterval(() => {
                    window.scrollBy({ top: 180 + Math.floor(Math.random() * 250), behavior: 'smooth' });
                    scrolls++;
                    if (scrolls >= 3) {
                        clearInterval(scrollTimer);
                        setTimeout(() => {
                            const targets = Array.from(document.querySelectorAll('a, button, [role="button"], input[type="submit"]'))
                                .filter(el => el.offsetParent !== null && el.getBoundingClientRect().width > 20);
                            if (targets.length > 0) {
                                const pick = targets[Math.floor(Math.random() * Math.min(targets.length, 6))];
                                pick.click();
                            } else {
                                document.body.click();
                            }
                        }, 1500);
                    }
                }, 1200);
            }, delay);
        })();
    """.trimIndent()

    private val reloadIntervalMs = 35000L
    private val cyclesPerProxy = 5

    private val webViews = mutableListOf<WebView>()
    private val handler = Handler(Looper.getMainLooper())
    private val proxyPool = Executors.newCachedThreadPool()
    private val singleExecutor = Executors.newSingleThreadExecutor()

    private var localServerSocket: ServerSocket? = null
    private var localProxyPort = 0

    @Volatile private var activeProxy: ProxyItem? = null
    @Volatile private var isScanning = false
    private var isRunning = false
    private var cycleCount = 0
    private var currentProxyIndex = 0
    private var parsedProxies = listOf<ProxyItem>()

    private lateinit var urlInput: EditText
    private lateinit var proxyInput: EditText
    private lateinit var autoClickCheck: CheckBox
    private lateinit var statusText: TextView
    private lateinit var settingsPanel: LinearLayout

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        startLocalProxyBridge()

        val rootLayout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#0F172A"))
            setPadding(16, 16, 16, 16)
        }

        val headerBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, 0, 0, 12)
        }

        val titleText = TextView(this).apply {
            text = "FarApp VPN Pro"
            textSize = 18f
            setTextColor(Color.parseColor("#F8FAFC"))
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
        }

        val toggleBtn = makeButton("Hide Panel", "#334155") { btn ->
            if (settingsPanel.visibility == View.VISIBLE) {
                settingsPanel.visibility = View.GONE
                btn.text = "Show Panel"
            } else {
                settingsPanel.visibility = View.VISIBLE
                btn.text = "Hide Panel"
            }
        }

        val checkIpBtn = makeButton("Check IP", "#0EA5E9") {
            applyCurrentProxyIfAny {
                webViews.firstOrNull()?.loadUrl("https://whoer.net")
            }
        }

        headerBar.addView(titleText)
        headerBar.addView(toggleBtn)
        headerBar.addView(checkIpBtn)

        settingsPanel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            background = makeCardBg("#1E293B")
            setPadding(18, 18, 18, 18)
        }

        urlInput = EditText(this).apply {
            hint = "Target Direct Link paste karo..."
            setHintTextColor(Color.parseColor("#94A3B8"))
            setTextColor(Color.WHITE)
            background = makeCardBg("#0F172A")
            setPadding(20, 14, 20, 14)
            setSingleLine(true)
        }

        // Built-in High CPM Country VPN Bar
        val vpnLabel = TextView(this).apply {
            text = "In-App High CPM VPN (Auto-Test Live Servers):"
            textSize = 12f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(4, 10, 4, 6)
        }

        val countryRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }

        val btnUS = makeCountryBtn("USA", "#2563EB") { fetchAndTestVpnServers("US", "USA") }
        val btnUK = makeCountryBtn("UK", "#7C3AED") { fetchAndTestVpnServers("GB", "UK") }
        val btnDE = makeCountryBtn("DE", "#D97706") { fetchAndTestVpnServers("DE", "Germany") }
        val btnAll = makeCountryBtn("ALL 3", "#10B981") { fetchAndTestVpnServers("US,GB,DE", "US/UK/DE") }

        countryRow.addView(btnUS)
        countryRow.addView(btnUK)
        countryRow.addView(btnDE)
        countryRow.addView(btnAll)

        proxyInput = EditText(this).apply {
            hint = "Live VPN servers yahan aayenge (ya apni proxies paste karo)"
            setHintTextColor(Color.parseColor("#94A3B8"))
            setTextColor(Color.WHITE)
            textSize = 12f
            background = makeCardBg("#0F172A")
            setPadding(18, 12, 18, 12)
            minLines = 2
            maxLines = 3
            gravity = Gravity.TOP
        }

        val optionsRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, 8, 0, 6)
        }

        autoClickCheck = CheckBox(this).apply {
            text = "Auto-Scroll & Click"
            setTextColor(Color.parseColor("#E2E8F0"))
            isChecked = true
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
        }

        val clearBtn = makeButton("Clear (Phone VPN)", "#475569") {
            proxyInput.setText("")
            activeProxy = null
            if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
                ProxyController.getInstance().clearProxyOverride(singleExecutor) {}
            }
            statusText.text = "Cleared! Direct / Phone VPN mode active."
        }

        optionsRow.addView(autoClickCheck)
        optionsRow.addView(clearBtn)

        val startStopBtn = makeButton("START BOT", "#3B82F6") { btn ->
            if (isRunning) {
                stopBot()
                btn.text = "START BOT"
                btn.background = makeCardBg("#3B82F6")
            } else {
                startBot()
                if (isRunning) {
                    btn.text = "STOP BOT"
                    btn.background = makeCardBg("#EF4444")
                }
            }
        }.apply {
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { topMargin = 6 }
        }

        settingsPanel.addView(urlInput)
        settingsPanel.addView(vpnLabel)
        settingsPanel.addView(countryRow)
        settingsPanel.addView(View(this).apply { layoutParams = LinearLayout.LayoutParams(1, 8) })
        settingsPanel.addView(proxyInput)
        settingsPanel.addView(optionsRow)
        settingsPanel.addView(startStopBtn)

        statusText = TextView(this).apply {
            text = "Status: Ready | Tap USA / UK / DE / ALL 3 to connect VPN"
            textSize = 12f
            setTextColor(Color.parseColor("#38BDF8"))
            setPadding(8, 10, 8, 10)
        }

        val gridLayout = GridLayout(this).apply {
            rowCount = 2
            columnCount = 2
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
        }

        for (i in 0 until 4) {
            val wv = createProtectedWebView()
            val params = GridLayout.LayoutParams().apply {
                width = 0
                height = 0
                columnSpec = GridLayout.spec(GridLayout.UNDEFINED, 1f)
                rowSpec = GridLayout.spec(GridLayout.UNDEFINED, 1f)
                setMargins(4, 4, 4, 4)
            }
            gridLayout.addView(wv, params)
            webViews.add(wv)
        }

        rootLayout.addView(headerBar)
        rootLayout.addView(settingsPanel)
        rootLayout.addView(statusText)
        rootLayout.addView(gridLayout)
        setContentView(rootLayout)
    }

    private fun makeCountryBtn(label: String, hex: String, onClick: () -> Unit): Button {
        return Button(this).apply {
            text = label
            textSize = 11f
            setTextColor(Color.WHITE)
            background = makeCardBg(hex)
            setPadding(8, 10, 8, 10)
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f).apply {
                setMargins(4, 0, 4, 0)
            }
            setOnClickListener { onClick() }
        }
    }

    // Fetch & live-test HTTPS CONNECT tunnel for US / UK / DE servers
    private fun fetchAndTestVpnServers(countryCodes: String, label: String) {
        if (isScanning) {
            Toast.makeText(this, "Already scanning servers...", Toast.LENGTH_SHORT).show()
            return
        }
        isScanning = true
        statusText.text = "Scanning & testing live $label HTTPS servers..."

        proxyPool.execute {
            try {
                val rawSet = LinkedHashSet<String>()
                val codes = countryCodes.split(",")
                for (cc in codes) {
                    val urls = listOf(
                        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=4000&country=$cc&ssl=yes&anonymity=all",
                        "https://www.proxy-list.download/api/v1/get?type=https&country=$cc"
                    )
                    for (u in urls) {
                        try {
                            val conn = URL(u).openConnection() as HttpURLConnection
                            conn.connectTimeout = 5000
                            conn.readTimeout = 5000
                            val text = conn.inputStream.bufferedReader().use { it.readText() }
                            text.lines().forEach { line ->
                                val clean = line.trim()
                                if (clean.matches(Regex("^\\d+\\.\\d+\\.\\d+\\.\\d+:\\d+$"))) {
                                    rawSet.add(clean)
                                }
                            }
                        } catch (_: Exception) {}
                    }
                }

                val candidates = rawSet.shuffled().take(60)
                if (candidates.isEmpty()) {
                    runOnUiThread {
                        statusText.text = "No $label servers returned. Try again or use Phone VPN."
                        isScanning = false
                    }
                    return@execute
                }

                runOnUiThread {
                    statusText.text = "Testing ${candidates.size} $label servers (HTTPS tunnel check)..."
                }

                val working = CopyOnWriteArrayList<ProxyItem>()
                val testerPool = Executors.newFixedThreadPool(15)
                val latch = CountDownLatch(candidates.size)

                for (c in candidates) {
                    testerPool.execute {
                        try {
                            if (working.size < 10) {
                                val parts = c.split(":")
                                val item = ProxyItem(parts[0], parts[1].toInt())
                                if (testProxyHttps(item)) {
                                    working.add(item)
                                    runOnUiThread {
                                        statusText.text = "Found ${working.size} LIVE $label servers..."
                                    }
                                }
                            }
                        } catch (_: Exception) {
                        } finally {
                            latch.countDown()
                        }
                    }
                }

                latch.await(15, TimeUnit.SECONDS)
                testerPool.shutdownNow()

                runOnUiThread {
                    isScanning = false
                    if (working.isNotEmpty()) {
                        proxyInput.setText(working.joinToString("\n") { it.toLine() })
                        currentProxyIndex = 0
                        statusText.text = "VPN Ready: ${working.size} LIVE $label servers loaded! Tap CHECK IP."
                    } else {
                        statusText.text = "0 live free $label servers right now. Try ALL 3 or Phone VPN."
                    }
                }
            } catch (e: Exception) {
                runOnUiThread {
                    isScanning = false
                    statusText.text = "Scan error. Check internet and retry."
                }
            }
        }
    }

    private fun testProxyHttps(proxy: ProxyItem): Boolean {
        var s: Socket? = null
        return try {
            s = Socket()
            s.connect(InetSocketAddress(proxy.host, proxy.port), 3500)
            s.soTimeout = 3500
            val out = s.getOutputStream()
            val authHeader = if (!proxy.username.isNullOrEmpty() && !proxy.password.isNullOrEmpty()) {
                val b64 = Base64.encodeToString("${proxy.username}:${proxy.password}".toByteArray(), Base64.NO_WRAP)
                "Proxy-Authorization: Basic $b64\r\n"
            } else ""
            val req = "CONNECT api.ipify.org:443 HTTP/1.1\r\nHost: api.ipify.org:443\r\n${authHeader}Connection: close\r\n\r\n"
            out.write(req.toByteArray(Charsets.ISO_8859_1))
            out.flush()
            val buf = ByteArray(128)
            val n = s.getInputStream().read(buf)
            if (n <= 0) return false
            val resp = String(buf, 0, n, Charsets.ISO_8859_1)
            resp.contains("200")
        } catch (_: Exception) {
            false
        } finally {
            try { s?.close() } catch (_: Exception) {}
        }
    }

    private fun startLocalProxyBridge() {
        proxyPool.execute {
            try {
                val server = ServerSocket(0)
                localServerSocket = server
                localProxyPort = server.localPort
                while (!server.isClosed) {
                    val client = server.accept()
                    proxyPool.execute { handleProxyClient(client) }
                }
            } catch (_: Exception) {}
        }
    }

    private fun handleProxyClient(client: Socket) {
        var upstream: Socket? = null
        try {
            val proxy = activeProxy ?: run { client.close(); return }
            client.soTimeout = 20000
            val clientIn = client.getInputStream()
            val headerBytes = readHttpHeaders(clientIn)
            if (headerBytes.isEmpty()) { client.close(); return }

            val headerStr = String(headerBytes, Charsets.ISO_8859_1)
            val firstLineEnd = headerStr.indexOf("\r\n")
            if (firstLineEnd <= 0) { client.close(); return }

            val outHeader = if (!proxy.username.isNullOrEmpty() && !proxy.password.isNullOrEmpty()) {
                val cred = "${proxy.username}:${proxy.password}"
                val b64 = Base64.encodeToString(cred.toByteArray(Charsets.UTF_8), Base64.NO_WRAP)
                headerStr.substring(0, firstLineEnd + 2) +
                    "Proxy-Authorization: Basic $b64\r\n" +
                    headerStr.substring(firstLineEnd + 2)
            } else {
                headerStr
            }

            upstream = Socket()
            upstream.connect(InetSocketAddress(proxy.host, proxy.port), 12000)
            upstream.soTimeout = 20000

            val upOut = upstream.getOutputStream()
            upOut.write(outHeader.toByteArray(Charsets.ISO_8859_1))
            upOut.flush()

            val upIn = upstream.getInputStream()
            val clientOut = client.getOutputStream()

            val t = proxyPool.submit { pipeStream(clientIn, upOut) }
            pipeStream(upIn, clientOut)
            t.cancel(true)
        } catch (_: Exception) {
        } finally {
            try { upstream?.close() } catch (_: Exception) {}
            try { client.close() } catch (_: Exception) {}
        }
    }

    private fun readHttpHeaders(input: InputStream): ByteArray {
        val baos = ByteArrayOutputStream()
        var state = 0
        while (baos.size() < 65536) {
            val b = input.read()
            if (b == -1) break
            baos.write(b)
            state = when {
                state == 0 && b == '\r'.code -> 1
                state == 1 && b == '\n'.code -> 2
                state == 2 && b == '\r'.code -> 3
                state == 3 && b == '\n'.code -> return baos.toByteArray()
                else -> 0
            }
        }
        return baos.toByteArray()
    }

    private fun pipeStream(input: InputStream, output: OutputStream) {
        val buf = ByteArray(8192)
        try {
            while (true) {
                val n = input.read(buf)
                if (n <= 0) break
                output.write(buf, 0, n)
                output.flush()
            }
        } catch (_: Exception) {}
    }

    private fun makeCardBg(hex: String): GradientDrawable {
        return GradientDrawable().apply {
            setColor(Color.parseColor(hex))
            cornerRadius = 18f
        }
    }

    private fun makeButton(label: String, hex: String, onClick: (Button) -> Unit): Button {
        return Button(this).apply {
            text = label
            textSize = 11f
            setTextColor(Color.WHITE)
            background = makeCardBg(hex)
            setPadding(20, 10, 20, 10)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { marginStart = 8 }
            setOnClickListener { onClick(this) }
        }
    }

    private fun parseProxies(): List<ProxyItem> {
        return proxyInput.text.toString().lines()
            .map { it.trim() }
            .filter { it.isNotEmpty() && it.contains(":") }
            .mapNotNull { line ->
                val parts = line.split(":")
                val port = parts.getOrNull(1)?.toIntOrNull() ?: return@mapNotNull null
                if (parts.size >= 4) {
                    ProxyItem(parts[0], port, parts[2], parts[3])
                } else {
                    ProxyItem(parts[0], port)
                }
            }
    }

    private fun normalizeUrl(raw: String): String {
        val trimmed = raw.trim()
        return if (trimmed.startsWith("http://") || trimmed.startsWith("https://")) trimmed else "https://$trimmed"
    }

    private fun createProtectedWebView(): WebView {
        return WebView(this).apply {
            setBackgroundColor(Color.parseColor("#1E293B"))
            settings.apply {
                javaScriptEnabled = true
                domStorageEnabled = true
                loadWithOverviewMode = true
                useWideViewPort = true
                cacheMode = WebSettings.LOAD_NO_CACHE
                userAgentString = userAgents.random()
            }
            webViewClient = object : WebViewClient() {
                override fun onPageStarted(view: WebView?, url: String?, favicon: Bitmap?) {
                    super.onPageStarted(view, url, favicon)
                    view?.evaluateJavascript(antiDetectScript, null)
                }

                override fun onPageFinished(view: WebView?, url: String?) {
                    super.onPageFinished(view, url)
                    if (isRunning && autoClickCheck.isChecked && url != null && !url.contains("whoer.net")) {
                        view?.evaluateJavascript(autoInteractScript, null)
                    }
                }

                override fun onReceivedError(
                    view: WebView?,
                    request: WebResourceRequest?,
                    error: WebResourceError?
                ) {
                    super.onReceivedError(view, request, error)
                    if (isRunning && request?.isForMainFrame == true && parsedProxies.size > 1) {
                        runOnUiThread {
                            statusText.text = "Server slow (${activeProxy?.hostPort}), switching next cycle..."
                        }
                        cycleCount = cyclesPerProxy - 1
                    }
                }
            }
        }
    }

    private fun applyCurrentProxyIfAny(onReady: () -> Unit) {
        parsedProxies = parseProxies()
        if (parsedProxies.isEmpty()) {
            activeProxy = null
            if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
                ProxyController.getInstance().clearProxyOverride(singleExecutor) {
                    runOnUiThread { onReady() }
                }
            } else {
                onReady()
            }
            return
        }
        val proxy = parsedProxies[currentProxyIndex % parsedProxies.size]
        applyProxy(proxy, onReady)
    }

    private fun applyProxy(proxy: ProxyItem, onReady: () -> Unit) {
        activeProxy = proxy
        if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE) && localProxyPort > 0) {
            val proxyConfig = ProxyConfig.Builder()
                .addProxyRule("http://127.0.0.1:$localProxyPort")
                .build()

            ProxyController.getInstance().setProxyOverride(
                proxyConfig,
                singleExecutor
            ) {
                runOnUiThread {
                    statusText.text = "Running | VPN: ${proxy.hostPort} | Cycle: $cycleCount"
                    onReady()
                }
            }
        } else {
            runOnUiThread {
                statusText.text = "VPN Bridge starting... try again"
                onReady()
            }
        }
    }

    private fun wipeAllBrowserData() {
        CookieManager.getInstance().removeAllCookies(null)
        CookieManager.getInstance().flush()
        WebStorage.getInstance().deleteAllData()
        webViews.forEach { wv ->
            wv.clearCache(true)
            wv.clearHistory()
            wv.clearFormData()
        }
    }

    private val loopRunnable = object : Runnable {
        override fun run() {
            if (!isRunning) return
            val rawUrl = urlInput.text.toString().trim()
            if (rawUrl.isEmpty()) {
                Toast.makeText(this@MainActivity, "Pehle Direct Link paste karo!", Toast.LENGTH_SHORT).show()
                stopBot()
                return
            }
            val targetUrl = normalizeUrl(rawUrl)

            parsedProxies = parseProxies()
            if (parsedProxies.isNotEmpty() && cycleCount % cyclesPerProxy == 0) {
                val proxy = parsedProxies[currentProxyIndex % parsedProxies.size]
                currentProxyIndex++
                applyProxy(proxy) {
                    executeCycle(targetUrl)
                }
            } else {
                statusText.text = "Running | VPN: ${activeProxy?.hostPort ?: "Direct/Phone VPN"} | Cycle: $cycleCount"
                executeCycle(targetUrl)
            }

            cycleCount++
            val randomDelay = reloadIntervalMs + Random.nextLong(0, 8000)
            handler.postDelayed(this, randomDelay)
        }
    }

    private fun executeCycle(url: String) {
        wipeAllBrowserData()
        webViews.forEach { wv ->
            wv.settings.userAgentString = userAgents.random()
            wv.loadUrl(url)
        }
    }

    private fun startBot() {
        if (urlInput.text.toString().trim().isEmpty()) {
            Toast.makeText(this, "Direct Link khali hai!", Toast.LENGTH_SHORT).show()
            return
        }
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        isRunning = true
        cycleCount = 0
        handler.post(loopRunnable)
    }

    private fun stopBot() {
        window.clearFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        isRunning = false
        handler.removeCallbacks(loopRunnable)
        statusText.text = "Status: Stopped | Total Cycles: $cycleCount"
    }

    override fun onDestroy() {
        super.onDestroy()
        stopBot()
        try { localServerSocket?.close() } catch (_: Exception) {}
    }
}
