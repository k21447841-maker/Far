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
import java.net.Proxy
import java.net.ServerSocket
import java.net.Socket
import java.net.URL
import java.util.Collections
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.CopyOnWriteArrayList
import java.util.concurrent.CountDownLatch
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicInteger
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

    private val referers = listOf(
        "https://www.google.com/",
        "https://m.facebook.com/",
        "https://t.co/",
        "https://www.youtube.com/",
        "https://www.reddit.com/",
        "https://www.bing.com/"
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
            Object.defineProperty(navigator, 'languages', { get: () => ['en-US', 'en'] });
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
            const delay = 5000 + Math.floor(Math.random() * 4000);
            setTimeout(() => {
                let scrolls = 0;
                const scrollTimer = setInterval(() => {
                    window.scrollBy({ top: 160 + Math.floor(Math.random() * 240), behavior: 'smooth' });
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
                }, 1300);
            }, delay);
        })();
    """.trimIndent()

    private val reloadIntervalMs = 45000L
    private val cyclesPerProxy = 4
    private val maxServersTarget = 100

    private val webViews = mutableListOf<WebView>()
    private val handler = Handler(Looper.getMainLooper())
    private val proxyPool = Executors.newCachedThreadPool()
    private val singleExecutor = Executors.newSingleThreadExecutor()

    private var localServerSocket: ServerSocket? = null
    private var localProxyPort = 0

    private val liveServers = CopyOnWriteArrayList<ProxyItem>()
    private val blockedServers: MutableSet<String> = Collections.newSetFromMap(ConcurrentHashMap())
    private val currentServerFailures = AtomicInteger(0)

    @Volatile private var activeProxy: ProxyItem? = null
    @Volatile private var isScanning = false
    @Volatile private var isSwitching = false
    private var lastCountryCodes = "US,GB,DE"
    private var lastCountryLabel = "US/UK/DE"

    private var isRunning = false
    private var cycleCount = 0
    private var currentProxyIndex = 0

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
            text = "FarApp AI VPN"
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

        val vpnLabel = TextView(this).apply {
            text = "Strict Tier-1 High CPM VPN (GeoIP Verified + Anti-Block):"
            textSize = 11f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(4, 10, 4, 6)
        }

        val countryRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }

        val btnUS = makeCountryBtn("USA", "#2563EB") { fetchAndTestVpnServers("US", "USA", false) }
        val btnUK = makeCountryBtn("UK", "#7C3AED") { fetchAndTestVpnServers("GB", "UK", false) }
        val btnDE = makeCountryBtn("DE", "#D97706") { fetchAndTestVpnServers("DE", "Germany", false) }
        val btnAll = makeCountryBtn("ALL 3 (100)", "#10B981") { fetchAndTestVpnServers("US,GB,DE", "US/UK/DE", false) }

        countryRow.addView(btnUS)
        countryRow.addView(btnUK)
        countryRow.addView(btnDE)
        countryRow.addView(btnAll)

        proxyInput = EditText(this).apply {
            hint = "Verified US/UK/DE servers yahan load honge"
            setHintTextColor(Color.parseColor("#94A3B8"))
            setTextColor(Color.WHITE)
            textSize = 11f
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

        val clearBtn = makeButton("Clear / Phone VPN", "#475569") {
            proxyInput.setText("")
            liveServers.clear()
            blockedServers.clear()
            activeProxy = null
            if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
                ProxyController.getInstance().clearProxyOverride(singleExecutor) {}
            }
            statusText.text = "Cleared! Direct / Phone VPN mode active."
        }

        optionsRow.addView(autoClickCheck)
        optionsRow.addView(clearBtn)

        val startStopBtn = makeButton("START AI BOT", "#3B82F6") { btn ->
            if (isRunning) {
                stopBot()
                btn.text = "START AI BOT"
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
            text = "Ready | Tap ALL 3 (100) for verified US/UK/DE IPs only"
            textSize = 11f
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
            textSize = 10f
            setTextColor(Color.WHITE)
            background = makeCardBg(hex)
            setPadding(6, 10, 6, 10)
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f).apply {
                setMargins(3, 0, 3, 0)
            }
            setOnClickListener { onClick() }
        }
    }

    private fun fetchAndTestVpnServers(countryCodes: String, label: String, isBackgroundRefill: Boolean) {
        if (isScanning) {
            if (!isBackgroundRefill) Toast.makeText(this, "Scan already running...", Toast.LENGTH_SHORT).show()
            return
        }
        isScanning = true
        lastCountryCodes = countryCodes
        lastCountryLabel = label
        val allowedSet = countryCodes.split(",").map { it.trim().uppercase() }.toSet()

        if (!isBackgroundRefill) {
            statusText.text = "Scanning & GeoIP-verifying $label servers..."
        }

        proxyPool.execute {
            try {
                val rawSet = LinkedHashSet<String>()
                for (cc in allowedSet) {
                    val urls = listOf(
                        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=5000&country=$cc&ssl=yes&anonymity=all",
                        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=5000&country=$cc&ssl=all&anonymity=elite",
                        "https://www.proxy-list.download/api/v1/get?type=https&country=$cc",
                        "https://www.proxy-list.download/api/v1/get?type=http&country=$cc"
                    )
                    for (u in urls) {
                        try {
                            val conn = URL(u).openConnection() as HttpURLConnection
                            conn.connectTimeout = 5000
                            conn.readTimeout = 5000
                            val text = conn.inputStream.bufferedReader().use { it.readText() }
                            text.lines().forEach { line ->
                                val clean = line.trim()
                                if (clean.matches(Regex("^\\d+\\.\\d+\\.\\d+\\.\\d+:\\d+$")) && !blockedServers.contains(clean)) {
                                    rawSet.add(clean)
                                }
                            }
                        } catch (_: Exception) {}
                    }
                }

                val candidates = rawSet.shuffled().take(250)
                if (candidates.isEmpty()) {
                    runOnUiThread {
                        if (!isBackgroundRefill) statusText.text = "No $label servers found. Try again."
                        isScanning = false
                    }
                    return@execute
                }

                if (!isBackgroundRefill) {
                    runOnUiThread {
                        statusText.text = "GeoIP-verifying ${candidates.size} $label servers..."
                    }
                }

                val foundNow = CopyOnWriteArrayList<ProxyItem>()
                val testerPool = Executors.newFixedThreadPool(20)
                val latch = CountDownLatch(candidates.size)

                for (c in candidates) {
                    testerPool.execute {
                        try {
                            if (foundNow.size < maxServersTarget) {
                                val parts = c.split(":")
                                val item = ProxyItem(parts[0], parts[1].toInt())
                                if (testProxyHttpsAndCountry(item, allowedSet)) {
                                    foundNow.add(item)
                                    if (!isBackgroundRefill) {
                                        runOnUiThread {
                                            statusText.text = "Verified $label IPs: ${foundNow.size} / $maxServersTarget..."
                                        }
                                    }
                                }
                            }
                        } catch (_: Exception) {
                        } finally {
                            latch.countDown()
                        }
                    }
                }

                latch.await(25, TimeUnit.SECONDS)
                testerPool.shutdownNow()

                runOnUiThread {
                    isScanning = false
                    if (foundNow.isNotEmpty()) {
                        if (!isBackgroundRefill) {
                            liveServers.clear()
                            currentProxyIndex = 0
                        }
                        foundNow.forEach { item ->
                            if (liveServers.none { it.hostPort == item.hostPort } && !blockedServers.contains(item.hostPort)) {
                                liveServers.add(item)
                            }
                        }
                        proxyInput.setText(liveServers.joinToString("\n") { it.toLine() })
                        statusText.text = "Verified $label Pool | Live: ${liveServers.size} | Blocked: ${blockedServers.size}"
                        if (isRunning && !isBackgroundRefill) {
                            handler.removeCallbacksAndMessages(null)
                            handler.post(loopRunnable)
                        }
                    } else if (!isBackgroundRefill) {
                        statusText.text = "0 real $label servers live right now. Try ALL 3 or Phone VPN."
                    }
                }
            } catch (_: Exception) {
                runOnUiThread {
                    isScanning = false
                    if (!isBackgroundRefill) statusText.text = "Scan error. Check internet and retry."
                }
            }
        }
    }

    private fun testProxyHttpsAndCountry(proxy: ProxyItem, allowedCountries: Set<String>): Boolean {
        var s: Socket? = null
        try {
            s = Socket()
            s.connect(InetSocketAddress(proxy.host, proxy.port), 3000)
            s.soTimeout = 3000
            val out = s.getOutputStream()
            val req = "CONNECT api.ipify.org:443 HTTP/1.1\r\nHost: api.ipify.org:443\r\nConnection: close\r\n\r\n"
            out.write(req.toByteArray(Charsets.ISO_8859_1))
            out.flush()
            val buf = ByteArray(128)
            val n = s.getInputStream().read(buf)
            if (n <= 0) return false
            val resp = String(buf, 0, n, Charsets.ISO_8859_1)
            if (!resp.contains("200")) return false
        } catch (_: Exception) {
            return false
        } finally {
            try { s?.close() } catch (_: Exception) {}
        }

        val javaProxy = Proxy(Proxy.Type.HTTP, InetSocketAddress(proxy.host, proxy.port))
        val geoUrls = listOf("http://ip-api.com/line/?fields=countryCode", "https://ipinfo.io/country")
        for (u in geoUrls) {
            try {
                val conn = URL(u).openConnection(javaProxy) as HttpURLConnection
                conn.connectTimeout = 3500
                conn.readTimeout = 3500
                val cc = conn.inputStream.bufferedReader().use { it.readText() }.trim().uppercase()
                if (cc.length == 2) return cc in allowedCountries
            } catch (_: Exception) {}
        }
        return false
    }

    private fun reportCurrentServerBlocked(reason: String) {
        if (!isRunning || isSwitching) return
        val bad = activeProxy ?: return

        val fails = currentServerFailures.incrementAndGet()
        if (fails < 3) return

        isSwitching = true
        currentServerFailures.set(0)
        blockedServers.add(bad.hostPort)
        liveServers.removeAll { it.hostPort == bad.hostPort }

        runOnUiThread {
            handler.removeCallbacksAndMessages(null)
            proxyInput.setText(liveServers.joinToString("\n") { it.toLine() })
            statusText.text = "Blocked (${bad.hostPort}: $reason) -> Switching... | Live: ${liveServers.size}"

            if (liveServers.size < 5 && !isScanning) {
                fetchAndTestVpnServers(lastCountryCodes, lastCountryLabel, true)
            }

            if (liveServers.isNotEmpty()) {
                val next = liveServers[currentProxyIndex % liveServers.size]
                currentProxyIndex++
                val targetUrl = normalizeUrl(urlInput.text.toString())
                applyProxy(next) {
                    isSwitching = false
                    executeStaggeredCycle(targetUrl)
                    handler.postDelayed(loopRunnable, reloadIntervalMs)
                }
            } else {
                isSwitching = false
                statusText.text = "All servers blocked! Scanning fresh $lastCountryLabel servers..."
                fetchAndTestVpnServers(lastCountryCodes, lastCountryLabel, false)
            }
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
            client.soTimeout = 15000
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
            try {
                upstream.connect(InetSocketAddress(proxy.host, proxy.port), 10000)
            } catch (_: Exception) {
                reportCurrentServerBlocked("Connect Fail")
                return
            }
            upstream.soTimeout = 15000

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

    private fun syncProxiesFromInput() {
        val list = proxyInput.text.toString().lines()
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
        liveServers.clear()
        liveServers.addAll(list)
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
                    val title = view?.title?.lowercase() ?: ""
                    if (isRunning && (title.contains("access denied") || title.contains("403 forbidden") || title.contains("attention required") || title.contains("just a moment"))) {
                        reportCurrentServerBlocked("Site Blocked")
                        return
                    }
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
                    if (isRunning && request?.isForMainFrame == true) {
                        reportCurrentServerBlocked("Page Error")
                    }
                }
            }
        }
    }

    private fun applyCurrentProxyIfAny(onReady: () -> Unit) {
        syncProxiesFromInput()
        if (liveServers.isEmpty()) {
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
        val proxy = liveServers[currentProxyIndex % liveServers.size]
        applyProxy(proxy, onReady)
    }

    private fun applyProxy(proxy: ProxyItem, onReady: () -> Unit) {
        activeProxy = proxy
        currentServerFailures.set(0)
        if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE) && localProxyPort > 0) {
            val proxyConfig = ProxyConfig.Builder()
                .addProxyRule("http://127.0.0.1:$localProxyPort")
                .build()

            ProxyController.getInstance().setProxyOverride(
                proxyConfig,
                singleExecutor
            ) {
                runOnUiThread {
                    statusText.text = "Active: ${proxy.hostPort} | Live: ${liveServers.size} | Blocked: ${blockedServers.size} | Cycle: $cycleCount"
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

            if (liveServers.isEmpty()) syncProxiesFromInput()

            if (liveServers.isNotEmpty() && cycleCount % cyclesPerProxy == 0) {
                val proxy = liveServers[currentProxyIndex % liveServers.size]
                currentProxyIndex++
                applyProxy(proxy) {
                    executeStaggeredCycle(targetUrl)
                }
            } else {
                statusText.text = "Active: ${activeProxy?.hostPort ?: "Direct/Phone VPN"} | Live: ${liveServers.size} | Blocked: ${blockedServers.size} | Cycle: $cycleCount"
                executeStaggeredCycle(targetUrl)
            }

            cycleCount++
            val randomDelay = reloadIntervalMs + Random.nextLong(0, 10000)
            handler.postDelayed(this, randomDelay)
        }
    }

    private fun executeStaggeredCycle(url: String) {
        wipeAllBrowserData()
        var delayMs = 0L
        webViews.forEach { wv ->
            val currentDelay = delayMs
            handler.postDelayed({
                if (isRunning) {
                    wv.settings.userAgentString = userAgents.random()
                    val headers = mapOf(
                        "Referer" to referers.random(),
                        "Accept-Language" to "en-US,en;q=0.9"
                    )
                    wv.loadUrl(url, headers)
                }
            }, currentDelay)
            delayMs += Random.nextLong(3000, 6000)
        }
    }

    private fun startBot() {
        if (urlInput.text.toString().trim().isEmpty()) {
            Toast.makeText(this, "Direct Link khali hai!", Toast.LENGTH_SHORT).show()
            return
        }
        syncProxiesFromInput()
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        isRunning = true
        cycleCount = 0
        handler.post(loopRunnable)
    }

    private fun stopBot() {
        window.clearFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        isRunning = false
        isSwitching = false
        handler.removeCallbacksAndMessages(null)
        statusText.text = "Stopped | Cycles: $cycleCount | Live: ${liveServers.size} | Blocked: ${blockedServers.size}"
    }

    override fun onDestroy() {
        super.onDestroy()
        stopBot()
        try { localServerSocket?.close() } catch (_: Exception) {}
    }
}
