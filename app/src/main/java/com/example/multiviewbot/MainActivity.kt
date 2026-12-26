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
import android.webkit.WebResourceResponse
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
import java.io.ByteArrayInputStream
import java.io.ByteArrayOutputStream
import java.io.FilterInputStream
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
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicReferenceArray
import java.util.zip.GZIPInputStream
import kotlin.random.Random

data class ProxyItem(
    val host: String,
    val port: Int,
    val username: String? = null,
    val password: String? = null,
    val country: String = "US"
) {
    val hostPort: String get() = "$host:$port"
    fun toLine(): String = if (!username.isNullOrEmpty() && !password.isNullOrEmpty()) {
        "$host:$port:$username:$password"
    } else {
        "$host:$port"
    }
}

class MainActivity : AppCompatActivity() {

    private val tier1Set: Set<String> = setOf("US", "GB", "DE", "CA", "AU", "FR", "NL", "SE", "CH")
    private val tier1Countries = "US,GB,DE,CA,AU,FR,NL,SE,CH"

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
    private val cyclesPerRotation = 4
    private val maxServersTarget = 100

    private val webViews = mutableListOf<WebView>()
    private val screenLabels = mutableListOf<TextView>()
    private val handler = Handler(Looper.getMainLooper())
    private val proxyPool = Executors.newCachedThreadPool()
    private val singleExecutor = Executors.newSingleThreadExecutor()

    private val localServerSockets = arrayOfNulls<ServerSocket>(4)
    private val localProxyPorts = IntArray(4)
    private val screenProxies = AtomicReferenceArray<ProxyItem?>(4)
    private val screenCookies = Array(4) { ConcurrentHashMap<String, ConcurrentHashMap<String, String>>() }
    private val screenFailures = Array(4) { AtomicInteger(0) }
    private val screenSwitching = Array(4) { AtomicBoolean(false) }

    private val liveServers = CopyOnWriteArrayList<ProxyItem>()
    private val blockedServers: MutableSet<String> = Collections.newSetFromMap(ConcurrentHashMap())

    @Volatile private var isScanning = false
    @Volatile private var myRealIp = ""
    private var lastCountryCodes = tier1Countries
    private var lastCountryLabel = "Tier-1"

    private var isRunning = false
    private var cycleCount = 0
    private var currentProxyIndex = 0

    private lateinit var urlInput: EditText
    private lateinit var proxyInput: EditText
    private lateinit var autoClickCheck: CheckBox
    private lateinit var killSwitchCheck: CheckBox
    private lateinit var statusText: TextView
    private lateinit var settingsPanel: LinearLayout

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        startFourLocalProxyBridges()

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
            text = "FarApp Tier-1 4-IP"
            textSize = 17f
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

        val checkIpBtn = makeButton("Check 4 IPs", "#0EA5E9") {
            assignDistinctProxiesForAll4Screens(forceSync = true) { ok ->
                if (ok) {
                    webViews.forEachIndexed { idx, wv ->
                        handler.postDelayed({ wv.loadUrl("https://whoer.net") }, idx * 700L)
                    }
                }
            }
        }

        headerBar.addView(titleText)
        headerBar.addView(toggleBtn)
        headerBar.addView(checkIpBtn)

        settingsPanel = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            background = makeCardBg("#1E293B")
            setPadding(16, 16, 16, 16)
        }

        urlInput = EditText(this).apply {
            hint = "Target Direct Link paste karo..."
            setHintTextColor(Color.parseColor("#94A3B8"))
            setTextColor(Color.WHITE)
            background = makeCardBg("#0F172A")
            setPadding(18, 12, 18, 12)
            setSingleLine(true)
        }

        val vpnLabel = TextView(this).apply {
            text = "Tier-1 Locked VPN (US, GB, DE, CA, AU, FR, NL, SE, CH):"
            textSize = 11f
            setTextColor(Color.parseColor("#94A3B8"))
            setPadding(4, 8, 4, 6)
        }

        val countryRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }

        val btnUS = makeCountryBtn("USA", "#2563EB") { fetchAndTestVpnServers("US", "USA", false) }
        val btnUK = makeCountryBtn("UK", "#7C3AED") { fetchAndTestVpnServers("GB", "UK", false) }
        val btnDE = makeCountryBtn("DE", "#D97706") { fetchAndTestVpnServers("DE", "Germany", false) }
        val btnTier1 = makeCountryBtn("TIER-1 (100)", "#10B981") { fetchAndTestVpnServers(tier1Countries, "Tier-1", false) }

        countryRow.addView(btnUS)
        countryRow.addView(btnUK)
        countryRow.addView(btnDE)
        countryRow.addView(btnTier1)

        proxyInput = EditText(this).apply {
            hint = "Verified Tier-1 servers (Min 4 for 4 IPs)"
            setHintTextColor(Color.parseColor("#94A3B8"))
            setTextColor(Color.WHITE)
            textSize = 11f
            background = makeCardBg("#0F172A")
            setPadding(16, 10, 16, 10)
            minLines = 2
            maxLines = 3
            gravity = Gravity.TOP
        }

        val optionsRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, 6, 0, 4)
        }

        autoClickCheck = CheckBox(this).apply {
            text = "Auto-Click"
            textSize = 11f
            setTextColor(Color.parseColor("#E2E8F0"))
            isChecked = true
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
        }

        killSwitchCheck = CheckBox(this).apply {
            text = "IP Kill Switch"
            textSize = 11f
            setTextColor(Color.parseColor("#34D399"))
            isChecked = true
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
        }

        val clearBtn = makeButton("Phone VPN", "#475569") {
            proxyInput.setText("")
            liveServers.clear()
            blockedServers.clear()
            killSwitchCheck.isChecked = false
            for (i in 0 until 4) {
                screenProxies.set(i, null)
                screenCookies[i].clear()
                screenLabels.getOrNull(i)?.text = "S${i + 1}: Phone VPN Mode"
            }
            if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
                ProxyController.getInstance().clearProxyOverride(singleExecutor) {}
            }
            statusText.text = "Phone VPN Mode ON (Kill Switch OFF - device VPN check karo)"
        }

        optionsRow.addView(autoClickCheck)
        optionsRow.addView(killSwitchCheck)
        optionsRow.addView(clearBtn)

        val startStopBtn = makeButton("START TIER-1 BOT", "#3B82F6") { btn ->
            if (isRunning) {
                stopBot()
                btn.text = "START TIER-1 BOT"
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
        settingsPanel.addView(View(this).apply { layoutParams = LinearLayout.LayoutParams(1, 6) })
        settingsPanel.addView(proxyInput)
        settingsPanel.addView(optionsRow)
        settingsPanel.addView(startStopBtn)

        statusText = TextView(this).apply {
            text = "Kill Switch ON | TIER-1 (100) scan karke CHECK 4 IPS dabao"
            textSize = 11f
            setTextColor(Color.parseColor("#38BDF8"))
            setPadding(8, 8, 8, 8)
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
            val cell = LinearLayout(this).apply {
                orientation = LinearLayout.VERTICAL
                setBackgroundColor(Color.parseColor("#1E293B"))
            }
            val ipBadge = TextView(this).apply {
                text = "S${i + 1}: Protected (Waiting)"
                textSize = 9f
                setTextColor(Color.parseColor("#34D399"))
                setBackgroundColor(Color.parseColor("#020617"))
                setPadding(8, 4, 8, 4)
                setSingleLine(true)
            }
            val wv = createProtectedWebView(i).apply {
                layoutParams = LinearLayout.LayoutParams(
                    LinearLayout.LayoutParams.MATCH_PARENT,
                    0,
                    1f
                )
            }
            cell.addView(ipBadge)
            cell.addView(wv)
            val params = GridLayout.LayoutParams().apply {
                width = 0
                height = 0
                columnSpec = GridLayout.spec(GridLayout.UNDEFINED, 1f)
                rowSpec = GridLayout.spec(GridLayout.UNDEFINED, 1f)
                setMargins(4, 4, 4, 4)
            }
            gridLayout.addView(cell, params)
            screenLabels.add(ipBadge)
            webViews.add(wv)
        }

        rootLayout.addView(headerBar)
        rootLayout.addView(settingsPanel)
        rootLayout.addView(statusText)
        rootLayout.addView(gridLayout)
        setContentView(rootLayout)
    }

    private fun buildAntiDetectScript(country: String): String {
        val (tzName, tzOffset, langPrimary) = when (country.uppercase()) {
            "GB" -> Triple("Europe/London", 0, "en-GB")
            "DE" -> Triple("Europe/Berlin", -60, "de-DE")
            "CA" -> Triple("America/Toronto", 300, "en-CA")
            "AU" -> Triple("Australia/Sydney", -600, "en-AU")
            "FR" -> Triple("Europe/Paris", -60, "fr-FR")
            "NL" -> Triple("Europe/Amsterdam", -60, "nl-NL")
            "SE" -> Triple("Europe/Stockholm", -60, "sv-SE")
            "CH" -> Triple("Europe/Zurich", -60, "de-CH")
            else -> Triple("America/New_York", 300, "en-US")
        }
        return """
        (function() {
            if (window.__farAntiDetect) return;
            window.__farAntiDetect = true;
            const noop = function() { throw new Error('Disabled'); };
            window.RTCPeerConnection = noop;
            window.webkitRTCPeerConnection = noop;
            window.mozRTCPeerConnection = noop;
            window.RTCDataChannel = noop;
            if (navigator.mediaDevices) {
                navigator.mediaDevices.getUserMedia = function() { return Promise.reject('Blocked'); };
            }
            if (navigator.geolocation) {
                navigator.geolocation.getCurrentPosition = function(s, e) { if (e) e({ code: 1, message: 'Denied' }); };
                navigator.geolocation.watchPosition = function() { return 0; };
            }
            if (navigator.sendBeacon) {
                navigator.sendBeacon = function() { return true; };
            }
            Date.prototype.getTimezoneOffset = function() { return $tzOffset; };
            const origResolved = Intl.DateTimeFormat.prototype.resolvedOptions;
            Intl.DateTimeFormat.prototype.resolvedOptions = function() {
                const res = origResolved.apply(this, arguments);
                res.timeZone = '$tzName';
                return res;
            };
            const cores = [4, 6, 8][Math.floor(Math.random() * 3)];
            const mem = [4, 8][Math.floor(Math.random() * 2)];
            Object.defineProperty(navigator, 'hardwareConcurrency', { get: () => cores });
            Object.defineProperty(navigator, 'deviceMemory', { get: () => mem });
            Object.defineProperty(navigator, 'webdriver', { get: () => false });
            Object.defineProperty(navigator, 'language', { get: () => '$langPrimary' });
            Object.defineProperty(navigator, 'languages', { get: () => ['$langPrimary', 'en'] });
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

    private fun fetchRealIpIfNeeded() {
        if (myRealIp.isNotEmpty()) return
        try {
            val conn = URL("https://api.ipify.org").openConnection() as HttpURLConnection
            conn.connectTimeout = 3000
            conn.readTimeout = 3000
            myRealIp = conn.inputStream.bufferedReader().use { it.readText() }.trim()
        } catch (_: Exception) {}
    }

    private fun fetchAndTestVpnServers(countryCodes: String, label: String, isBackgroundRefill: Boolean) {
        if (isScanning) {
            if (!isBackgroundRefill) Toast.makeText(this, "Scan already running...", Toast.LENGTH_SHORT).show()
            return
        }
        isScanning = true
        lastCountryCodes = countryCodes
        lastCountryLabel = label
        val allowedSet: Set<String> = countryCodes.split(",")
            .map { it.trim().uppercase() }
            .filter { it in tier1Set }
            .toSet()

        if (!isBackgroundRefill) statusText.text = "Scanning Tier-1 $label servers..."

        proxyPool.execute {
            try {
                fetchRealIpIfNeeded()
                val rawSet = LinkedHashSet<String>()
                for (cc in allowedSet) {
                    val urls = listOf(
                        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=5000&country=$cc&ssl=yes&anonymity=elite,anonymous",
                        "https://api.proxyscrape.com/v2/?request=displayproxies&protocol=http&timeout=5000&country=$cc&ssl=all&anonymity=elite",
                        "https://www.proxy-list.download/api/v1/get?type=https&anon=elite&country=$cc",
                        "https://www.proxy-list.download/api/v1/get?type=https&anon=anonymous&country=$cc"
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
                        if (!isBackgroundRefill) statusText.text = "No Tier-1 $label servers found. Retry."
                        isScanning = false
                    }
                    return@execute
                }

                if (!isBackgroundRefill) {
                    runOnUiThread { statusText.text = "GeoIP-verifying ${candidates.size} Tier-1 servers..." }
                }

                val foundNow = CopyOnWriteArrayList<ProxyItem>()
                val testerPool = Executors.newFixedThreadPool(20)
                val latch = CountDownLatch(candidates.size)

                for (c in candidates) {
                    testerPool.execute {
                        try {
                            if (foundNow.size < maxServersTarget) {
                                val parts = c.split(":")
                                val baseItem = ProxyItem(parts[0], parts[1].toInt())
                                val verifiedCountry = testProxyHttpsAndCountry(baseItem, allowedSet)
                                if (verifiedCountry != null) {
                                    foundNow.add(baseItem.copy(country = verifiedCountry))
                                    if (!isBackgroundRefill) {
                                        runOnUiThread { statusText.text = "Tier-1 IPs: ${foundNow.size} / $maxServersTarget..." }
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
                        statusText.text = "Tier-1 Pool Ready | Live: ${liveServers.size} | Blocked: ${blockedServers.size}"
                        if (isRunning && !isBackgroundRefill) {
                            handler.removeCallbacksAndMessages(null)
                            handler.post(loopRunnable)
                        }
                    } else if (!isBackgroundRefill) {
                        statusText.text = "0 live Tier-1 $label servers right now. Retry TIER-1."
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

    private fun testProxyHttpsAndCountry(proxy: ProxyItem, allowedCountries: Set<String>): String? {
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
            if (n <= 0) return null
            val resp = String(buf, 0, n, Charsets.ISO_8859_1)
            if (!resp.contains("200")) return null
        } catch (_: Exception) {
            return null
        } finally {
            try { s?.close() } catch (_: Exception) {}
        }

        val javaProxy = Proxy(Proxy.Type.HTTP, InetSocketAddress(proxy.host, proxy.port))
        try {
            val conn = URL("http://ip-api.com/line/?fields=countryCode,query").openConnection(javaProxy) as HttpURLConnection
            conn.connectTimeout = 3500
            conn.readTimeout = 3500
            val lines = conn.inputStream.bufferedReader().use { it.readText() }.trim().lines()
            val cc = lines.getOrNull(0)?.trim()?.uppercase() ?: ""
            val exitIp = lines.getOrNull(1)?.trim() ?: ""
            if (myRealIp.isNotEmpty() && exitIp == myRealIp) return null
            if (cc.length == 2) return if (cc in allowedCountries) cc else null
        } catch (_: Exception) {}

        try {
            val conn = URL("https://ipinfo.io/country").openConnection(javaProxy) as HttpURLConnection
            conn.connectTimeout = 3500
            conn.readTimeout = 3500
            val cc = conn.inputStream.bufferedReader().use { it.readText() }.trim().uppercase()
            if (cc.length == 2 && cc in allowedCountries) return cc
        } catch (_: Exception) {}

        return null
    }

    private fun startFourLocalProxyBridges() {
        for (i in 0 until 4) {
            val slot = i
            proxyPool.execute {
                try {
                    val server = ServerSocket(0)
                    localServerSockets[slot] = server
                    localProxyPorts[slot] = server.localPort
                    if (slot == 0) lockWebViewFallbackBridge()
                    while (!server.isClosed) {
                        val client = server.accept()
                        proxyPool.execute { handleProxyClient(client, slot) }
                    }
                } catch (_: Exception) {}
            }
        }
    }

    private fun lockWebViewFallbackBridge() {
        val port0 = localProxyPorts[0]
        if (port0 > 0 && WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
            val cfg = ProxyConfig.Builder().addProxyRule("http://127.0.0.1:$port0").build()
            ProxyController.getInstance().setProxyOverride(cfg, singleExecutor) {}
        }
    }

    private fun handleProxyClient(client: Socket, slot: Int) {
        var upstream: Socket? = null
        try {
            val proxy = screenProxies.get(slot) ?: run { client.close(); return }
            client.soTimeout = 15000
            val clientIn = client.getInputStream()
            val headerBytes = readHttpHeaders(clientIn)
            if (headerBytes.isEmpty()) { client.close(); return }

            val headerStr = String(headerBytes, Charsets.ISO_8859_1)
            val lines = headerStr.split("\r\n")
            if (lines.isEmpty() || lines[0].isBlank()) { client.close(); return }

            val sb = StringBuilder()
            sb.append(lines[0]).append("\r\n")
            if (!proxy.username.isNullOrEmpty() && !proxy.password.isNullOrEmpty()) {
                val cred = "${proxy.username}:${proxy.password}"
                val b64 = Base64.encodeToString(cred.toByteArray(Charsets.UTF_8), Base64.NO_WRAP)
                sb.append("Proxy-Authorization: Basic ").append(b64).append("\r\n")
            }
            for (i in 1 until lines.size) {
                val ln = lines[i]
                if (ln.isEmpty()) break
                val lower = ln.lowercase()
                if (lower.startsWith("x-requested-with:") ||
                    lower.startsWith("x-forwarded-for:") ||
                    lower.startsWith("x-real-ip:") ||
                    lower.startsWith("via:") ||
                    lower.startsWith("proxy-authorization:")
                ) continue
                sb.append(ln).append("\r\n")
            }
            sb.append("\r\n")

            upstream = Socket()
            try {
                upstream.connect(InetSocketAddress(proxy.host, proxy.port), 9000)
            } catch (_: Exception) {
                reportScreenServerBlocked(slot, "Connect Fail")
                return
            }
            upstream.soTimeout = 15000

            val upOut = upstream.getOutputStream()
            upOut.write(sb.toString().toByteArray(Charsets.ISO_8859_1))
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

    private fun getBaseDomain(host: String): String {
        val clean = host.lowercase().trim()
        if (clean.matches(Regex("^\\d+\\.\\d+\\.\\d+\\.\\d+$"))) return clean
        val parts = clean.split(".")
        return if (parts.size >= 2) "${parts[parts.size - 2]}.${parts[parts.size - 1]}" else clean
    }

    private fun acceptLangForCountry(country: String): String = when (country.uppercase()) {
        "GB" -> "en-GB,en;q=0.9"
        "DE" -> "de-DE,de;q=0.9,en;q=0.8"
        "CA" -> "en-CA,en;q=0.9"
        "AU" -> "en-AU,en;q=0.9"
        "FR" -> "fr-FR,fr;q=0.9,en;q=0.8"
        "NL" -> "nl-NL,nl;q=0.9,en;q=0.8"
        "SE" -> "sv-SE,sv;q=0.9,en;q=0.8"
        "CH" -> "de-CH,de;q=0.9,en;q=0.8"
        else -> "en-US,en;q=0.9"
    }

    private fun killSwitchResponse(msg: String): WebResourceResponse {
        val html = "<html><body style='background:#0F172A;color:#34D399;font-family:sans-serif;padding:12px;font-size:12px;'>$msg</body></html>"
        return WebResourceResponse("text/html", "utf-8", 503, "Service Unavailable", emptyMap(), ByteArrayInputStream(html.toByteArray(Charsets.UTF_8)))
    }

    private fun fetchViaScreenProxy(slot: Int, request: WebResourceRequest): WebResourceResponse? {
        val proxy = screenProxies.get(slot)
        if (proxy == null) {
            return if (killSwitchCheck.isChecked) {
                if (request.isForMainFrame) killSwitchResponse("Kill Switch Active: Real IP Protected. Scan TIER-1 first.")
                else WebResourceResponse("text/plain", "utf-8", 503, "Blocked", emptyMap(), ByteArrayInputStream(ByteArray(0)))
            } else null
        }

        val port = localProxyPorts[slot]
        if (port <= 0) {
            return if (killSwitchCheck.isChecked) killSwitchResponse("Bridge starting...") else null
        }
        val initialUrl = request.url?.toString() ?: return null
        if (!initialUrl.startsWith("http://") && !initialUrl.startsWith("https://")) return null
        if (!request.method.equals("GET", ignoreCase = true)) return null

        var currentUrl = initialUrl
        var redirects = 0
        val localProxy = Proxy(Proxy.Type.HTTP, InetSocketAddress("127.0.0.1", port))
        val isMain = request.isForMainFrame

        while (redirects < 5) {
            var conn: HttpURLConnection? = null
            try {
                val urlObj = URL(currentUrl)
                val domain = getBaseDomain(urlObj.host)
                conn = urlObj.openConnection(localProxy) as HttpURLConnection
                conn.requestMethod = "GET"
                conn.instanceFollowRedirects = false
                conn.connectTimeout = if (isMain) 9000 else 3500
                conn.readTimeout = if (isMain) 12000 else 4500

                request.requestHeaders?.forEach { (k, v) ->
                    val lk = k.lowercase()
                    if (lk != "host" &&
                        lk != "accept-encoding" &&
                        lk != "connection" &&
                        lk != "cookie" &&
                        lk != "x-requested-with" &&
                        lk != "x-forwarded-for" &&
                        lk != "via" &&
                        lk != "x-real-ip" &&
                        lk != "accept-language"
                    ) {
                        conn.setRequestProperty(k, v)
                    }
                }
                conn.setRequestProperty("Accept-Encoding", "gzip")
                conn.setRequestProperty("Accept-Language", acceptLangForCountry(proxy.country))

                val jar = screenCookies[slot][domain]
                if (!jar.isNullOrEmpty()) {
                    conn.setRequestProperty("Cookie", jar.entries.joinToString("; ") { "${it.key}=${it.value}" })
                }

                val code = conn.responseCode

                conn.headerFields?.forEach { (k, v) ->
                    if (k != null && k.equals("set-cookie", ignoreCase = true) && !v.isNullOrEmpty()) {
                        val domainJar = screenCookies[slot].getOrPut(domain) { ConcurrentHashMap() }
                        v.forEach { rawCookie ->
                            val pair = rawCookie.substringBefore(";").trim()
                            val eq = pair.indexOf('=')
                            if (eq > 0) {
                                val cName = pair.substring(0, eq).trim()
                                val cVal = pair.substring(eq + 1).trim()
                                if (cName.isNotEmpty()) domainJar[cName] = cVal
                            }
                        }
                    }
                }

                if (isMain && (code == 402 || code == 407)) {
                    conn.disconnect()
                    reportScreenServerBlocked(slot, "HTTP $code")
                    return killSwitchResponse("Proxy ${proxy.hostPort} returned HTTP $code, switching...")
                }

                if (code in 300..399) {
                    val loc = conn.getHeaderField("Location")
                    conn.disconnect()
                    if (!loc.isNullOrBlank()) {
                        val nextUrl = URL(urlObj, loc).toString()
                        if (isMain) {
                            val escaped = nextUrl.replace("\\", "\\\\").replace("\"", "\\\"").replace("<", "\\u003c")
                            val html = "<html><head><script>window.location.replace(\"$escaped\");</script></head><body></body></html>"
                            return WebResourceResponse("text/html", "utf-8", 200, "OK", mapOf("Cache-Control" to "no-store"), ByteArrayInputStream(html.toByteArray(Charsets.UTF_8)))
                        } else {
                            currentUrl = nextUrl
                            redirects++
                            continue
                        }
                    }
                    return killSwitchResponse("Redirect failed")
                }

                val rawCt = conn.contentType ?: "text/html; charset=utf-8"
                val mimeType = rawCt.substringBefore(";").trim().ifEmpty { "text/html" }
                val encoding = if (rawCt.contains("charset=", ignoreCase = true)) {
                    rawCt.substringAfter("charset=").substringBefore(";").trim().ifEmpty { "utf-8" }
                } else "utf-8"

                val respHeaders = mutableMapOf<String, String>()
                conn.headerFields?.forEach { (k, v) ->
                    if (k != null && !v.isNullOrEmpty()) {
                        val lk = k.lowercase()
                        if (lk != "transfer-encoding" && lk != "content-encoding" && lk != "content-length" && lk != "set-cookie") {
                            respHeaders[k] = v.joinToString(", ")
                        }
                    }
                }

                val safeCode = if (code in 100..299 || code in 400..599) code else 200
                val safeReason = conn.responseMessage?.takeIf { it.isNotBlank() && it.all { ch -> ch.code in 32..126 } } ?: "OK"

                val rawStream = if (code >= 400) (conn.errorStream ?: ByteArrayInputStream(ByteArray(0))) else conn.inputStream
                val decodedStream: InputStream = if (conn.contentEncoding?.equals("gzip", ignoreCase = true) == true) {
                    GZIPInputStream(rawStream)
                } else rawStream

                val activeConn = conn
                val wrappedStream = object : FilterInputStream(decodedStream) {
                    override fun close() {
                        try { super.close() } finally { activeConn.disconnect() }
                    }
                }
                return WebResourceResponse(mimeType, encoding, safeCode, safeReason, respHeaders, wrappedStream)
            } catch (_: Exception) {
                try { conn?.disconnect() } catch (_: Exception) {}
                if (isMain) {
                    reportScreenServerBlocked(slot, "Timeout")
                    return killSwitchResponse("Proxy ${proxy.hostPort} slow, auto-switching...")
                }
                return WebResourceResponse("text/plain", "utf-8", 502, "Timeout", emptyMap(), ByteArrayInputStream(ByteArray(0)))
            }
        }
        return killSwitchResponse("Too many redirects")
    }

    private fun reportScreenServerBlocked(slot: Int, reason: String) {
        if (!isRunning) return
        val bad = screenProxies.get(slot) ?: return
        if (screenFailures[slot].incrementAndGet() < 2) return
        if (!screenSwitching[slot].compareAndSet(false, true)) return

        screenFailures[slot].set(0)
        blockedServers.add(bad.hostPort)
        val matches = liveServers.filter { it.hostPort == bad.hostPort }
        matches.forEach { liveServers.remove(it) }

        runOnUiThread {
            val snap = liveServers.toList()
            proxyInput.setText(snap.joinToString("\n") { it.toLine() })
            statusText.text = "S${slot + 1} Blocked (${bad.hostPort}: $reason) -> Switching | Live: ${snap.size}"

            if (snap.size < 6 && !isScanning) {
                fetchAndTestVpnServers(lastCountryCodes, lastCountryLabel, true)
            }

            val next = pickUnusedProxyForSlot(slot, snap)
            if (next != null) {
                screenProxies.set(slot, next)
                screenCookies[slot].clear()
                screenLabels[slot].text = "S${slot + 1} [${next.country}]: ${next.hostPort}"
                screenSwitching[slot].set(false)
                val targetUrl = normalizeUrl(urlInput.text.toString())
                if (targetUrl.isNotBlank() && isRunning) loadSingleScreen(slot, targetUrl)
            } else {
                screenProxies.set(slot, null)
                screenCookies[slot].clear()
                screenLabels[slot].text = "S${slot + 1}: Kill Switch (Rescanning)"
                screenSwitching[slot].set(false)
                statusText.text = "Pool empty! Scanning fresh Tier-1 $lastCountryLabel servers..."
                fetchAndTestVpnServers(lastCountryCodes, lastCountryLabel, false)
            }
        }
    }

    private fun pickUnusedProxyForSlot(slot: Int, snap: List<ProxyItem>): ProxyItem? {
        if (snap.isEmpty()) return null
        val inUse = (0 until 4).filter { it != slot }.mapNotNull { screenProxies.get(it)?.hostPort }.toSet()
        val unused = snap.firstOrNull { it.hostPort !in inUse }
        return unused ?: snap[Math.abs(currentProxyIndex++) % snap.size]
    }

    private fun assignDistinctProxiesForAll4Screens(forceSync: Boolean, onReady: (Boolean) -> Unit) {
        if (forceSync || liveServers.isEmpty()) syncProxiesFromInput()
        val snap = liveServers.toList()
        if (snap.isEmpty()) {
            for (i in 0 until 4) {
                screenProxies.set(i, null)
                screenCookies[i].clear()
                screenLabels[i].text = if (killSwitchCheck.isChecked) "S${i + 1}: Kill Switch ON" else "S${i + 1}: Phone VPN"
            }
            if (killSwitchCheck.isChecked) {
                lockWebViewFallbackBridge()
                statusText.text = "Kill Switch Blocked! Pehle TIER-1 scan karo ya proxies paste karo."
                Toast.makeText(this, "Kill Switch ON: Pehle proxies scan/paste karo!", Toast.LENGTH_SHORT).show()
                onReady(false)
            } else {
                if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
                    ProxyController.getInstance().clearProxyOverride(singleExecutor) {
                        runOnUiThread { onReady(true) }
                    }
                } else onReady(true)
            }
            return
        }

        val size = snap.size
        for (i in 0 until 4) {
            val p = snap[(Math.abs(currentProxyIndex) + i) % size]
            screenProxies.set(i, p)
            screenCookies[i].clear()
            screenFailures[i].set(0)
            screenLabels[i].text = "S${i + 1} [${p.country}]: ${p.hostPort}"
        }
        currentProxyIndex = (Math.abs(currentProxyIndex) + 4) % size

        if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE) && localProxyPorts[0] > 0) {
            val proxyConfig = ProxyConfig.Builder().addProxyRule("http://127.0.0.1:${localProxyPorts[0]}").build()
            ProxyController.getInstance().setProxyOverride(proxyConfig, singleExecutor) {
                runOnUiThread {
                    statusText.text = "4 Tier-1 IPs Active | Live: $size | Blocked: ${blockedServers.size} | Cycle: $cycleCount"
                    onReady(true)
                }
            }
        } else {
            runOnUiThread { onReady(true) }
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
            setPadding(18, 10, 18, 10)
            layoutParams = LinearLayout.LayoutParams(
                LinearLayout.LayoutParams.WRAP_CONTENT,
                LinearLayout.LayoutParams.WRAP_CONTENT
            ).apply { marginStart = 6 }
            setOnClickListener { onClick(this) }
        }
    }

    private fun syncProxiesFromInput() {
        val existingCountries = liveServers.associate { it.hostPort to it.country }
        val list = proxyInput.text.toString().lines()
            .map { it.trim() }
            .filter { it.isNotEmpty() && it.contains(":") }
            .mapNotNull { line ->
                val parts = line.split(":")
                val port = parts.getOrNull(1)?.toIntOrNull() ?: return@mapNotNull null
                val hp = "${parts[0]}:$port"
                val cc = existingCountries[hp] ?: "US"
                if (parts.size >= 4) ProxyItem(parts[0], port, parts[2], parts[3], cc)
                else ProxyItem(parts[0], port, country = cc)
            }
        liveServers.clear()
        liveServers.addAll(list)
    }

    private fun normalizeUrl(raw: String): String {
        val trimmed = raw.trim()
        return if (trimmed.startsWith("http://") || trimmed.startsWith("https://")) trimmed else "https://$trimmed"
    }

    private fun createProtectedWebView(slot: Int): WebView {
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
                override fun shouldInterceptRequest(view: WebView?, request: WebResourceRequest?): WebResourceResponse? {
                    if (request == null) return null
                    return fetchViaScreenProxy(slot, request) ?: super.shouldInterceptRequest(view, request)
                }

                override fun onPageStarted(view: WebView?, url: String?, favicon: Bitmap?) {
                    super.onPageStarted(view, url, favicon)
                    val cc = screenProxies.get(slot)?.country ?: "US"
                    view?.evaluateJavascript(buildAntiDetectScript(cc), null)
                }

                override fun onPageFinished(view: WebView?, url: String?) {
                    super.onPageFinished(view, url)
                    val title = view?.title?.lowercase() ?: ""
                    if (isRunning && (title.contains("attention required") || title.contains("just a moment"))) {
                        reportScreenServerBlocked(slot, "Challenge")
                        return
                    }
                    if (isRunning && autoClickCheck.isChecked && url != null && !url.contains("whoer.net")) {
                        view?.evaluateJavascript(autoInteractScript, null)
                    }
                }

                override fun onReceivedError(view: WebView?, request: WebResourceRequest?, error: WebResourceError?) {
                    super.onReceivedError(view, request, error)
                    if (isRunning && request?.isForMainFrame == true) {
                        reportScreenServerBlocked(slot, "Page Error")
                    }
                }
            }
        }
    }

    private fun wipeAllBrowserData() {
        CookieManager.getInstance().removeAllCookies(null)
        CookieManager.getInstance().flush()
        WebStorage.getInstance().deleteAllData()
        for (i in 0 until 4) screenCookies[i].clear()
        webViews.forEach { wv ->
            wv.clearCache(true)
            wv.clearHistory()
            wv.clearFormData()
        }
    }

    private fun loadSingleScreen(slot: Int, url: String) {
        val wv = webViews.getOrNull(slot) ?: return
        val cc = screenProxies.get(slot)?.country ?: "US"
        wv.settings.userAgentString = userAgents.random()
        val headers = mapOf(
            "Referer" to referers.random(),
            "Accept-Language" to acceptLangForCountry(cc)
        )
        wv.loadUrl(url, headers)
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

            if (cycleCount % cyclesPerRotation == 0) {
                assignDistinctProxiesForAll4Screens(forceSync = false) { ok ->
                    if (ok && isRunning) executeStaggeredCycle(targetUrl)
                }
            } else {
                statusText.text = "4 Tier-1 IPs Active | Live: ${liveServers.size} | Blocked: ${blockedServers.size} | Cycle: $cycleCount"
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
        for (i in 0 until 4) {
            val slot = i
            val currentDelay = delayMs
            handler.postDelayed({
                if (isRunning) loadSingleScreen(slot, url)
            }, currentDelay)
            delayMs += Random.nextLong(2500, 5000)
        }
    }

    private fun startBot() {
        if (urlInput.text.toString().trim().isEmpty()) {
            Toast.makeText(this, "Direct Link khali hai!", Toast.LENGTH_SHORT).show()
            return
        }
        syncProxiesFromInput()
        if (liveServers.isEmpty() && killSwitchCheck.isChecked) {
            Toast.makeText(this, "Kill Switch ON: Pehle TIER-1 scan karo ya proxies paste karo!", Toast.LENGTH_SHORT).show()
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
        for (i in 0 until 4) screenSwitching[i].set(false)
        handler.removeCallbacksAndMessages(null)
        statusText.text = "Stopped | Cycles: $cycleCount | Live: ${liveServers.size} | Blocked: ${blockedServers.size}"
    }

    override fun onDestroy() {
        super.onDestroy()
        stopBot()
        localServerSockets.forEach { try { it?.close() } catch (_: Exception) {} }
    }
}
