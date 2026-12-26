package com.example.multiviewbot

import android.graphics.Bitmap
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.webkit.CookieManager
import android.webkit.WebSettings
import android.webkit.WebStorage
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.Button
import android.widget.EditText
import android.widget.GridLayout
import android.widget.LinearLayout
import android.widget.TextView
import androidx.appcompat.app.AppCompatActivity
import androidx.webkit.ProxyConfig
import androidx.webkit.ProxyController
import androidx.webkit.WebViewFeature
import java.util.concurrent.Executors

class MainActivity : AppCompatActivity() {

    private val proxyList = listOf(
        Pair("Canada", "111.111.111.111:8080"),
        Pair("Germany", "222.222.222.222:8080"),
        Pair("USA", "333.333.333.333:8080")
    )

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

    private val reloadIntervalMs = 30000L
    private val cyclesPerProxy = 10

    private val webViews = mutableListOf<WebView>()
    private val handler = Handler(Looper.getMainLooper())
    private var isRunning = false
    private var cycleCount = 0
    private var currentProxyIndex = 0

    private lateinit var urlInput: EditText
    private lateinit var statusText: TextView

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        val rootLayout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }

        val controlBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(8, 8, 8, 8)
        }

        urlInput = EditText(this).apply {
            hint = "Direct Link paste karo..."
            layoutParams = LinearLayout.LayoutParams(0, LinearLayout.LayoutParams.WRAP_CONTENT, 1f)
            setSingleLine(true)
        }

        val startStopBtn = Button(this).apply {
            text = "Start"
            setOnClickListener {
                if (isRunning) {
                    stopBot()
                    text = "Start"
                } else {
                    startBot()
                    text = "Stop"
                }
            }
        }

        val checkIpBtn = Button(this).apply {
            text = "IP"
            setOnClickListener {
                webViews.firstOrNull()?.loadUrl("https://whoer.net")
            }
        }

        controlBar.addView(urlInput)
        controlBar.addView(startStopBtn)
        controlBar.addView(checkIpBtn)

        statusText = TextView(this).apply {
            text = "Status: Idle | Proxy: None"
            setPadding(12, 4, 12, 8)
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
                setMargins(3, 3, 3, 3)
            }
            gridLayout.addView(wv, params)
            webViews.add(wv)
        }

        rootLayout.addView(controlBar)
        rootLayout.addView(statusText)
        rootLayout.addView(gridLayout)
        setContentView(rootLayout)
    }

    private fun createProtectedWebView(): WebView {
        return WebView(this).apply {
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
            }
        }
    }

    private fun applyProxy(country: String, proxyHostPort: String, onReady: () -> Unit) {
        if (WebViewFeature.isFeatureSupported(WebViewFeature.PROXY_OVERRIDE)) {
            val proxyConfig = ProxyConfig.Builder()
                .addProxyRule(proxyHostPort)
                .addDirect()
                .build()

            ProxyController.getInstance().setProxyOverride(
                proxyConfig,
                Executors.newSingleThreadExecutor(),
                {
                    runOnUiThread {
                        statusText.text = "Status: Running | Proxy: $country ($proxyHostPort)"
                        onReady()
                    }
                }
            )
        } else {
            statusText.text = "Proxy Override not supported"
            onReady()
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
            val targetUrl = urlInput.text.toString().trim()
            if (targetUrl.isEmpty()) {
                statusText.text = "Pehle Direct Link enter karo!"
                isRunning = false
                return
            }
            if (cycleCount % cyclesPerProxy == 0) {
                val (country, proxy) = proxyList[currentProxyIndex % proxyList.size]
                currentProxyIndex++
                applyProxy(country, proxy) {
                    executeCycle(targetUrl)
                }
            } else {
                executeCycle(targetUrl)
            }
            cycleCount++
            handler.postDelayed(this, reloadIntervalMs)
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
        isRunning = true
        cycleCount = 0
        handler.post(loopRunnable)
    }

    private fun stopBot() {
        isRunning = false
        handler.removeCallbacks(loopRunnable)
        statusText.text = "Status: Stopped"
    }

    override fun onDestroy() {
        super.onDestroy()
        stopBot()
    }
}
