package package com.soundmixer

import android.Manifest
import android.app.*
import android.content.*
import android.content.pm.ServiceInfo
import android.graphics.*
import android.graphics.drawable.GradientDrawable
import android.media.audiofx.AudioEffect
import android.media.audiofx.BassBoost
import android.media.audiofx.DynamicsProcessing
import android.media.audiofx.Visualizer
import android.content.res.ColorStateList
import android.media.MediaMetadata
import android.media.session.MediaController
import android.media.session.MediaSessionManager
import android.media.session.PlaybackState
import android.net.Uri
import android.os.*
import android.provider.Settings
import android.service.notification.NotificationListenerService
import android.text.TextUtils
import java.net.URL
import android.view.*
import android.view.inputmethod.EditorInfo
import android.widget.*
import kotlin.math.*

val BG = 0xFF07080D.toInt()
val GOLD = 0xFFF0C879.toInt()
val VIO = 0xFF8B7BFF.toInt()
val CYAN = 0xFF5FD4FF.toInt()
val TX = 0xFFECEAF4.toInt()
val MUTED = 0xFF8E8AA6.toInt()
val DARK = 0xFF1A1205.toInt()

object Engine {
    val freqs = DoubleArray(32) { 20.0 * 1000.0.pow(it / 31.0) }
    val bands = FloatArray(32)
    val level = FloatArray(32)
    val rep = FloatArray(6)
    var bass = 0f
    var gainDb = 0f
    var auto = false
    @Volatile var silent = true
    @Volatile var visOk = false
    @Volatile var note: String = "Waiting for sound…"
    var onChange: (() -> Unit)? = null

    private class Fx(val dp: DynamicsProcessing?, val bb: BassBoost?)
    private val lock = Any()
    private val visLock = Any()
    private val sessions = HashMap<Int, Fx>()
    private var vis: Visualizer? = null
    private var lastAuto = 0L
    private val groups = arrayOf(intArrayOf(0, 5), intArrayOf(6, 11), intArrayOf(12, 15), intArrayOf(16, 21), intArrayOf(22, 27), intArrayOf(28, 31))

    fun count(): Int = synchronized(lock) { sessions.size }

    private fun bassCurve(i: Int): Float =
        if (freqs[i] < 200) bass * 9f * (1f - (freqs[i] / 200).toFloat() * 0.6f) else 0f

    fun open(id: Int) {
        synchronized(lock) {
            if (sessions.containsKey(id)) return
            var dp: DynamicsProcessing? = null
            var bb: BassBoost? = null
            try {
                val cfg = DynamicsProcessing.Config.Builder(
                    DynamicsProcessing.VARIANT_FAVOR_FREQUENCY_RESOLUTION, 2,
                    true, 32, false, 0, false, 0, false
                ).build()
                val d = DynamicsProcessing(0, id, cfg)
                d.setEnabled(true)
                dp = d
            } catch (e: Throwable) { dp = null }
            try {
                val b = BassBoost(0, id)
                b.setEnabled(true)
                bb = b
            } catch (e: Throwable) { bb = null }
            if (dp == null && bb == null) return
            sessions[id] = Fx(dp, bb)
            apply()
        }
        attach()
        onChange?.invoke()
    }

    fun close(id: Int) {
        synchronized(lock) {
            val fx = sessions.remove(id)
            if (fx != null) {
                try { fx.dp?.release() } catch (e: Throwable) {}
                try { fx.bb?.release() } catch (e: Throwable) {}
            }
        }
        attach()
        onChange?.invoke()
    }

    fun closeAll() {
        val ids = synchronized(lock) { sessions.keys.toList() }
        for (id in ids) close(id)
        synchronized(visLock) {
            try { vis?.release() } catch (e: Throwable) {}
            vis = null
            visOk = false
        }
    }

    fun apply() {
        synchronized(lock) {
            for (fx in sessions.values) {
                try { fx.bb?.setStrength((bass * 1000).toInt().toShort()) } catch (e: Throwable) {}
                val dp = fx.dp ?: continue
                try {
                    for (c in 0 until 2) {
                        for (b in 0 until 32) {
                            val cut = min(20000.0, freqs[b] * 1.1178).toFloat()
                            dp.setPreEqBandByChannelIndex(c, b, DynamicsProcessing.EqBand(true, cut, bands[b] + bassCurve(b)))
                        }
                    }
                    dp.setInputGainAllChannelsTo(gainDb)
                } catch (e: Throwable) {}
            }
        }
    }

    fun reset() {
        for (i in 0 until 32) bands[i] = 0f
        apply()
    }

    fun attach() {
        val id = synchronized(lock) { sessions.keys.filter { it != 0 }.maxOrNull() ?: 0 }
        synchronized(visLock) {
            try { vis?.release() } catch (e: Throwable) {}
            vis = null
            visOk = false
            try {
                val v = Visualizer(id)
                v.setEnabled(false)
                v.setCaptureSize(Visualizer.getCaptureSizeRange()[1])
                v.setDataCaptureListener(object : Visualizer.OnDataCaptureListener {
                    override fun onWaveFormDataCapture(vz: Visualizer?, w: ByteArray?, sr: Int) {}
                    override fun onFftDataCapture(vz: Visualizer?, fft: ByteArray?, sr: Int) {
                        if (fft != null) onFft(fft, sr)
                    }
                }, 10000, false, true)
                v.setEnabled(true)
                vis = v
                visOk = true
            } catch (e: Throwable) { vis = null }
        }
    }

    private fun onFft(fft: ByteArray, sr: Int) {
        val n = fft.size
        val half = n / 2
        val hz = sr / 1000.0 / n
        if (hz <= 0.0) return
        val db = FloatArray(32)
        for (i in 0 until 32) {
            val lo = max(1, floor(freqs[i] / 1.125 / hz).toInt())
            val hi = max(lo, ceil(freqs[i] * 1.125 / hz).toInt())
            var s = 0.0
            var c = 0
            var k = lo
            while (k <= hi && k < half) {
                val re = fft[2 * k].toInt()
                val im = fft[2 * k + 1].toInt()
                s += (re * re + im * im).toDouble()
                c++
                k++
            }
            val p = if (c > 0) s / c else 0.0
            level[i] = sqrt(p).toFloat()
            db[i] = (10 * log10(p + 1e-6)).toFloat()
        }
        analyze(db)
    }

    private fun analyze(db: FloatArray) {
        var m = 0f
        for (i in 4..27) m += db[i]
        if (m / 24f < 3f) { silent = true; note = "Waiting for sound…"; return }
        silent = false
        val pre = FloatArray(32) { db[it] - (bands[it] + bassCurve(it)) }
        var sx = 0.0; var sy = 0.0; var sxx = 0.0; var sxy = 0.0; var c = 0
        for (i in 4..29) {
            val x = log2(freqs[i])
            sx += x; sy += pre[i]; sxx += x * x; sxy += x * pre[i]; c++
        }
        val b = (c * sxy - sx * sy) / (c * sxx - sx * sx)
        val a = (sy - b * sx) / c
        val res = FloatArray(32) { if (it < 3 || it > 30) 0f else (pre[it] - (a + b * log2(freqs[it]))).toFloat() }
        for (g in 0 until 6) {
            var s = 0f
            val lo = groups[g][0]
            val hi = groups[g][1]
            for (i in lo..hi) s += res[i]
            rep[g] = s / (hi - lo + 1)
        }
        val iss = issues()
        note = if (iss.isEmpty()) "Sounds balanced" else "Hearing: " + iss.joinToString(", ")
        if (!auto) return
        val now = SystemClock.uptimeMillis()
        if (now - lastAuto < 250) return
        lastAuto = now
        val t = FloatArray(32)
        var av = 0f
        for (i in 0 until 32) {
            var s = 0f
            var cnt = 0
            for (k in i - 2..i + 2) if (k in 0..31) { s += res[k]; cnt++ }
            val r = s / cnt
            val m2 = max(0f, abs(r) - 3f)
            var tg = if (r > 0) -min(6f, m2 * 0.6f) else min(3f, m2 * 0.4f)
            if (r > 0 && freqs[i] > 2500 && freqs[i] < 7500) tg *= 1.3f
            t[i] = tg
            av += tg
        }
        av /= 32f
        for (i in 0 until 32) bands[i] = (bands[i] + (t[i] - av - bands[i]) * 0.15f).coerceIn(-12f, 12f)
        apply()
    }

    fun issues(): List<String> {
        val o = ArrayList<String>()
        if (rep[2] > 4) o.add("muddy low-mids")
        if (rep[4] > 4) o.add("harsh highs")
        if (rep[1] > 5) o.add("boomy bass")
        if (rep[1] < -5) o.add("thin bass")
        if (rep[5] < -6) o.add("dull top end")
        if (rep[3] < -4) o.add("buried mids")
        return o
    }
}

class MediaListener : NotificationListenerService()

class SessionReceiver : BroadcastReceiver() {
    override fun onReceive(c: Context, i: Intent) {
        val id = i.getIntExtra(AudioEffect.EXTRA_AUDIO_SESSION, -1)
        if (id < 0) return
        if (i.action == AudioEffect.ACTION_OPEN_AUDIO_EFFECT_CONTROL_SESSION) Engine.open(id) else Engine.close(id)
    }
}

class MixerService : Service() {
    private val rx = SessionReceiver()
    override fun onBind(i: Intent?): IBinder? = null
    override fun onStartCommand(i: Intent?, f: Int, s: Int): Int = START_STICKY

    override fun onCreate() {
        super.onCreate()
        val nm = getSystemService(NotificationManager::class.java)
        nm.createNotificationChannel(NotificationChannel("mix", "Sound Mixer", NotificationManager.IMPORTANCE_LOW))
        val n = Notification.Builder(this, "mix")
            .setContentTitle("Sound Mixer is on")
            .setSmallIcon(android.R.drawable.ic_media_play)
            .build()
        if (Build.VERSION.SDK_INT >= 29) startForeground(1, n, ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PLAYBACK)
        else startForeground(1, n)
        val f = IntentFilter()
        f.addAction(AudioEffect.ACTION_OPEN_AUDIO_EFFECT_CONTROL_SESSION)
        f.addAction(AudioEffect.ACTION_CLOSE_AUDIO_EFFECT_CONTROL_SESSION)
        if (Build.VERSION.SDK_INT >= 33) registerReceiver(rx, f, Context.RECEIVER_EXPORTED) else registerReceiver(rx, f)
        Engine.open(0)
    }

    override fun onDestroy() {
        try { unregisterReceiver(rx) } catch (e: Throwable) {}
        Engine.closeAll()
        super.onDestroy()
    }
}

class KnobView(c: Context, private val def: Float, private val fmt: (Float) -> String, private val cb: (Float) -> Unit) : View(c) {
    var v = def
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private var x0 = 0f
    private var y0 = 0f
    private var v0 = 0f
    private var t0 = 0L
    private var tap = 0L
    private var moved = false

    fun set(nv: Float) { v = nv.coerceIn(0f, 1f); cb(v); invalidate() }

    override fun onMeasure(w: Int, h: Int) {
        val s = (132 * d).toInt()
        setMeasuredDimension(s, s)
    }

    override fun onDraw(cv: Canvas) {
        val cx = width / 2f
        val cy = height / 2f
        val r = width / 2f - 8 * d
        val oval = RectF(cx - r, cy - r, cx + r, cy + r)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 6 * d
        p.strokeCap = Paint.Cap.ROUND
        p.color = 0x22FFFFFF
        cv.drawArc(oval, 135f, 270f, false, p)
        p.color = GOLD
        cv.drawArc(oval, 135f, 270f * v, false, p)
        p.style = Paint.Style.FILL
        p.color = 0xFF1B1930.toInt()
        cv.drawCircle(cx, cy, r * 0.78f, p)
        val a = Math.toRadians((135 + 270 * v).toDouble())
        p.style = Paint.Style.STROKE
        p.strokeWidth = 4 * d
        p.color = GOLD
        cv.drawLine(cx + (cos(a) * r * 0.5).toFloat(), cy + (sin(a) * r * 0.5).toFloat(),
            cx + (cos(a) * r * 0.72).toFloat(), cy + (sin(a) * r * 0.72).toFloat(), p)
        p.style = Paint.Style.FILL
        p.color = TX
        p.textSize = 17 * d
        p.textAlign = Paint.Align.CENTER
        cv.drawText(fmt(v), cx, cy + 6 * d, p)
    }

    override fun onTouchEvent(e: MotionEvent): Boolean {
        when (e.action) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                x0 = e.x; y0 = e.y; v0 = v; moved = false; t0 = e.eventTime
            }
            MotionEvent.ACTION_MOVE -> {
                val dv = ((y0 - e.y) + (e.x - x0)) / (200 * d)
                if (abs(dv) > 0.02f) moved = true
                v = (v0 + dv).coerceIn(0f, 1f)
                cb(v); invalidate()
            }
            MotionEvent.ACTION_UP -> {
                if (!moved && e.eventTime - t0 < 250) {
                    if (e.eventTime - tap < 350) set(def)
                    tap = e.eventTime
                }
            }
        }
        return true
    }
}

class SpectrumView(c: Context) : View(c) {
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val disp = FloatArray(32)

    override fun onDraw(cv: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        p.shader = LinearGradient(0f, h, 0f, 0f, intArrayOf(CYAN, VIO, GOLD), floatArrayOf(0f, 0.6f, 1f), Shader.TileMode.CLAMP)
        val bw = w / 32
        for (i in 0 until 32) {
            val db = 20 * log10(Engine.level[i] + 0.05f)
            val tgt = ((db + 10) / 50f).coerceIn(0f, 1f)
            disp[i] = if (tgt > disp[i]) tgt else disp[i] * 0.88f + tgt * 0.12f
            val bh = max(3 * d, disp[i] * (h - 8 * d))
            cv.drawRoundRect(i * bw + bw * 0.15f, h - bh, i * bw + bw * 0.85f, h, bw * 0.2f, bw * 0.2f, p)
        }
        p.shader = null
    }
}

class EqView(c: Context, private val onUser: () -> Unit) : View(c) {
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private var act = -1

    private fun top(row: Int) = row * height / 2f + 24 * d
    private fun bot(row: Int) = (row + 1) * height / 2f - 26 * d
    private fun lab(f: Double): String =
        if (f < 1000) f.roundToInt().toString() else if (f < 10000) String.format("%.1fk", f / 1000) else (f / 1000).roundToInt().toString() + "k"

    override fun onDraw(cv: Canvas) {
        val colW = width / 16f
        for (row in 0..1) {
            p.style = Paint.Style.FILL
            p.color = MUTED
            p.textSize = 11 * d
            p.textAlign = Paint.Align.LEFT
            cv.drawText(if (row == 0) "20 – 570 Hz" else "700 Hz – 20 kHz", 8 * d, row * height / 2f + 16 * d, p)
            val y0 = top(row)
            val y1 = bot(row)
            val yc = (y0 + y1) / 2
            for (col in 0 until 16) {
                val i = row * 16 + col
                val cx = (col + 0.5f) * colW
                p.style = Paint.Style.STROKE
                p.strokeWidth = 4 * d
                p.strokeCap = Paint.Cap.ROUND
                p.color = 0x22FFFFFF
                cv.drawLine(cx, y0, cx, y1, p)
                val y = y0 + (12 - Engine.bands[i]) / 24f * (y1 - y0)
                p.color = CYAN
                cv.drawLine(cx, yc, cx, y, p)
                p.style = Paint.Style.FILL
                p.color = TX
                cv.drawRoundRect(cx - 9 * d, y - 4 * d, cx + 9 * d, y + 4 * d, 4 * d, 4 * d, p)
                p.color = MUTED
                p.textSize = 9 * d
                p.textAlign = Paint.Align.CENTER
                cv.drawText(lab(Engine.freqs[i]), cx, y1 + 20 * d, p)
            }
        }
    }

    private fun setFrom(y: Float) {
        val row = act / 16
        val y0 = top(row)
        val y1 = bot(row)
        val nv = (((12 - (y - y0) / (y1 - y0) * 24f) * 2).roundToInt() / 2f).coerceIn(-12f, 12f)
        if (nv != Engine.bands[act]) { Engine.bands[act] = nv; Engine.apply(); invalidate() }
    }

    override fun onTouchEvent(e: MotionEvent): Boolean {
        parent?.requestDisallowInterceptTouchEvent(true)
        when (e.action) {
            MotionEvent.ACTION_DOWN -> {
                val row = if (e.y < height / 2f) 0 else 1
                val col = (e.x / (width / 16f)).toInt().coerceIn(0, 15)
                act = row * 16 + col
                onUser()
                setFrom(e.y)
            }
            MotionEvent.ACTION_MOVE -> if (act >= 0) setFrom(e.y)
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> act = -1
        }
        return true
    }
}

class MainActivity : Activity() {
    private val ui = Handler(Looper.getMainLooper())
    private val d by lazy { resources.displayMetrics.density }
    private lateinit var pages: Array<View>
    private lateinit var tabs: Array<TextView>
    private lateinit var spec: SpectrumView
    private lateinit var eqv: EqView
    private lateinit var kB: KnobView
    private lateinit var kV: KnobView
    private lateinit var st: TextView
    private lateinit var an: TextView
    private lateinit var eqSt: TextView
    private lateinit var mM: TextView
    private lateinit var mA: TextView
    private lateinit var log: LinearLayout
    private lateinit var logSv: ScrollView
    private var tab = 0
    private var ctl: MediaController? = null
    private var lastPoll = 0L
    private var artKey = ""
    private var seeking = false
    private lateinit var artIv: ImageView
    private lateinit var songTv: TextView
    private lateinit var artistTv: TextView
    private lateinit var timeTv: TextView
    private lateinit var seekBar: SeekBar
    private lateinit var playTv: TextView
    private lateinit var allowTv: TextView

    private val loop = object : Runnable {
        override fun run() {
            if (tab == 0) { spec.invalidate(); updateMedia() }
            if (tab == 1) eqv.invalidate()
            val note = if (Engine.visOk) Engine.note else "Spectrum and Auto need the Record audio permission and a playing song."
            st.text = "Players connected: " + Engine.count() + "\n" + note
            eqSt.text = if (Engine.auto) "Auto: " + note else "Manual: drag the bands."
            an.text = note
            ui.postDelayed(this, 80)
        }
    }

    private fun dp(x: Int) = (x * d).toInt()
    private fun tv(t: String, sz: Float, col: Int): TextView {
        val v = TextView(this)
        v.text = t; v.textSize = sz; v.setTextColor(col)
        return v
    }
    private fun bg(col: Int, r: Int): GradientDrawable {
        val g = GradientDrawable()
        g.setColor(col); g.cornerRadius = r * d
        return g
    }
    private fun lp(w: Int, h: Int, wt: Float = 0f) = LinearLayout.LayoutParams(w, h, wt)

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        window.statusBarColor = BG
        window.navigationBarColor = 0xFF0C0D14.toInt()
        val need = ArrayList<String>()
        if (Build.VERSION.SDK_INT >= 33) need.add(Manifest.permission.POST_NOTIFICATIONS)
        need.add(Manifest.permission.RECORD_AUDIO)
        requestPermissions(need.toTypedArray(), 1)
        startForegroundService(Intent(this, MixerService::class.java))
        build()
        loop.run()
    }

    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        Engine.attach()
    }

    override fun onDestroy() {
        ui.removeCallbacks(loop)
        super.onDestroy()
    }

    private fun build() {
        val root = LinearLayout(this)
        root.orientation = LinearLayout.VERTICAL
        root.setBackgroundColor(BG)
        val frame = FrameLayout(this)
        root.addView(frame, lp(-1, 0, 1f))
        pages = arrayOf(mixerPage(), eqPage(), aiPage())
        for (pg in pages) frame.addView(pg, FrameLayout.LayoutParams(-1, -1))
        val nav = LinearLayout(this)
        nav.setBackgroundColor(0xFF0C0D14.toInt())
        nav.setPadding(dp(8), dp(6), dp(8), dp(8))
        val names = arrayOf("Mixer", "Equalizer", "AI")
        tabs = Array(3) { i ->
            val t = tv(names[i], 14f, MUTED)
            t.gravity = Gravity.CENTER
            t.setPadding(0, dp(12), 0, dp(12))
            t.setOnClickListener { show(i) }
            t
        }
        for (t in tabs) nav.addView(t, lp(0, -2, 1f))
        root.addView(nav, lp(-1, -2))
        setContentView(root)
        show(0)
        setAuto(false)
    }

    private fun show(i: Int) {
        tab = i
        for (k in 0..2) {
            pages[k].visibility = if (k == i) View.VISIBLE else View.GONE
            tabs[k].setTextColor(if (k == i) GOLD else MUTED)
            tabs[k].background = if (k == i) bg(0x1AF0C879, 14) else null
        }
    }

    private fun mixerPage(): View {
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        c.setPadding(dp(16), dp(16), dp(16), dp(8))
        c.addView(tv("Sound Mixer", 28f, GOLD))
        st = tv("", 13f, MUTED)
        st.setPadding(0, dp(4), 0, dp(12))
        c.addView(st)
        spec = SpectrumView(this)
        spec.background = bg(0x14FFFFFF, 20)
        c.addView(spec, lp(-1, dp(150)))
        kB = KnobView(this, 0f, { "${(it * 100).roundToInt()}%" }) { Engine.bass = it; Engine.apply() }
        kV = KnobView(this, 0.5f, { "${((it - 0.5f) * 24).roundToInt()} dB" }) { Engine.gainDb = (it - 0.5f) * 24f; Engine.apply() }
        fun col(k: View, name: String): LinearLayout {
            val l = LinearLayout(this)
            l.orientation = LinearLayout.VERTICAL
            l.gravity = Gravity.CENTER_HORIZONTAL
            l.addView(k)
            val t = tv(name, 14f, TX)
            t.setPadding(0, dp(8), 0, 0)
            l.addView(t)
            return l
        }
        val kr = LinearLayout(this)
        kr.setPadding(0, dp(24), 0, 0)
        kr.addView(col(kB, "Bass Booster"), lp(0, -2, 1f))
        kr.addView(col(kV, "Volume Gain"), lp(0, -2, 1f))
        c.addView(kr)
        val ml = lp(-1, -2)
        ml.topMargin = dp(20)
        c.addView(mediaCard(), ml)
        val sv = ScrollView(this)
        sv.addView(c)
        return sv
    }

    private fun mediaCard(): View {
        val card = LinearLayout(this)
        card.orientation = LinearLayout.VERTICAL
        card.background = bg(0x14FFFFFF, 20)
        card.setPadding(dp(12), dp(12), dp(12), dp(12))
        allowTv = tv("Payagan ang song info (Notification access)", 13f, DARK)
        allowTv.gravity = Gravity.CENTER
        allowTv.setPadding(dp(10), dp(10), dp(10), dp(10))
        allowTv.background = bg(GOLD, 12)
        allowTv.visibility = View.GONE
        allowTv.setOnClickListener { startActivity(Intent(Settings.ACTION_NOTIFICATION_LISTENER_SETTINGS)) }
        val al = lp(-1, -2)
        al.bottomMargin = dp(10)
        card.addView(allowTv, al)
        val top = LinearLayout(this)
        top.gravity = Gravity.CENTER_VERTICAL
        artIv = ImageView(this)
        artIv.scaleType = ImageView.ScaleType.CENTER_CROP
        artIv.background = bg(0x22FFFFFF, 14)
        artIv.clipToOutline = true
        top.addView(artIv, lp(dp(84), dp(84)))
        val info = LinearLayout(this)
        info.orientation = LinearLayout.VERTICAL
        info.setPadding(dp(12), 0, 0, 0)
        songTv = tv("Walang tumutugtog", 16f, TX)
        songTv.setSingleLine(true)
        songTv.ellipsize = TextUtils.TruncateAt.END
        artistTv = tv("", 13f, MUTED)
        artistTv.setSingleLine(true)
        artistTv.ellipsize = TextUtils.TruncateAt.END
        info.addView(songTv)
        info.addView(artistTv)
        top.addView(info, lp(0, -2, 1f))
        card.addView(top)
        seekBar = SeekBar(this)
        seekBar.progressTintList = ColorStateList.valueOf(GOLD)
        seekBar.thumbTintList = ColorStateList.valueOf(GOLD)
        seekBar.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(sb: SeekBar?, p: Int, u: Boolean) {}
            override fun onStartTrackingTouch(sb: SeekBar?) { seeking = true }
            override fun onStopTrackingTouch(sb: SeekBar?) {
                seeking = false
                ctl?.transportControls?.seekTo((sb?.progress ?: 0).toLong())
            }
        })
        val sl = lp(-1, -2)
        sl.topMargin = dp(10)
        card.addView(seekBar, sl)
        timeTv = tv("0:00 / 0:00", 12f, MUTED)
        timeTv.gravity = Gravity.END
        card.addView(timeTv)
        fun btn(t: String, act: () -> Unit): TextView {
            val b = tv(t, 22f, TX)
            b.gravity = Gravity.CENTER
            b.setPadding(0, dp(10), 0, dp(10))
            b.setOnClickListener { act() }
            return b
        }
        val ctr = LinearLayout(this)
        ctr.addView(btn("|◀") { ctl?.transportControls?.skipToPrevious() }, lp(0, -2, 1f))
        playTv = btn("▶") {
            if (ctl?.playbackState?.state == PlaybackState.STATE_PLAYING) ctl?.transportControls?.pause() else ctl?.transportControls?.play()
        }
        playTv.setTextColor(GOLD)
        ctr.addView(playTv, lp(0, -2, 1f))
        ctr.addView(btn("▶|") { ctl?.transportControls?.skipToNext() }, lp(0, -2, 1f))
        card.addView(ctr)
        return card
    }

    private fun fmtT(ms: Long): String {
        val s = ms / 1000
        return "" + (s / 60) + ":" + (s % 60).toString().padStart(2, '0')
    }

    private fun updateMedia() {
        val now = SystemClock.uptimeMillis()
        if (now - lastPoll > 1000) {
            lastPoll = now
            try {
                val msm = getSystemService(MediaSessionManager::class.java)
                val l = msm.getActiveSessions(ComponentName(this, MediaListener::class.java))
                ctl = l.firstOrNull { it.playbackState?.state == PlaybackState.STATE_PLAYING } ?: l.firstOrNull()
                allowTv.visibility = View.GONE
            } catch (e: SecurityException) {
                ctl = null
                allowTv.visibility = View.VISIBLE
            } catch (e: Throwable) {
                ctl = null
            }
        }
        val c = ctl
        if (c == null) {
            songTv.text = "Walang tumutugtog"
            artistTv.text = ""
            timeTv.text = "0:00 / 0:00"
            playTv.text = "▶"
            artIv.setImageDrawable(null)
            artKey = ""
            return
        }
        val md = c.metadata
        songTv.text = md?.getString(MediaMetadata.METADATA_KEY_TITLE) ?: "—"
        artistTv.text = md?.getString(MediaMetadata.METADATA_KEY_ARTIST) ?: md?.getString(MediaMetadata.METADATA_KEY_ALBUM) ?: ""
        loadArt(md)
        val ps = c.playbackState
        val dur = md?.getLong(MediaMetadata.METADATA_KEY_DURATION) ?: 0L
        var pos = ps?.position ?: 0L
        val playing = ps != null && ps.state == PlaybackState.STATE_PLAYING
        if (ps != null && playing) pos += ((SystemClock.elapsedRealtime() - ps.lastPositionUpdateTime) * ps.playbackSpeed).toLong()
        pos = pos.coerceIn(0L, if (dur > 0) dur else Long.MAX_VALUE)
        playTv.text = if (playing) "❚❚" else "▶"
        timeTv.text = fmtT(pos) + " / " + fmtT(dur)
        if (!seeking) {
            seekBar.max = max(1, dur.toInt())
            seekBar.progress = pos.toInt()
        }
    }

    private fun loadArt(md: MediaMetadata?) {
        if (md == null) { artIv.setImageDrawable(null); artKey = ""; return }
        val bmp = md.getBitmap(MediaMetadata.METADATA_KEY_ALBUM_ART) ?: md.getBitmap(MediaMetadata.METADATA_KEY_ART) ?: md.getBitmap(MediaMetadata.METADATA_KEY_DISPLAY_ICON)
        val uri = md.getString(MediaMetadata.METADATA_KEY_ALBUM_ART_URI) ?: md.getString(MediaMetadata.METADATA_KEY_ART_URI) ?: md.getString(MediaMetadata.METADATA_KEY_DISPLAY_ICON_URI)
        val key = (md.getString(MediaMetadata.METADATA_KEY_TITLE) ?: "") + "|" + (uri ?: "") + "|" + (bmp != null)
        if (key == artKey) return
        artKey = key
        if (bmp != null) { artIv.setImageBitmap(bmp); return }
        artIv.setImageDrawable(null)
        if (uri == null) return
        Thread {
            try {
                val b = if (uri.startsWith("http")) BitmapFactory.decodeStream(URL(uri).openStream())
                else contentResolver.openInputStream(Uri.parse(uri))?.use { BitmapFactory.decodeStream(it) }
                if (b != null) runOnUiThread { if (key == artKey) artIv.setImageBitmap(b) }
            } catch (e: Throwable) {}
        }.start()
    }

    private fun eqPage(): View {
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        c.setPadding(dp(12), dp(16), dp(12), dp(8))
        val seg = LinearLayout(this)
        seg.background = bg(0x4D000000, 16)
        seg.setPadding(dp(4), dp(4), dp(4), dp(4))
        mM = tv("Manual", 15f, TX)
        mA = tv("Auto", 15f, TX)
        for (t in arrayOf(mM, mA)) { t.gravity = Gravity.CENTER; t.setPadding(0, dp(10), 0, dp(10)); seg.addView(t, lp(0, -2, 1f)) }
        mM.setOnClickListener { setAuto(false) }
        mA.setOnClickListener { setAuto(true) }
        c.addView(seg)
        eqSt = tv("", 13f, MUTED)
        eqSt.setPadding(dp(4), dp(8), 0, dp(8))
        c.addView(eqSt)
        eqv = EqView(this) { if (Engine.auto) setAuto(false) }
        eqv.background = bg(0x14FFFFFF, 20)
        c.addView(eqv, lp(-1, 0, 1f))
        val rs = tv("Reset mixer", 15f, TX)
        rs.gravity = Gravity.CENTER
        rs.setPadding(0, dp(12), 0, dp(12))
        rs.background = bg(0x1AFFFFFF, 14)
        rs.setOnClickListener { setAuto(false); Engine.reset(); kB.set(0f); kV.set(0.5f); eqv.invalidate() }
        val rl = lp(-1, -2)
        rl.topMargin = dp(10)
        c.addView(rs, rl)
        return c
    }

    private fun setAuto(a: Boolean) {
        Engine.auto = a
        mM.background = if (!a) bg(GOLD, 12) else null
        mA.background = if (a) bg(GOLD, 12) else null
        mM.setTextColor(if (!a) DARK else TX)
        mA.setTextColor(if (a) DARK else TX)
    }

    private fun aiPage(): View {
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        c.setPadding(dp(16), dp(16), dp(16), dp(8))
        c.addView(tv("Mix assistant", 20f, TX))
        an = tv("Play something and I’ll listen.", 14f, GOLD)
        an.setPadding(0, dp(4), 0, dp(8))
        c.addView(an)
        log = LinearLayout(this)
        log.orientation = LinearLayout.VERTICAL
        logSv = ScrollView(this)
        logSv.addView(log)
        c.addView(logSv, lp(-1, 0, 1f))
        val hs = HorizontalScrollView(this)
        hs.isHorizontalScrollBarEnabled = false
        val row = LinearLayout(this)
        for (t in arrayOf("Auto-fix", "Linawin ang vocals", "Alisin ang putik", "Taasan ang bass", "Bawasan ang init", "Analyze")) {
            val ch = tv(t, 12f, TX)
            ch.setPadding(dp(12), dp(8), dp(12), dp(8))
            ch.background = bg(0x1AFFFFFF, 14)
            ch.setOnClickListener { ask(if (t == "Auto-fix") "auto" else t) }
            val l = lp(-2, -2)
            l.rightMargin = dp(6)
            row.addView(ch, l)
        }
        hs.addView(row)
        val hl = lp(-1, -2)
        hl.topMargin = dp(8)
        c.addView(hs, hl)
        val inp = LinearLayout(this)
        val et = EditText(this)
        et.hint = "Sabihin ang gusto mong marinig"
        et.setHintTextColor(MUTED)
        et.setTextColor(TX)
        et.setSingleLine(true)
        et.imeOptions = EditorInfo.IME_ACTION_SEND
        et.background = bg(0x33000000, 14)
        et.setPadding(dp(14), dp(10), dp(14), dp(10))
        val send = tv("Send", 15f, DARK)
        send.gravity = Gravity.CENTER
        send.setPadding(dp(18), dp(10), dp(18), dp(10))
        send.background = bg(GOLD, 14)
        val go = {
            val q = et.text.toString().trim()
            if (q.isNotEmpty()) { et.setText(""); ask(q) }
        }
        send.setOnClickListener { go() }
        et.setOnEditorActionListener { _, a, _ -> if (a == EditorInfo.IME_ACTION_SEND) { go(); true } else false }
        inp.addView(et, lp(0, -2, 1f))
        val sl = lp(-2, -2)
        sl.leftMargin = dp(8)
        inp.addView(send, sl)
        val il = lp(-1, -2)
        il.topMargin = dp(8)
        c.addView(inp, il)
        say("Kumusta! Ako ang mix assistant mo. Sabihin mo lang kung ano ang gusto mong marinig, at ako na ang gagalaw ng mixer.", false)
        return c
    }

    private fun say(t: String, me: Boolean) {
        val b = tv(t, 14f, TX)
        b.setPadding(dp(12), dp(8), dp(12), dp(8))
        b.background = bg(if (me) 0x24F0C879 else 0x298B7BFF, 14)
        val l = lp(-2, -2)
        l.gravity = if (me) Gravity.END else Gravity.START
        l.bottomMargin = dp(8)
        log.addView(b, l)
        logSv.post { logSv.fullScroll(View.FOCUS_DOWN) }
    }

    private fun bump(lo: Double, hi: Double, db: Float) {
        for (i in 0 until 32) if (Engine.freqs[i] in lo..hi) Engine.bands[i] = (Engine.bands[i] + db).coerceIn(-12f, 12f)
        Engine.apply()
        eqv.invalidate()
    }

    private fun report(): String {
        if (Engine.silent) return "Magpatugtog ka muna ng audio para ma-analyze ko. Kailangan din ng Record audio permission."
        val n = arrayOf("Sub", "Bass", "Low-mid", "Mid", "Presence", "Air")
        val sb = StringBuilder()
        for (i in 0 until 6) {
            if (i > 0) sb.append(", ")
            sb.append(n[i]).append(' ').append(if (Engine.rep[i] > 0) "+" else "").append(Engine.rep[i].roundToInt()).append(" dB")
        }
        val iss = Engine.issues()
        sb.append(". ").append(if (iss.isEmpty()) "Maayos ang balanse." else "Problema: " + iss.joinToString(", ") + ". I-try ang Auto.")
        return sb.toString()
    }

    private fun ask(q: String) {
        say(q, true)
        val s = q.lowercase()
        val dn = Regex("baba|bawas|less|reduce|tone|hina|lower|ibaba").containsMatchIn(s)
        fun has(r: String) = Regex(r).containsMatchIn(s)
        val r: String = when {
            has("reset|flat|ibalik") -> { setAuto(false); Engine.reset(); kB.set(0f); kV.set(0.5f); "Na-reset ko na ang lahat: flat ang 32 bands, 0% bass, 0 dB gain." }
            has("\\bauto\\b") -> { setAuto(true); "Auto mode ON. Babantayan ko ang tunog at aayusin kapag may putik, init, o boomy na bass." }
            has("manual") -> { setAuto(false); "Manual mode na. Ikaw na ang hahawak ng bands." }
            has("analy|report|check|kumusta|ayos ba|ano.*tunog") -> report()
            has("bass") -> { setAuto(false); kB.set(kB.v + if (dn) -0.2f else 0.2f); if (dn) "Binawasan ko ang Bass Booster." else "Dinagdagan ko ang Bass Booster. Kapag umuugong na, bawasan natin." }
            has("putik|muddy|mud|malabo|bugbog|ugong") -> { setAuto(false); bump(150.0, 500.0, -4f); "Binawasan ko ang 150–500 Hz para mawala ang putik." }
            has("init|harsh|matalim|sharp|sibilan|masakit") -> { setAuto(false); bump(2500.0, 8000.0, -4f); "Binawasan ko ang 2.5–8 kHz para hindi na masakit sa tenga." }
            has("vocal|boses|vox|malinaw|clear|linaw") -> { setAuto(false); bump(200.0, 500.0, -2f); bump(1500.0, 4500.0, 3f); "Nilinis ko ang low-mids at itinaas ang 1.5–4.5 kHz para lumabas ang boses." }
            has("treble|bright|high|liwanag|crisp") -> { setAuto(false); bump(6000.0, 20000.0, if (dn) -3f else 3f); if (dn) "Binawasan ko ang treble." else "Itinaas ko ang treble para mas maliwanag." }
            has("loud|lakas|volume|louder|hina|quiet") -> { kV.set(kV.v + if (dn) -0.1f else 0.1f); if (dn) "Binabaan ko ang Volume Gain." else "Itinaas ko ang Volume Gain." }
            else -> "Subukan: “linawin ang vocals”, “alisin ang putik”, “taasan ang bass”, “bawasan ang init”, “analyze”, o “auto”."
        }
        say(r, false)
    }
}
xer

import android.Manifest
import android.app.*
import android.content.*
import android.content.pm.ServiceInfo
import android.graphics.*
import android.graphics.drawable.GradientDrawable
import android.media.audiofx.AudioEffect
import android.media.audiofx.BassBoost
import android.media.audiofx.DynamicsProcessing
import android.media.audiofx.Visualizer
import android.os.*
import android.view.*
import android.view.inputmethod.EditorInfo
import android.widget.*
import kotlin.math.*

val BG = 0xFF07080D.toInt()
val GOLD = 0xFFF0C879.toInt()
val VIO = 0xFF8B7BFF.toInt()
val CYAN = 0xFF5FD4FF.toInt()
val TX = 0xFFECEAF4.toInt()
val MUTED = 0xFF8E8AA6.toInt()
val DARK = 0xFF1A1205.toInt()

object Engine {
    val freqs = DoubleArray(32) { 20.0 * 1000.0.pow(it / 31.0) }
    val bands = FloatArray(32)
    val level = FloatArray(32)
    val rep = FloatArray(6)
    var bass = 0f
    var gainDb = 0f
    var auto = false
    @Volatile var silent = true
    @Volatile var visOk = false
    @Volatile var note: String = "Waiting for sound…"
    var onChange: (() -> Unit)? = null

    private class Fx(val dp: DynamicsProcessing?, val bb: BassBoost?)
    private val lock = Any()
    private val visLock = Any()
    private val sessions = HashMap<Int, Fx>()
    private var vis: Visualizer? = null
    private var lastAuto = 0L
    private val groups = arrayOf(intArrayOf(0, 5), intArrayOf(6, 11), intArrayOf(12, 15), intArrayOf(16, 21), intArrayOf(22, 27), intArrayOf(28, 31))

    fun count(): Int = synchronized(lock) { sessions.size }

    private fun bassCurve(i: Int): Float =
        if (freqs[i] < 200) bass * 9f * (1f - (freqs[i] / 200).toFloat() * 0.6f) else 0f

    fun open(id: Int) {
        synchronized(lock) {
            if (sessions.containsKey(id)) return
            var dp: DynamicsProcessing? = null
            var bb: BassBoost? = null
            try {
                val cfg = DynamicsProcessing.Config.Builder(
                    DynamicsProcessing.VARIANT_FAVOR_FREQUENCY_RESOLUTION, 2,
                    true, 32, false, 0, false, 0, false
                ).build()
                val d = DynamicsProcessing(0, id, cfg)
                d.setEnabled(true)
                dp = d
            } catch (e: Throwable) { dp = null }
            try {
                val b = BassBoost(0, id)
                b.setEnabled(true)
                bb = b
            } catch (e: Throwable) { bb = null }
            if (dp == null && bb == null) return
            sessions[id] = Fx(dp, bb)
            apply()
        }
        attach()
        onChange?.invoke()
    }

    fun close(id: Int) {
        synchronized(lock) {
            val fx = sessions.remove(id)
            if (fx != null) {
                try { fx.dp?.release() } catch (e: Throwable) {}
                try { fx.bb?.release() } catch (e: Throwable) {}
            }
        }
        attach()
        onChange?.invoke()
    }

    fun closeAll() {
        val ids = synchronized(lock) { sessions.keys.toList() }
        for (id in ids) close(id)
        synchronized(visLock) {
            try { vis?.release() } catch (e: Throwable) {}
            vis = null
            visOk = false
        }
    }

    fun apply() {
        synchronized(lock) {
            for (fx in sessions.values) {
                try { fx.bb?.setStrength((bass * 1000).toInt().toShort()) } catch (e: Throwable) {}
                val dp = fx.dp ?: continue
                try {
                    for (c in 0 until 2) {
                        for (b in 0 until 32) {
                            val cut = min(20000.0, freqs[b] * 1.1178).toFloat()
                            dp.setPreEqBandByChannelIndex(c, b, DynamicsProcessing.EqBand(true, cut, bands[b] + bassCurve(b)))
                        }
                    }
                    dp.setInputGainAllChannelsTo(gainDb)
                } catch (e: Throwable) {}
            }
        }
    }

    fun reset() {
        for (i in 0 until 32) bands[i] = 0f
        apply()
    }

    fun attach() {
        val id = synchronized(lock) { sessions.keys.filter { it != 0 }.maxOrNull() ?: 0 }
        synchronized(visLock) {
            try { vis?.release() } catch (e: Throwable) {}
            vis = null
            visOk = false
            try {
                val v = Visualizer(id)
                v.setEnabled(false)
                v.setCaptureSize(Visualizer.getCaptureSizeRange()[1])
                v.setDataCaptureListener(object : Visualizer.OnDataCaptureListener {
                    override fun onWaveFormDataCapture(vz: Visualizer?, w: ByteArray?, sr: Int) {}
                    override fun onFftDataCapture(vz: Visualizer?, fft: ByteArray?, sr: Int) {
                        if (fft != null) onFft(fft, sr)
                    }
                }, 10000, false, true)
                v.setEnabled(true)
                vis = v
                visOk = true
            } catch (e: Throwable) { vis = null }
        }
    }

    private fun onFft(fft: ByteArray, sr: Int) {
        val n = fft.size
        val half = n / 2
        val hz = sr / 1000.0 / n
        if (hz <= 0.0) return
        val db = FloatArray(32)
        for (i in 0 until 32) {
            val lo = max(1, floor(freqs[i] / 1.125 / hz).toInt())
            val hi = max(lo, ceil(freqs[i] * 1.125 / hz).toInt())
            var s = 0.0
            var c = 0
            var k = lo
            while (k <= hi && k < half) {
                val re = fft[2 * k].toInt()
                val im = fft[2 * k + 1].toInt()
                s += (re * re + im * im).toDouble()
                c++
                k++
            }
            val p = if (c > 0) s / c else 0.0
            level[i] = sqrt(p).toFloat()
            db[i] = (10 * log10(p + 1e-6)).toFloat()
        }
        analyze(db)
    }

    private fun analyze(db: FloatArray) {
        var m = 0f
        for (i in 4..27) m += db[i]
        if (m / 24f < 3f) { silent = true; note = "Waiting for sound…"; return }
        silent = false
        val pre = FloatArray(32) { db[it] - (bands[it] + bassCurve(it)) }
        var sx = 0.0; var sy = 0.0; var sxx = 0.0; var sxy = 0.0; var c = 0
        for (i in 4..29) {
            val x = log2(freqs[i])
            sx += x; sy += pre[i]; sxx += x * x; sxy += x * pre[i]; c++
        }
        val b = (c * sxy - sx * sy) / (c * sxx - sx * sx)
        val a = (sy - b * sx) / c
        val res = FloatArray(32) { if (it < 3 || it > 30) 0f else (pre[it] - (a + b * log2(freqs[it]))).toFloat() }
        for (g in 0 until 6) {
            var s = 0f
            val lo = groups[g][0]
            val hi = groups[g][1]
            for (i in lo..hi) s += res[i]
            rep[g] = s / (hi - lo + 1)
        }
        val iss = issues()
        note = if (iss.isEmpty()) "Sounds balanced" else "Hearing: " + iss.joinToString(", ")
        if (!auto) return
        val now = SystemClock.uptimeMillis()
        if (now - lastAuto < 250) return
        lastAuto = now
        val t = FloatArray(32)
        var av = 0f
        for (i in 0 until 32) {
            var s = 0f
            var cnt = 0
            for (k in i - 2..i + 2) if (k in 0..31) { s += res[k]; cnt++ }
            val r = s / cnt
            val m2 = max(0f, abs(r) - 3f)
            var tg = if (r > 0) -min(6f, m2 * 0.6f) else min(3f, m2 * 0.4f)
            if (r > 0 && freqs[i] > 2500 && freqs[i] < 7500) tg *= 1.3f
            t[i] = tg
            av += tg
        }
        av /= 32f
        for (i in 0 until 32) bands[i] = (bands[i] + (t[i] - av - bands[i]) * 0.15f).coerceIn(-12f, 12f)
        apply()
    }

    fun issues(): List<String> {
        val o = ArrayList<String>()
        if (rep[2] > 4) o.add("muddy low-mids")
        if (rep[4] > 4) o.add("harsh highs")
        if (rep[1] > 5) o.add("boomy bass")
        if (rep[1] < -5) o.add("thin bass")
        if (rep[5] < -6) o.add("dull top end")
        if (rep[3] < -4) o.add("buried mids")
        return o
    }
}

class SessionReceiver : BroadcastReceiver() {
    override fun onReceive(c: Context, i: Intent) {
        val id = i.getIntExtra(AudioEffect.EXTRA_AUDIO_SESSION, -1)
        if (id < 0) return
        if (i.action == AudioEffect.ACTION_OPEN_AUDIO_EFFECT_CONTROL_SESSION) Engine.open(id) else Engine.close(id)
    }
}

class MixerService : Service() {
    private val rx = SessionReceiver()
    override fun onBind(i: Intent?): IBinder? = null
    override fun onStartCommand(i: Intent?, f: Int, s: Int): Int = START_STICKY

    override fun onCreate() {
        super.onCreate()
        val nm = getSystemService(NotificationManager::class.java)
        nm.createNotificationChannel(NotificationChannel("mix", "Sound Mixer", NotificationManager.IMPORTANCE_LOW))
        val n = Notification.Builder(this, "mix")
            .setContentTitle("Sound Mixer is on")
            .setSmallIcon(android.R.drawable.ic_media_play)
            .build()
        if (Build.VERSION.SDK_INT >= 29) startForeground(1, n, ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PLAYBACK)
        else startForeground(1, n)
        val f = IntentFilter()
        f.addAction(AudioEffect.ACTION_OPEN_AUDIO_EFFECT_CONTROL_SESSION)
        f.addAction(AudioEffect.ACTION_CLOSE_AUDIO_EFFECT_CONTROL_SESSION)
        if (Build.VERSION.SDK_INT >= 33) registerReceiver(rx, f, Context.RECEIVER_EXPORTED) else registerReceiver(rx, f)
        Engine.open(0)
    }

    override fun onDestroy() {
        try { unregisterReceiver(rx) } catch (e: Throwable) {}
        Engine.closeAll()
        super.onDestroy()
    }
}

class KnobView(c: Context, private val def: Float, private val fmt: (Float) -> String, private val cb: (Float) -> Unit) : View(c) {
    var v = def
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private var x0 = 0f
    private var y0 = 0f
    private var v0 = 0f
    private var t0 = 0L
    private var tap = 0L
    private var moved = false

    fun set(nv: Float) { v = nv.coerceIn(0f, 1f); cb(v); invalidate() }

    override fun onMeasure(w: Int, h: Int) {
        val s = (132 * d).toInt()
        setMeasuredDimension(s, s)
    }

    override fun onDraw(cv: Canvas) {
        val cx = width / 2f
        val cy = height / 2f
        val r = width / 2f - 8 * d
        val oval = RectF(cx - r, cy - r, cx + r, cy + r)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 6 * d
        p.strokeCap = Paint.Cap.ROUND
        p.color = 0x22FFFFFF
        cv.drawArc(oval, 135f, 270f, false, p)
        p.color = GOLD
        cv.drawArc(oval, 135f, 270f * v, false, p)
        p.style = Paint.Style.FILL
        p.color = 0xFF1B1930.toInt()
        cv.drawCircle(cx, cy, r * 0.78f, p)
        val a = Math.toRadians((135 + 270 * v).toDouble())
        p.style = Paint.Style.STROKE
        p.strokeWidth = 4 * d
        p.color = GOLD
        cv.drawLine(cx + (cos(a) * r * 0.5).toFloat(), cy + (sin(a) * r * 0.5).toFloat(),
            cx + (cos(a) * r * 0.72).toFloat(), cy + (sin(a) * r * 0.72).toFloat(), p)
        p.style = Paint.Style.FILL
        p.color = TX
        p.textSize = 17 * d
        p.textAlign = Paint.Align.CENTER
        cv.drawText(fmt(v), cx, cy + 6 * d, p)
    }

    override fun onTouchEvent(e: MotionEvent): Boolean {
        when (e.action) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                x0 = e.x; y0 = e.y; v0 = v; moved = false; t0 = e.eventTime
            }
            MotionEvent.ACTION_MOVE -> {
                val dv = ((y0 - e.y) + (e.x - x0)) / (200 * d)
                if (abs(dv) > 0.02f) moved = true
                v = (v0 + dv).coerceIn(0f, 1f)
                cb(v); invalidate()
            }
            MotionEvent.ACTION_UP -> {
                if (!moved && e.eventTime - t0 < 250) {
                    if (e.eventTime - tap < 350) set(def)
                    tap = e.eventTime
                }
            }
        }
        return true
    }
}

class SpectrumView(c: Context) : View(c) {
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val disp = FloatArray(32)

    override fun onDraw(cv: Canvas) {
        val w = width.toFloat()
        val h = height.toFloat()
        p.shader = LinearGradient(0f, h, 0f, 0f, intArrayOf(CYAN, VIO, GOLD), floatArrayOf(0f, 0.6f, 1f), Shader.TileMode.CLAMP)
        val bw = w / 32
        for (i in 0 until 32) {
            val db = 20 * log10(Engine.level[i] + 0.05f)
            val tgt = ((db + 10) / 50f).coerceIn(0f, 1f)
            disp[i] = if (tgt > disp[i]) tgt else disp[i] * 0.88f + tgt * 0.12f
            val bh = max(3 * d, disp[i] * (h - 8 * d))
            cv.drawRoundRect(i * bw + bw * 0.15f, h - bh, i * bw + bw * 0.85f, h, bw * 0.2f, bw * 0.2f, p)
        }
        p.shader = null
    }
}

class EqView(c: Context, private val onUser: () -> Unit) : View(c) {
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private var act = -1

    private fun top(row: Int) = row * height / 2f + 24 * d
    private fun bot(row: Int) = (row + 1) * height / 2f - 26 * d
    private fun lab(f: Double): String =
        if (f < 1000) f.roundToInt().toString() else if (f < 10000) String.format("%.1fk", f / 1000) else (f / 1000).roundToInt().toString() + "k"

    override fun onDraw(cv: Canvas) {
        val colW = width / 16f
        for (row in 0..1) {
            p.style = Paint.Style.FILL
            p.color = MUTED
            p.textSize = 11 * d
            p.textAlign = Paint.Align.LEFT
            cv.drawText(if (row == 0) "20 – 570 Hz" else "700 Hz – 20 kHz", 8 * d, row * height / 2f + 16 * d, p)
            val y0 = top(row)
            val y1 = bot(row)
            val yc = (y0 + y1) / 2
            for (col in 0 until 16) {
                val i = row * 16 + col
                val cx = (col + 0.5f) * colW
                p.style = Paint.Style.STROKE
                p.strokeWidth = 4 * d
                p.strokeCap = Paint.Cap.ROUND
                p.color = 0x22FFFFFF
                cv.drawLine(cx, y0, cx, y1, p)
                val y = y0 + (12 - Engine.bands[i]) / 24f * (y1 - y0)
                p.color = CYAN
                cv.drawLine(cx, yc, cx, y, p)
                p.style = Paint.Style.FILL
                p.color = TX
                cv.drawRoundRect(cx - 9 * d, y - 4 * d, cx + 9 * d, y + 4 * d, 4 * d, 4 * d, p)
                p.color = MUTED
                p.textSize = 9 * d
                p.textAlign = Paint.Align.CENTER
                cv.drawText(lab(Engine.freqs[i]), cx, y1 + 20 * d, p)
            }
        }
    }

    private fun setFrom(y: Float) {
        val row = act / 16
        val y0 = top(row)
        val y1 = bot(row)
        val nv = (((12 - (y - y0) / (y1 - y0) * 24f) * 2).roundToInt() / 2f).coerceIn(-12f, 12f)
        if (nv != Engine.bands[act]) { Engine.bands[act] = nv; Engine.apply(); invalidate() }
    }

    override fun onTouchEvent(e: MotionEvent): Boolean {
        parent?.requestDisallowInterceptTouchEvent(true)
        when (e.action) {
            MotionEvent.ACTION_DOWN -> {
                val row = if (e.y < height / 2f) 0 else 1
                val col = (e.x / (width / 16f)).toInt().coerceIn(0, 15)
                act = row * 16 + col
                onUser()
                setFrom(e.y)
            }
            MotionEvent.ACTION_MOVE -> if (act >= 0) setFrom(e.y)
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> act = -1
        }
        return true
    }
}

class MainActivity : Activity() {
    private val ui = Handler(Looper.getMainLooper())
    private val d by lazy { resources.displayMetrics.density }
    private lateinit var pages: Array<View>
    private lateinit var tabs: Array<TextView>
    private lateinit var spec: SpectrumView
    private lateinit var eqv: EqView
    private lateinit var kB: KnobView
    private lateinit var kV: KnobView
    private lateinit var st: TextView
    private lateinit var an: TextView
    private lateinit var eqSt: TextView
    private lateinit var mM: TextView
    private lateinit var mA: TextView
    private lateinit var log: LinearLayout
    private lateinit var logSv: ScrollView
    private var tab = 0

    private val loop = object : Runnable {
        override fun run() {
            if (tab == 0) spec.invalidate()
            if (tab == 1) eqv.invalidate()
            val note = if (Engine.visOk) Engine.note else "Spectrum and Auto need the Record audio permission and a playing song."
            st.text = "Players connected: " + Engine.count() + "\n" + note
            eqSt.text = if (Engine.auto) "Auto: " + note else "Manual: drag the bands."
            an.text = note
            ui.postDelayed(this, 80)
        }
    }

    private fun dp(x: Int) = (x * d).toInt()
    private fun tv(t: String, sz: Float, col: Int): TextView {
        val v = TextView(this)
        v.text = t; v.textSize = sz; v.setTextColor(col)
        return v
    }
    private fun bg(col: Int, r: Int): GradientDrawable {
        val g = GradientDrawable()
        g.setColor(col); g.cornerRadius = r * d
        return g
    }
    private fun lp(w: Int, h: Int, wt: Float = 0f) = LinearLayout.LayoutParams(w, h, wt)

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        window.statusBarColor = BG
        window.navigationBarColor = 0xFF0C0D14.toInt()
        val need = ArrayList<String>()
        if (Build.VERSION.SDK_INT >= 33) need.add(Manifest.permission.POST_NOTIFICATIONS)
        need.add(Manifest.permission.RECORD_AUDIO)
        requestPermissions(need.toTypedArray(), 1)
        startForegroundService(Intent(this, MixerService::class.java))
        build()
        loop.run()
    }

    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        Engine.attach()
    }

    override fun onDestroy() {
        ui.removeCallbacks(loop)
        super.onDestroy()
    }

    private fun build() {
        val root = LinearLayout(this)
        root.orientation = LinearLayout.VERTICAL
        root.setBackgroundColor(BG)
        val frame = FrameLayout(this)
        root.addView(frame, lp(-1, 0, 1f))
        pages = arrayOf(mixerPage(), eqPage(), aiPage())
        for (pg in pages) frame.addView(pg, FrameLayout.LayoutParams(-1, -1))
        val nav = LinearLayout(this)
        nav.setBackgroundColor(0xFF0C0D14.toInt())
        nav.setPadding(dp(8), dp(6), dp(8), dp(8))
        val names = arrayOf("Mixer", "Equalizer", "AI")
        tabs = Array(3) { i ->
            val t = tv(names[i], 14f, MUTED)
            t.gravity = Gravity.CENTER
            t.setPadding(0, dp(12), 0, dp(12))
            t.setOnClickListener { show(i) }
            t
        }
        for (t in tabs) nav.addView(t, lp(0, -2, 1f))
        root.addView(nav, lp(-1, -2))
        setContentView(root)
        show(0)
        setAuto(false)
    }

    private fun show(i: Int) {
        tab = i
        for (k in 0..2) {
            pages[k].visibility = if (k == i) View.VISIBLE else View.GONE
            tabs[k].setTextColor(if (k == i) GOLD else MUTED)
            tabs[k].background = if (k == i) bg(0x1AF0C879, 14) else null
        }
    }

    private fun mixerPage(): View {
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        c.setPadding(dp(16), dp(16), dp(16), dp(8))
        c.addView(tv("Sound Mixer", 28f, GOLD))
        st = tv("", 13f, MUTED)
        st.setPadding(0, dp(4), 0, dp(12))
        c.addView(st)
        spec = SpectrumView(this)
        spec.background = bg(0x14FFFFFF, 20)
        c.addView(spec, lp(-1, dp(150)))
        kB = KnobView(this, 0f, { "${(it * 100).roundToInt()}%" }) { Engine.bass = it; Engine.apply() }
        kV = KnobView(this, 0.5f, { "${((it - 0.5f) * 24).roundToInt()} dB" }) { Engine.gainDb = (it - 0.5f) * 24f; Engine.apply() }
        fun col(k: View, name: String): LinearLayout {
            val l = LinearLayout(this)
            l.orientation = LinearLayout.VERTICAL
            l.gravity = Gravity.CENTER_HORIZONTAL
            l.addView(k)
            val t = tv(name, 14f, TX)
            t.setPadding(0, dp(8), 0, 0)
            l.addView(t)
            return l
        }
        val kr = LinearLayout(this)
        kr.setPadding(0, dp(24), 0, 0)
        kr.addView(col(kB, "Bass Booster"), lp(0, -2, 1f))
        kr.addView(col(kV, "Volume Gain"), lp(0, -2, 1f))
        c.addView(kr)
        val sv = ScrollView(this)
        sv.addView(c)
        return sv
    }

    private fun eqPage(): View {
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        c.setPadding(dp(12), dp(16), dp(12), dp(8))
        val seg = LinearLayout(this)
        seg.background = bg(0x4D000000, 16)
        seg.setPadding(dp(4), dp(4), dp(4), dp(4))
        mM = tv("Manual", 15f, TX)
        mA = tv("Auto", 15f, TX)
        for (t in arrayOf(mM, mA)) { t.gravity = Gravity.CENTER; t.setPadding(0, dp(10), 0, dp(10)); seg.addView(t, lp(0, -2, 1f)) }
        mM.setOnClickListener { setAuto(false) }
        mA.setOnClickListener { setAuto(true) }
        c.addView(seg)
        eqSt = tv("", 13f, MUTED)
        eqSt.setPadding(dp(4), dp(8), 0, dp(8))
        c.addView(eqSt)
        eqv = EqView(this) { if (Engine.auto) setAuto(false) }
        eqv.background = bg(0x14FFFFFF, 20)
        c.addView(eqv, lp(-1, 0, 1f))
        val rs = tv("Reset mixer", 15f, TX)
        rs.gravity = Gravity.CENTER
        rs.setPadding(0, dp(12), 0, dp(12))
        rs.background = bg(0x1AFFFFFF, 14)
        rs.setOnClickListener { setAuto(false); Engine.reset(); kB.set(0f); kV.set(0.5f); eqv.invalidate() }
        val rl = lp(-1, -2)
        rl.topMargin = dp(10)
        c.addView(rs, rl)
        return c
    }

    private fun setAuto(a: Boolean) {
        Engine.auto = a
        mM.background = if (!a) bg(GOLD, 12) else null
        mA.background = if (a) bg(GOLD, 12) else null
        mM.setTextColor(if (!a) DARK else TX)
        mA.setTextColor(if (a) DARK else TX)
    }

    private fun aiPage(): View {
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        c.setPadding(dp(16), dp(16), dp(16), dp(8))
        c.addView(tv("Mix assistant", 20f, TX))
        an = tv("Play something and I’ll listen.", 14f, GOLD)
        an.setPadding(0, dp(4), 0, dp(8))
        c.addView(an)
        log = LinearLayout(this)
        log.orientation = LinearLayout.VERTICAL
        logSv = ScrollView(this)
        logSv.addView(log)
        c.addView(logSv, lp(-1, 0, 1f))
        val hs = HorizontalScrollView(this)
        hs.isHorizontalScrollBarEnabled = false
        val row = LinearLayout(this)
        for (t in arrayOf("Auto-fix", "Linawin ang vocals", "Alisin ang putik", "Taasan ang bass", "Bawasan ang init", "Analyze")) {
            val ch = tv(t, 12f, TX)
            ch.setPadding(dp(12), dp(8), dp(12), dp(8))
            ch.background = bg(0x1AFFFFFF, 14)
            ch.setOnClickListener { ask(if (t == "Auto-fix") "auto" else t) }
            val l = lp(-2, -2)
            l.rightMargin = dp(6)
            row.addView(ch, l)
        }
        hs.addView(row)
        val hl = lp(-1, -2)
        hl.topMargin = dp(8)
        c.addView(hs, hl)
        val inp = LinearLayout(this)
        val et = EditText(this)
        et.hint = "Sabihin ang gusto mong marinig"
        et.setHintTextColor(MUTED)
        et.setTextColor(TX)
        et.setSingleLine(true)
        et.imeOptions = EditorInfo.IME_ACTION_SEND
        et.background = bg(0x33000000, 14)
        et.setPadding(dp(14), dp(10), dp(14), dp(10))
        val send = tv("Send", 15f, DARK)
        send.gravity = Gravity.CENTER
        send.setPadding(dp(18), dp(10), dp(18), dp(10))
        send.background = bg(GOLD, 14)
        val go = {
            val q = et.text.toString().trim()
            if (q.isNotEmpty()) { et.setText(""); ask(q) }
        }
        send.setOnClickListener { go() }
        et.setOnEditorActionListener { _, a, _ -> if (a == EditorInfo.IME_ACTION_SEND) { go(); true } else false }
        inp.addView(et, lp(0, -2, 1f))
        val sl = lp(-2, -2)
        sl.leftMargin = dp(8)
        inp.addView(send, sl)
        val il = lp(-1, -2)
        il.topMargin = dp(8)
        c.addView(inp, il)
        say("Kumusta! Ako ang mix assistant mo. Sabihin mo lang kung ano ang gusto mong marinig, at ako na ang gagalaw ng mixer.", false)
        return c
    }

    private fun say(t: String, me: Boolean) {
        val b = tv(t, 14f, TX)
        b.setPadding(dp(12), dp(8), dp(12), dp(8))
        b.background = bg(if (me) 0x24F0C879 else 0x298B7BFF, 14)
        val l = lp(-2, -2)
        l.gravity = if (me) Gravity.END else Gravity.START
        l.bottomMargin = dp(8)
        log.addView(b, l)
        logSv.post { logSv.fullScroll(View.FOCUS_DOWN) }
    }

    private fun bump(lo: Double, hi: Double, db: Float) {
        for (i in 0 until 32) if (Engine.freqs[i] in lo..hi) Engine.bands[i] = (Engine.bands[i] + db).coerceIn(-12f, 12f)
        Engine.apply()
        eqv.invalidate()
    }

    private fun report(): String {
        if (Engine.silent) return "Magpatugtog ka muna ng audio para ma-analyze ko. Kailangan din ng Record audio permission."
        val n = arrayOf("Sub", "Bass", "Low-mid", "Mid", "Presence", "Air")
        val sb = StringBuilder()
        for (i in 0 until 6) {
            if (i > 0) sb.append(", ")
            sb.append(n[i]).append(' ').append(if (Engine.rep[i] > 0) "+" else "").append(Engine.rep[i].roundToInt()).append(" dB")
        }
        val iss = Engine.issues()
        sb.append(". ").append(if (iss.isEmpty()) "Maayos ang balanse." else "Problema: " + iss.joinToString(", ") + ". I-try ang Auto.")
        return sb.toString()
    }

    private fun ask(q: String) {
        say(q, true)
        val s = q.lowercase()
        val dn = Regex("baba|bawas|less|reduce|tone|hina|lower|ibaba").containsMatchIn(s)
        fun has(r: String) = Regex(r).containsMatchIn(s)
        val r: String = when {
            has("reset|flat|ibalik") -> { setAuto(false); Engine.reset(); kB.set(0f); kV.set(0.5f); "Na-reset ko na ang lahat: flat ang 32 bands, 0% bass, 0 dB gain." }
            has("\\bauto\\b") -> { setAuto(true); "Auto mode ON. Babantayan ko ang tunog at aayusin kapag may putik, init, o boomy na bass." }
            has("manual") -> { setAuto(false); "Manual mode na. Ikaw na ang hahawak ng bands." }
            has("analy|report|check|kumusta|ayos ba|ano.*tunog") -> report()
            has("bass") -> { setAuto(false); kB.set(kB.v + if (dn) -0.2f else 0.2f); if (dn) "Binawasan ko ang Bass Booster." else "Dinagdagan ko ang Bass Booster. Kapag umuugong na, bawasan natin." }
            has("putik|muddy|mud|malabo|bugbog|ugong") -> { setAuto(false); bump(150.0, 500.0, -4f); "Binawasan ko ang 150–500 Hz para mawala ang putik." }
            has("init|harsh|matalim|sharp|sibilan|masakit") -> { setAuto(false); bump(2500.0, 8000.0, -4f); "Binawasan ko ang 2.5–8 kHz para hindi na masakit sa tenga." }
            has("vocal|boses|vox|malinaw|clear|linaw") -> { setAuto(false); bump(200.0, 500.0, -2f); bump(1500.0, 4500.0, 3f); "Nilinis ko ang low-mids at itinaas ang 1.5–4.5 kHz para lumabas ang boses." }
            has("treble|bright|high|liwanag|crisp") -> { setAuto(false); bump(6000.0, 20000.0, if (dn) -3f else 3f); if (dn) "Binawasan ko ang treble." else "Itinaas ko ang treble para mas maliwanag." }
            has("loud|lakas|volume|louder|hina|quiet") -> { kV.set(kV.v + if (dn) -0.1f else 0.1f); if (dn) "Binabaan ko ang Volume Gain." else "Itinaas ko ang Volume Gain." }
            else -> "Subukan: “linawin ang vocals”, “alisin ang putik”, “taasan ang bass”, “bawasan ang init”, “analyze”, o “auto”."
        }
        say(r, false)
    }
}
