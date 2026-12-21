package com.soundmixer

import android.Manifest
import android.app.*
import android.content.*
import android.content.pm.PackageManager
import android.content.pm.ServiceInfo
import android.graphics.*
import android.graphics.drawable.Drawable
import android.graphics.drawable.GradientDrawable
import android.graphics.drawable.LayerDrawable
import android.view.animation.OvershootInterpolator
import android.hardware.Sensor
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraManager
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.media.AudioDeviceCallback
import android.media.AudioDeviceInfo
import android.speech.tts.TextToSpeech
import java.util.Locale
import android.speech.tts.UtteranceProgressListener
import org.json.JSONArray
import org.json.JSONObject
import android.media.AudioAttributes
import android.media.AudioFocusRequest
import android.media.AudioFormat
import android.media.AudioManager
import android.media.AudioPlaybackCaptureConfiguration
import android.media.AudioRecord
import android.media.AudioTrack
import android.media.projection.MediaProjection
import android.media.projection.MediaProjectionManager
import android.media.audiofx.AudioEffect
import android.media.audiofx.BassBoost
import android.media.audiofx.DynamicsProcessing
import android.media.audiofx.Virtualizer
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
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.InetAddress
import java.net.InetSocketAddress
import android.net.wifi.WifiManager
import android.view.*
import android.view.inputmethod.EditorInfo
import android.widget.*
import kotlin.math.*

val BG = 0xFF05060B.toInt()
val PINK = 0xFFFF5FA2.toInt()
val GOLD = 0xFF9D8CFF.toInt()
val VIO = 0xFF8B7BFF.toInt()
val CYAN = 0xFF5FD4FF.toInt()
val TX = 0xFFECEAF4.toInt()
val MUTED = 0xFF8E8AA6.toInt()
val DARK = 0xFF0B0A1F.toInt()
fun isVideoPkg(p: String): Boolean = (p.contains("youtube") && !p.contains("music")) || p.contains("netflix") || p.contains("vlc") || p.contains("mxtech") || p.contains("video") || p.contains("tiktok") || p.contains("facebook") || p.contains("instagram") || p.contains("twitch") || p.contains("hotstar") || p.contains("disney")
fun chDb(v: Float): Float = if (v <= 0.02f) -60f else ((v - 1f) * 30f).coerceIn(-60f, 0f)
fun chV(db: Float): Float = if (db <= -59f) 0f else (db / 30f + 1f).coerceIn(0f, 1f)

object Engine {
    val freqs = DoubleArray(32) { 20.0 * 1000.0.pow(it / 31.0) }
    val bands = FloatArray(32)
    val pairBands = FloatArray(5)
    private val pairCurve = FloatArray(32)
    private val pairF = doubleArrayOf(60.0, 250.0, 1000.0, 4000.0, 12000.0)

    fun setPair(i: Int, v: Float) {
        pairBands[i] = v.coerceIn(-12f, 12f)
        for (b in 0 until 32) {
            val f = freqs[b]
            val g: Float
            if (f <= pairF[0]) g = pairBands[0]
            else if (f >= pairF[4]) g = pairBands[4]
            else {
                var k = 0
                while (k < 3 && f > pairF[k + 1]) k++
                val t = ((ln(f) - ln(pairF[k])) / (ln(pairF[k + 1]) - ln(pairF[k]))).toFloat()
                g = pairBands[k] + (pairBands[k + 1] - pairBands[k]) * t
            }
            pairCurve[b] = g
        }
        requestApply()
    }
    val level = FloatArray(32)
    val rep = FloatArray(6)
    var bass = 0f
    var surround = 0f
    var chL = 0f
    var chR = 0f
    var gainDb = 0f
    @Volatile var enabled = true
    val autoTarget = FloatArray(32)
    private var autoRunning = false
    private val autoTask: Runnable = object : Runnable {
        override fun run() {
            if (!auto) { autoRunning = false; return }
            if (enabled) {
                for (i in 0 until 32) bands[i] += (autoTarget[i] - bands[i]) * 0.12f
                apply(0.12f)
            }
            wh.postDelayed(this, 60)
        }
    }
    var auto = false
        set(v) {
            field = v
            if (v) {
                for (i in 0 until 32) autoTarget[i] = bands[i]
                if (!autoRunning) { autoRunning = true; wh.post(autoTask) }
            }
        }
    @Volatile var silent = true
    @Volatile var pulse = 0f
    @Volatile var pulseT = 0L
    @Volatile var accent = 0xFF5FD4FF.toInt()
    @Volatile var levelSrc = 0
    @Volatile var videoMode = false
    @Volatile var volFrac = 0.5f
    fun effGain(i: Int): Float = (bands[i] + bassCurve(i) + pairCurve[i]).coerceIn(-20f, 20f) + gainDb + (chL + chR) / 2f
    @Volatile var liveFeedT = 0L
    @Volatile var visT = 0L
    @Volatile var visOk = false
    @Volatile var visErr = ""
    @Volatile var lastFft = 0L
    @Volatile var preferGlobal = false
    @Volatile var note: String = "Waiting for sound…"
    var onChange: (() -> Unit)? = null

    private class Fx(val dp: DynamicsProcessing?, val bb: BassBoost?, val vz: Virtualizer?) {
        var lastSur = -1
        var lastOn = true
        val last = FloatArray(32) { Float.NaN }
        var lastGain = Float.NaN
        var lastL = Float.NaN
        var lastR = Float.NaN
        var lastBass = -1
    }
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
            var vz: Virtualizer? = null
            try {
                val z = Virtualizer(0, id)
                z.setEnabled(true)
                vz = z
            } catch (e: Throwable) { vz = null }
            if (dp == null && bb == null && vz == null) return
            sessions[id] = Fx(dp, bb, vz)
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
                try { fx.vz?.release() } catch (e: Throwable) {}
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

    fun apply(eps: Float = 0.01f) {
        synchronized(lock) {
            for (fx in sessions.values) {
                if (fx.lastOn != enabled) {
                    try { fx.dp?.setEnabled(enabled) } catch (e: Throwable) {}
                    try { fx.bb?.setEnabled(enabled) } catch (e: Throwable) {}
                    try { fx.vz?.setEnabled(enabled) } catch (e: Throwable) {}
                    fx.lastOn = enabled
                    fx.last.fill(Float.NaN)
                    fx.lastGain = Float.NaN
                    fx.lastBass = -1
                    fx.lastSur = -1
                }
                if (!enabled) continue
                val bs = (bass * 1000).toInt()
                if (bs != fx.lastBass) {
                    try { fx.bb?.setStrength(bs.toShort()) } catch (e: Throwable) {}
                    fx.lastBass = bs
                }
                val ss = (surround * 1000).toInt()
                if (ss != fx.lastSur) {
                    try { fx.vz?.setStrength(ss.toShort()) } catch (e: Throwable) {}
                    fx.lastSur = ss
                }
                val dp = fx.dp ?: continue
                try {
                    for (b in 0 until 32) {
                        val g = (bands[b] + bassCurve(b) + pairCurve[b]).coerceIn(-20f, 20f)
                        if (!(abs(g - fx.last[b]) < eps)) {
                            val cut = min(20000.0, freqs[b] * 1.1178).toFloat()
                            dp.setPreEqBandAllChannelsTo(b, DynamicsProcessing.EqBand(true, cut, g))
                            fx.last[b] = g
                        }
                    }
                    if (!(abs(gainDb - fx.lastGain) < 0.01f) || chL != fx.lastL || chR != fx.lastR) {
                        dp.setInputGainbyChannel(0, gainDb + chL)
                        dp.setInputGainbyChannel(1, gainDb + chR)
                        fx.lastGain = gainDb
                        fx.lastL = chL
                        fx.lastR = chR
                    }
                } catch (e: Throwable) {}
            }
        }
    }

    private val worker = HandlerThread("fx").apply { start() }
    private val wh = Handler(worker.looper)
    @Volatile private var pending = false
    private val applyTask = Runnable { pending = false; apply() }
    fun requestApply() {
        if (!pending) { pending = true; wh.postDelayed(applyTask, 30) }
    }

    fun save(c: Context) {
        val ed = c.getSharedPreferences("mix", Context.MODE_PRIVATE).edit()
        ed.putString("bands", bands.joinToString(","))
        ed.putString("pair5", pairBands.joinToString(","))
        ed.putFloat("bass", bass)
        ed.putFloat("surr", surround)
        ed.putFloat("gain", gainDb)
        ed.putFloat("chl", chL)
        ed.putFloat("chr", chR)
        ed.putBoolean("auto", auto)
        ed.apply()
    }

    fun load(c: Context) {
        val sp = c.getSharedPreferences("mix", Context.MODE_PRIVATE)
        val b = sp.getString("bands", null)
        if (b != null) b.split(",").forEachIndexed { i, v -> if (i < 32) bands[i] = v.toFloatOrNull() ?: 0f }
        val q = sp.getString("pair5", null)
        if (q != null) q.split(",").forEachIndexed { i, v -> if (i < 5) setPair(i, v.toFloatOrNull() ?: 0f) }
        bass = sp.getFloat("bass", 0f)
        surround = sp.getFloat("surr", 0f)
        gainDb = sp.getFloat("gain", 0f)
        chL = sp.getFloat("chl", 0f)
        chR = sp.getFloat("chr", 0f)
        auto = sp.getBoolean("auto", false)
        requestApply()
    }

    fun reset() {
        for (i in 0 until 32) bands[i] = 0f
        requestApply()
    }

    fun attach() {
        val id = if (preferGlobal) 0 else synchronized(lock) { sessions.keys.filter { it != 0 }.maxOrNull() ?: 0 }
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
                }, Visualizer.getMaxCaptureRate(), false, true)
                v.setEnabled(true)
                vis = v
                visOk = true
                visErr = ""
            } catch (e: Throwable) {
                vis = null
                visErr = e.javaClass.simpleName + ": " + (e.message ?: "")
            }
        }
    }

    fun pulseNow(): Float = if (SystemClock.uptimeMillis() - pulseT > 600) 0f else pulse

    fun feed(lv: FloatArray) {
        val now = SystemClock.uptimeMillis()
        var tot = 0f
        for (i in 0 until 32) tot += lv[i]
        lastFft = now
        if (tot <= 1f && now - visT < 700) return
        if (tot > 1f) liveFeedT = now
        for (i in 0 until 32) level[i] = lv[i]
        levelSrc = 1
        var bs = 0f
        for (i in 0..11) bs += level[i]
        pulse = max((bs / 12f / 25f).coerceIn(0f, 1f), pulse * 0.96f)
        pulseT = now
        silent = tot <= 1f
        if (silent) note = "Waiting for sound…" else if (!auto) note = "Live spectrum"
    }

    private fun onFft(fft: ByteArray, sr: Int) {
        val nowF = SystemClock.uptimeMillis()
        visT = nowF
        if (nowF - liveFeedT < 500) return
        lastFft = nowF
        levelSrc = 0
        val n = fft.size
        val half = n / 2
        val hz = (if (sr > 0) sr / 1000.0 else 44100.0) / n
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
        var bs = 0f
        for (i in 0..11) bs += level[i]
        pulse = max((bs / 12f / 25f).coerceIn(0f, 1f), pulse * 0.88f)
        pulseT = SystemClock.uptimeMillis()
        analyze(db)
    }

    private fun analyze(db: FloatArray) {
        var m = 0f
        for (i in 4..27) m += db[i]
        if (m / 24f < 3f) { silent = true; note = "Waiting for sound…"; return }
        silent = false
        val pre = FloatArray(32) { db[it] - (bands[it] + bassCurve(it) + pairCurve[it]) }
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
        if (!auto || !enabled) return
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
        for (i in 0 until 32) autoTarget[i] = (t[i] - av).coerceIn(-12f, 12f)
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

const val AUDIO_PORT = 47475

object PcmSpectrum {
    private val ring = FloatArray(1024)
    private var rpos = 0
    private var cnt = 0
    private val re = FloatArray(1024)
    private val im = FloatArray(1024)
    private val win = FloatArray(1024) { (0.5 - 0.5 * cos(2 * Math.PI * it / 1023)).toFloat() }
    private val lv = FloatArray(32)

    @Synchronized
    fun feedPcm(b: ByteArray, n: Int) {
        var i = 0
        while (i + 3 < n) {
            val l = (b[i + 1].toInt() shl 8) or (b[i].toInt() and 0xff)
            val r = (b[i + 3].toInt() shl 8) or (b[i + 2].toInt() and 0xff)
            ring[rpos] = (l + r) / 65536f
            rpos = (rpos + 1) and 1023
            cnt++
            i += 4
        }
        if (cnt >= 720) { cnt = 0; spectrum() }
    }

    private fun spectrum() {
        for (k in 0 until 1024) { re[k] = ring[(rpos + k) and 1023] * win[k]; im[k] = 0f }
        fft()
        val hz = 48000.0 / 1024
        for (i in 0 until 32) {
            val f = Engine.freqs[i]
            val lo = max(1, floor(f / 1.125 / hz).toInt())
            val hi = max(lo, ceil(f * 1.125 / hz).toInt())
            var s = 0.0
            var c = 0
            var k = lo
            while (k <= hi && k < 512) { s += (re[k] * re[k] + im[k] * im[k]).toDouble(); c++; k++ }
            lv[i] = if (c > 0) (sqrt(s / c) * 0.5).toFloat() else 0f
        }
        Engine.feed(lv)
    }

    private fun fft() {
        val n = 1024
        var j = 0
        for (i in 1 until n) {
            var bit = n shr 1
            while ((j and bit) != 0) { j = j xor bit; bit = bit shr 1 }
            j = j xor bit
            if (i < j) {
                val tr = re[i]; re[i] = re[j]; re[j] = tr
                val ti = im[i]; im[i] = im[j]; im[j] = ti
            }
        }
        var len = 2
        while (len <= n) {
            val ang = -2 * Math.PI / len
            val wr = cos(ang).toFloat()
            val wi = sin(ang).toFloat()
            val half = len / 2
            var i = 0
            while (i < n) {
                var cr = 1f
                var ci = 0f
                for (k in 0 until half) {
                    val ur = re[i + k]
                    val ui = im[i + k]
                    val vr = re[i + k + half] * cr - im[i + k + half] * ci
                    val vi = re[i + k + half] * ci + im[i + k + half] * cr
                    re[i + k] = ur + vr
                    im[i + k] = ui + vi
                    re[i + k + half] = ur - vr
                    im[i + k + half] = ui - vi
                    val nr = cr * wr - ci * wi
                    ci = cr * wi + ci * wr
                    cr = nr
                }
                i += len
            }
            len = len shl 1
        }
    }
}

object Broadcaster {
    @Volatile var running = false
    @Volatile var lastSound = 0L
    private var rec: AudioRecord? = null
    private var mp: MediaProjection? = null
    private var asock: DatagramSocket? = null
    private var ctx: Context? = null

    fun start(c: Context, p: MediaProjection) {
        if (running) return
        ctx = c
        try {
            val cfg = AudioPlaybackCaptureConfiguration.Builder(p)
                .addMatchingUsage(AudioAttributes.USAGE_MEDIA)
                .addMatchingUsage(AudioAttributes.USAGE_GAME)
                .addMatchingUsage(AudioAttributes.USAGE_UNKNOWN)
                .build()
            val fmt = AudioFormat.Builder()
                .setEncoding(AudioFormat.ENCODING_PCM_16BIT)
                .setSampleRate(48000)
                .setChannelMask(AudioFormat.CHANNEL_IN_STEREO)
                .build()
            val min = AudioRecord.getMinBufferSize(48000, AudioFormat.CHANNEL_IN_STEREO, AudioFormat.ENCODING_PCM_16BIT)
            val r = AudioRecord.Builder()
                .setAudioFormat(fmt)
                .setBufferSizeInBytes(max(min, 3840) * 2)
                .setAudioPlaybackCaptureConfig(cfg)
                .build()
            r.startRecording()
            rec = r
            mp = p
            asock = DatagramSocket()
            lastSound = SystemClock.uptimeMillis()
            running = true
            Thread { loop(r) }.start()
        } catch (e: Throwable) {
            running = false
            PairLink.warnMsg("Hindi nagawa ang live: " + (e.message ?: ""))
        }
    }

    fun stop() {
        val was = running
        running = false
        try { rec?.stop() } catch (e: Throwable) {}
        try { rec?.release() } catch (e: Throwable) {}
        rec = null
        try { mp?.stop() } catch (e: Throwable) {}
        mp = null
        try { asock?.close() } catch (e: Throwable) {}
        asock = null
        if (was) {
            val c = ctx
            if (c != null) try { c.stopService(Intent(c, CaptureService::class.java)) } catch (e: Throwable) {}
        }
    }

    private fun loop(r: AudioRecord) {
        val buf = ByteArray(960)
        val pk = ByteArray(965)
        var seq = 0
        while (running) {
            val n = r.read(buf, 0, buf.size)
            if (n <= 0) {
                try { Thread.sleep(2) } catch (e: Throwable) {}
                continue
            }
            PcmSpectrum.feedPcm(buf, n)
            var i = 0
            while (i + 1 < n) {
                val smp = (buf[i + 1].toInt() shl 8) or (buf[i].toInt() and 0xff)
                if (smp > 200 || smp < -200) { lastSound = SystemClock.uptimeMillis(); break }
                i += 8
            }
            pk[0] = 65
            pk[1] = (seq ushr 24).toByte()
            pk[2] = (seq ushr 16).toByte()
            pk[3] = (seq ushr 8).toByte()
            pk[4] = seq.toByte()
            System.arraycopy(buf, 0, pk, 5, n)
            seq++
            val s = asock ?: break
            for (m in PairLink.members.values) {
                try { s.send(DatagramPacket(pk, 5 + n, m.ip, AUDIO_PORT)) } catch (e: Throwable) {}
            }
        }
    }
}

object LivePlayer {
    @Volatile var active = false
    private var sock: DatagramSocket? = null
    private var track: AudioTrack? = null
    private val q = java.util.concurrent.ConcurrentSkipListMap<Int, ByteArray>()
    private var focus: AudioFocusRequest? = null
    private var sessionId = 0
    private var ctx: Context? = null

    fun start(c: Context) {
        if (active) return
        ctx = c
        try {
            val s = DatagramSocket(null)
            s.reuseAddress = true
            s.bind(InetSocketAddress(AUDIO_PORT))
            sock = s
            val min = AudioTrack.getMinBufferSize(48000, AudioFormat.CHANNEL_OUT_STEREO, AudioFormat.ENCODING_PCM_16BIT)
            val t = AudioTrack.Builder()
                .setAudioAttributes(AudioAttributes.Builder().setUsage(AudioAttributes.USAGE_MEDIA).setContentType(AudioAttributes.CONTENT_TYPE_MUSIC).build())
                .setAudioFormat(AudioFormat.Builder().setEncoding(AudioFormat.ENCODING_PCM_16BIT).setSampleRate(48000).setChannelMask(AudioFormat.CHANNEL_OUT_STEREO).build())
                .setBufferSizeInBytes(max(min, 1920))
                .setPerformanceMode(AudioTrack.PERFORMANCE_MODE_NONE)
                .setTransferMode(AudioTrack.MODE_STREAM)
                .build()
            track = t
            sessionId = t.audioSessionId
            Engine.close(0)
            Engine.open(sessionId)
            try {
                val am = c.getSystemService(AudioManager::class.java)
                val fr = AudioFocusRequest.Builder(AudioManager.AUDIOFOCUS_GAIN)
                    .setAudioAttributes(AudioAttributes.Builder().setUsage(AudioAttributes.USAGE_MEDIA).setContentType(AudioAttributes.CONTENT_TYPE_MUSIC).build())
                    .setOnAudioFocusChangeListener { }
                    .build()
                am.requestAudioFocus(fr)
                focus = fr
            } catch (e: Throwable) {}
            q.clear()
            active = true
            Thread { recv(s) }.start()
            Thread { play(t) }.start()
        } catch (e: Throwable) {
            active = false
            PairLink.warnMsg("Hindi ma-play ang live: " + (e.message ?: ""))
        }
    }

    fun stop() {
        if (!active && track == null) return
        active = false
        try { sock?.close() } catch (e: Throwable) {}
        sock = null
        if (sessionId != 0) { val sid = sessionId; sessionId = 0; Thread { Engine.close(sid); Engine.open(0) }.start() }
        try { track?.stop() } catch (e: Throwable) {}
        try { track?.release() } catch (e: Throwable) {}
        track = null
        try {
            val f = focus
            val c = ctx
            if (f != null && c != null) c.getSystemService(AudioManager::class.java).abandonAudioFocusRequest(f)
        } catch (e: Throwable) {}
        focus = null
        q.clear()
    }

    private fun recv(s: DatagramSocket) {
        val buf = ByteArray(2000)
        while (active) {
            try {
                val pk = DatagramPacket(buf, buf.size)
                s.receive(pk)
                if (pk.length > 5 && buf[0].toInt() == 65) {
                    val seq = ((buf[1].toInt() and 0xff) shl 24) or ((buf[2].toInt() and 0xff) shl 16) or ((buf[3].toInt() and 0xff) shl 8) or (buf[4].toInt() and 0xff)
                    q[seq] = buf.copyOfRange(5, pk.length)
                    while (q.size > 220) q.pollFirstEntry()
                }
            } catch (e: Throwable) {
                if (!active) break
                try { Thread.sleep(20) } catch (x: Throwable) {}
            }
        }
    }

    private fun play(t: AudioTrack) {
        val sil = ByteArray(960)
        var started = false
        var expected = 0
        while (active) {
            try {
                if (!started) {
                    if (q.size >= 6) { expected = q.firstKey(); t.play(); started = true } else { Thread.sleep(5); continue }
                }
                if (q.size > 20) {
                    expected = q.firstKey() + (q.size - 10)
                    while (q.isNotEmpty() && q.firstKey() < expected) q.pollFirstEntry()
                }
                val pkt = q.remove(expected)
                if (pkt != null) {
                    t.write(pkt, 0, pkt.size)
                    PcmSpectrum.feedPcm(pkt, pkt.size)
                    expected++
                } else if (q.isNotEmpty() && q.firstKey() > expected) {
                    if (q.firstKey() - expected > 40) expected = q.firstKey()
                    else if (q.size >= 2) { t.write(sil, 0, sil.size); expected++ }
                    else Thread.sleep(1)
                } else {
                    Thread.sleep(2)
                }
            } catch (e: Throwable) {
                try { Thread.sleep(5) } catch (x: Throwable) {}
            }
        }
    }
}

class CaptureService : Service() {
    override fun onBind(i: Intent?): IBinder? = null

    override fun onStartCommand(i: Intent?, f: Int, s: Int): Int {
        try {
            val nm = getSystemService(NotificationManager::class.java)
            nm.createNotificationChannel(NotificationChannel("mix", "Sound Mixer", NotificationManager.IMPORTANCE_LOW))
            val n = Notification.Builder(this, "mix")
                .setContentTitle("Sound Mixer LIVE broadcast")
                .setSmallIcon(android.R.drawable.ic_media_play)
                .build()
            if (Build.VERSION.SDK_INT >= 29) startForeground(2, n, ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PROJECTION)
            else startForeground(2, n)
            val code = i?.getIntExtra("code", 0) ?: 0
            val data = i?.getParcelableExtra<Intent>("data")
            if (data == null) { stopSelf(); return START_NOT_STICKY }
            val mp = getSystemService(MediaProjectionManager::class.java).getMediaProjection(code, data)
            mp.registerCallback(object : MediaProjection.Callback() {
                override fun onStop() { Broadcaster.stop() }
            }, Handler(Looper.getMainLooper()))
            Broadcaster.start(applicationContext, mp)
        } catch (e: Throwable) {
            PairLink.warnMsg("Hindi nagawa ang live: " + (e.message ?: ""))
            stopSelf()
        }
        return START_NOT_STICKY
    }

    override fun onDestroy() {
        Broadcaster.stop()
        super.onDestroy()
    }
}

class PeerInfo(val id: String, var name: String, var ip: InetAddress, var role: Char) {
    @Volatile var seen = 0L
    @Volatile var owd = 0L
    @Volatile var vol = 50
    @Volatile var lastCtl = 0L
    @Volatile var lat = 45
    @Volatile var off = 0
    val eq = FloatArray(5)
}

object PairLink {
    private const val PORT = 47474
    @Volatile var on = false
    @Volatile var role = 'C'
    val nearby = java.util.concurrent.ConcurrentHashMap<String, PeerInfo>()
    val members = java.util.concurrent.ConcurrentHashMap<String, PeerInfo>()
    val pending = java.util.concurrent.ConcurrentLinkedQueue<PeerInfo>()
    private val myId = java.util.UUID.randomUUID().toString().substring(0, 8)
    private val myName: String = Build.MODEL ?: "Phone"
    private var ctx: Context? = null
    private var sock: DatagramSocket? = null
    private var mlock: WifiManager.MulticastLock? = null
    private val ht = HandlerThread("pair").also { it.start() }
    private val h = Handler(ht.looper)
    @Volatile private var gen = 0
    @Volatile private var warn = ""
    @Volatile private var warnUntil = 0L
    @Volatile private var forceNext = false
    @Volatile var offsetMs = 0
    @Volatile var liveIn = false
    @Volatile var hostArtBmp: Bitmap? = null
    @Volatile var hostArtVer = 0
    @Volatile private var artChunks: List<String> = emptyList()
    private var artKeyOut = ""
    private var artIn: Array<String?> = arrayOfNulls(1)
    private var artInKey = ""
    private var artInGot = 0
    private var artDone = false
    @Volatile var hostTitle = ""
    @Volatile var hostArtist = ""
    @Volatile var hostName = ""
    @Volatile var hostPlaying = false
    @Volatile private var liveLast = 0L
    @Volatile var latMs = 45
    @Volatile private var offsetDirty = true
    private var lastPlaying = false
    private var lastTitle = ""
    private var lastPos = 0L
    private var lastPosT = 0L
    private var lastCorr = 0L
    private var lastSwitch = 0L
    @Volatile private var holdUntil = 0L
    private var selfHoldUntil = 0L
    private var pendTitle = ""
    private var pendPos = 0L
    private var pendAt = 0L
    private var pendPlay = false
    private var tick = 0

    fun statusText(): String {
        if (!on) return "Pair mode: OFF"
        val now = SystemClock.uptimeMillis()
        if (warn.isNotEmpty() && now < warnUntil) return warn
        if (role == 'H') return "Host • " + members.size + " ang nakakonekta"
        val m = members.values.firstOrNull() ?: return "Connector • pumili ng host sa Pair window"
        return "Sumusunod kay " + m.name + " • delay ~" + m.owd + " ms"
    }

    fun warnMsg(m: String) { say(m, 8000) }

    fun setHostArt(b: Bitmap?) {
        if (role != 'H' || !on) return
        if (b == null) {
            artChunks = emptyList()
            for (m in members.values) send("SMX|AC|" + myId, m.ip)
            return
        }
        h.post {
            try {
                val sm = Bitmap.createScaledBitmap(b, 96, 96, true)
                val bo = java.io.ByteArrayOutputStream()
                sm.compress(Bitmap.CompressFormat.JPEG, 55, bo)
                val str = android.util.Base64.encodeToString(bo.toByteArray(), android.util.Base64.NO_WRAP)
                artKeyOut = System.nanoTime().toString()
                artChunks = str.chunked(800)
                sendArt()
            } catch (e: Throwable) {}
        }
    }

    private fun sendArt() {
        val cs = artChunks
        if (cs.isEmpty()) return
        for (m in members.values) {
            for ((i, ch) in cs.withIndex()) send("SMX|AR|" + myId + "|" + artKeyOut + "|" + i + "|" + cs.size + "|" + ch, m.ip)
        }
    }

    private fun onArt(p: List<String>) {
        val key = if (p.size > 3) p[3] else return
        val idx = (if (p.size > 4) p[4] else "0").toIntOrNull() ?: return
        val total = (if (p.size > 5) p[5] else "0").toIntOrNull() ?: return
        val data = if (p.size > 6) p[6] else return
        if (total <= 0 || total > 200 || idx < 0 || idx >= total) return
        if (key != artInKey) { artInKey = key; artIn = arrayOfNulls(total); artInGot = 0; artDone = false }
        if (artDone || idx >= artIn.size) return
        if (artIn[idx] == null) { artIn[idx] = data; artInGot++ }
        if (artInGot == total) {
            val sb = StringBuilder()
            for (x in artIn) sb.append(x)
            val bytes = android.util.Base64.decode(sb.toString(), android.util.Base64.NO_WRAP)
            val bmp = BitmapFactory.decodeByteArray(bytes, 0, bytes.size)
            if (bmp != null) { hostArtBmp = bmp; hostArtVer++ }
            artDone = true
        }
    }

    private fun say(m: String, ms: Long = 5000) { warn = m; warnUntil = SystemClock.uptimeMillis() + ms }
    private fun sx(t: String): String = t.replace("|", "/").take(80)

    fun start(c: Context, r: Char) {
        ctx = c.applicationContext
        try { offsetMs = c.applicationContext.getSharedPreferences("mix", Context.MODE_PRIVATE).getInt("off", 0) } catch (e: Throwable) {}
        latMs = estLat()
        if (on && role == r) return
        if (on) stop()
        role = r
        on = true
        if (r == 'H') { Announcer.init(c.applicationContext); Announcer.say("Pairing mode is on", 0L) }
        nearby.clear(); members.clear(); pending.clear()
        h.post {
            try {
                val wm = ctx!!.getSystemService(Context.WIFI_SERVICE) as WifiManager
                mlock = wm.createMulticastLock("smx")
                mlock?.setReferenceCounted(false)
                mlock?.acquire()
            } catch (e: Throwable) {}
            try {
                val s = DatagramSocket(null)
                s.reuseAddress = true
                s.broadcast = true
                s.bind(InetSocketAddress(PORT))
                sock = s
                gen++
                val g = gen
                tick = 0
                Thread { recvLoop(g) }.start()
                loop(g)
            } catch (e: Throwable) {
                on = false
                say("Hindi ma-open ang network: " + (e.message ?: ""), 8000)
            }
        }
    }

    fun stop() {
        on = false
        LivePlayer.stop()
        liveIn = false
        hostArtBmp = null
        val ms = members.values.toList()
        members.clear(); nearby.clear(); pending.clear()
        h.post {
            for (m in ms) {
                try {
                    val b = ("SMX|BYE|" + myId).toByteArray()
                    sock?.send(DatagramPacket(b, b.size, m.ip, PORT))
                } catch (e: Throwable) {}
            }
            try { sock?.close() } catch (e: Throwable) {}
            sock = null
            try { mlock?.release() } catch (e: Throwable) {}
        }
    }

    fun request(pi: PeerInfo) {
        send("SMX|REQ|" + myId + "|" + sx(myName) + "|" + role, pi.ip)
        say("Naghihintay ng sagot ni " + pi.name + "…", 8000)
    }

    fun accept(pi: PeerInfo) {
        pending.remove(pi)
        addMember(pi)
        send("SMX|ACC|" + myId + "|" + sx(myName) + "|" + role, pi.ip)
    }

    fun decline(pi: PeerInfo) {
        pending.remove(pi)
        send("SMX|DEC|" + myId, pi.ip)
    }

    fun setOffset(v: Int) {
        offsetMs = v.coerceIn(-500, 500)
        offsetDirty = true
        try {
            val ed = ctx?.getSharedPreferences("mix", Context.MODE_PRIVATE)?.edit()
            if (ed != null) { ed.putInt("off", offsetMs); ed.apply() }
        } catch (e: Throwable) {}
    }

    private fun estLat(): Int {
        val c = ctx ?: return 45
        return try {
            val am = c.getSystemService(AudioManager::class.java)
            var lat = 45
            for (d in am.getDevices(AudioManager.GET_DEVICES_OUTPUTS)) {
                if (d.type == AudioDeviceInfo.TYPE_BLUETOOTH_A2DP) lat = 180
                else if (lat < 100 && (d.type == AudioDeviceInfo.TYPE_WIRED_HEADPHONES || d.type == AudioDeviceInfo.TYPE_WIRED_HEADSET || d.type == AudioDeviceInfo.TYPE_USB_HEADSET)) lat = 25
            }
            lat
        } catch (e: Throwable) { 45 }
    }

    fun control(id: String, kind: String, idx: Int, v: Float) {
        val m = members[id] ?: return
        m.lastCtl = SystemClock.uptimeMillis()
        if (kind == "V") m.vol = v.toInt() else if (kind == "O") m.off = v.toInt() else if (idx >= 0 && idx < 5) m.eq[idx] = v
        send("SMX|RC|" + myId + "|" + kind + "|" + idx + "|" + v, m.ip)
    }

    fun localVolPct(): Int {
        val c = ctx ?: return 50
        return try {
            val am = c.getSystemService(AudioManager::class.java)
            am.getStreamVolume(AudioManager.STREAM_MUSIC) * 100 / max(1, am.getStreamMaxVolume(AudioManager.STREAM_MUSIC))
        } catch (e: Throwable) { 50 }
    }

    private fun setVol(pct: Float) {
        val c = ctx ?: return
        try {
            val am = c.getSystemService(AudioManager::class.java)
            val mx = am.getStreamMaxVolume(AudioManager.STREAM_MUSIC)
            am.setStreamVolume(AudioManager.STREAM_MUSIC, (pct / 100f * mx).roundToInt().coerceIn(0, mx), 0)
        } catch (e: Throwable) {}
    }

    private fun sendState() {
        val sb = StringBuilder("SMX|DS|" + myId + "|" + localVolPct())
        for (i in 0 until 5) sb.append("|").append(Engine.pairBands[i])
        sb.append("|").append(latMs).append("|").append(offsetMs)
        val msg = sb.toString()
        for (m in members.values) send(msg, m.ip)
    }

    fun disconnect(id: String) {
        val m = members.remove(id)
        if (m != null) send("SMX|BYE|" + myId, m.ip)
    }

    private fun addMember(pi: PeerInfo) {
        pi.seen = SystemClock.uptimeMillis()
        if (role == 'C') members.clear()
        members[pi.id] = pi
        forceNext = true
        lastTitle = ""
        send("SMX|PING|" + myId + "|" + System.nanoTime(), pi.ip)
        say("Nakakonekta kay " + pi.name, 4000)
    }

    private fun bcast(): InetAddress {
        try {
            val wm = ctx!!.getSystemService(Context.WIFI_SERVICE) as WifiManager
            val d = wm.dhcpInfo
            val b = (d.ipAddress and d.netmask) or d.netmask.inv()
            val q = byteArrayOf((b and 0xff).toByte(), ((b shr 8) and 0xff).toByte(), ((b shr 16) and 0xff).toByte(), ((b shr 24) and 0xff).toByte())
            return InetAddress.getByAddress(q)
        } catch (e: Throwable) {
            return InetAddress.getByName("255.255.255.255")
        }
    }

    private fun send(msg: String, to: InetAddress?) {
        val ip = to ?: return
        h.post {
            try {
                val s = sock
                if (s != null) {
                    val b = msg.toByteArray()
                    s.send(DatagramPacket(b, b.size, ip, PORT))
                }
            } catch (e: Throwable) {}
        }
    }

    private fun recvLoop(g: Int) {
        val buf = ByteArray(1500)
        while (on && g == gen) {
            try {
                val s = sock ?: break
                val pk = DatagramPacket(buf, buf.size)
                s.receive(pk)
                handle(String(pk.data, 0, pk.length), pk.address)
            } catch (e: Throwable) {
                if (!on || g != gen) break
                try { Thread.sleep(50) } catch (x: Throwable) {}
            }
        }
    }

    private fun handle(msg: String, ip: InetAddress) {
        val p = msg.split("|")
        if (p.size < 3 || p[0] != "SMX") return
        val t = p[1]
        val id = p[2]
        if (id == myId) return
        val now = SystemClock.uptimeMillis()
        val nm = if (p.size > 3) p[3] else "?"
        val rl = if (p.size > 4 && p[4].isNotEmpty()) p[4][0] else 'C'
        when (t) {
            "HI" -> {
                var pi = nearby[id]
                if (pi == null) { pi = PeerInfo(id, nm, ip, rl); nearby[id] = pi }
                pi.name = nm; pi.ip = ip; pi.role = rl; pi.seen = now
                val m = members[id]
                if (m != null) { m.seen = now; m.ip = ip }
            }
            "REQ" -> {
                if (!on || rl == role) { send("SMX|DEC|" + myId, ip); return }
                val m = members[id]
                if (m != null) { m.seen = now; send("SMX|ACC|" + myId + "|" + sx(myName) + "|" + role, ip); return }
                if (pending.none { it.id == id }) pending.add(PeerInfo(id, nm, ip, rl))
            }
            "ACC" -> addMember(PeerInfo(id, nm, ip, rl))
            "DEC" -> say("Tinanggihan ang pair request.", 4000)
            "BYE" -> {
                val m = members.remove(id)
                if (m != null) say(m.name + " ay umalis sa pair.", 4000)
            }
            else -> {
                val m = members[id] ?: return
                m.seen = now
                m.ip = ip
                onMsg(m, t, p)
            }
        }
    }

    private fun onMsg(m: PeerInfo, t: String, p: List<String>) {
        when (t) {
            "PING" -> send("SMX|PONG|" + myId + "|" + (if (p.size > 3) p[3] else "0"), m.ip)
            "PONG" -> {
                val t0 = (if (p.size > 3) p[3] else "0").toLongOrNull() ?: return
                val rtt = (System.nanoTime() - t0) / 1000000L
                if (rtt >= 0L && rtt <= 2000L) m.owd = if (m.owd == 0L) rtt / 2 else (m.owd * 3 + rtt / 2) / 4
            }
            "SY" -> if (role == 'C') { onLive(m, p); if (!liveIn) onSync(m, p) }
            "HD" -> if (role == 'H') {
                val ms = (if (p.size > 3) p[3] else "0").toLongOrNull() ?: 0L
                val hc = ctl()
                if (hc != null && ms >= 40L && ms <= 1500L && hc.playbackState?.state == PlaybackState.STATE_PLAYING) {
                    holdUntil = SystemClock.uptimeMillis() + ms + 300L
                    hc.transportControls.pause()
                    h.postDelayed({ hc.transportControls.play() }, ms)
                }
            }
            "AR" -> if (role == 'C') onArt(p)
            "AC" -> if (role == 'C') { hostArtBmp = null; hostArtVer++ }
            "RC" -> {
                val kind = if (p.size > 3) p[3] else ""
                val idx = (if (p.size > 4) p[4] else "0").toIntOrNull() ?: 0
                val v = (if (p.size > 5) p[5] else "0").toFloatOrNull() ?: return
                if (kind == "V") setVol(v) else if (kind == "O") setOffset(v.toInt()) else if (kind == "E" && idx >= 0 && idx < 5) Engine.setPair(idx, v)
                sendState()
            }
            "DS" -> {
                if (SystemClock.uptimeMillis() - m.lastCtl > 1500) {
                    m.vol = (if (p.size > 3) p[3] else "50").toIntOrNull() ?: 50
                    for (i in 0 until 5) m.eq[i] = (if (p.size > 4 + i) p[4 + i] else "0").toFloatOrNull() ?: 0f
                    m.lat = (if (p.size > 9) p[9] else "45").toIntOrNull() ?: 45
                    m.off = (if (p.size > 10) p[10] else "0").toIntOrNull() ?: 0
                }
            }
        }
    }

    private fun ctl(): MediaController? {
        val c = ctx ?: return null
        return try {
            val l = (c.getSystemService(Context.MEDIA_SESSION_SERVICE) as MediaSessionManager).getActiveSessions(ComponentName(c, MediaListener::class.java))
            l.firstOrNull { it.playbackState?.state == PlaybackState.STATE_PLAYING } ?: l.firstOrNull()
        } catch (e: Throwable) { null }
    }

    private fun localPos(c: MediaController): Long {
        val ps = c.playbackState ?: return 0L
        var pos = ps.position
        if (ps.state == PlaybackState.STATE_PLAYING) pos += ((SystemClock.elapsedRealtime() - ps.lastPositionUpdateTime) * ps.playbackSpeed).toLong()
        return pos
    }

    private fun onLive(m: PeerInfo, p: List<String>) {
        fun f(i: Int) = if (p.size > i) p[i] else ""
        hostName = m.name
        hostTitle = f(7)
        hostArtist = f(8)
        hostPlaying = f(3) == "1"
        val live = f(9) == "1"
        if (live) {
            liveLast = SystemClock.uptimeMillis()
            if (!LivePlayer.active) { val c = ctx; if (c != null) LivePlayer.start(c) }
        }
        liveIn = live && LivePlayer.active
    }

    // Connector: follow the host
    private fun onSync(host: PeerInfo, p: List<String>) {
        fun f(i: Int) = if (p.size > i) p[i] else ""
        if (SystemClock.uptimeMillis() < selfHoldUntil) return
        val c = ctl() ?: return
        val tc = c.transportControls
        val hPlaying = f(3) == "1"
        val hPos = f(4).toLongOrNull() ?: 0L
        val force = f(5) == "1" || offsetDirty
        val mediaId = f(6)
        val title = f(7)
        val artist = f(8)
        val now = SystemClock.uptimeMillis()
        val mine = c.metadata?.getString(MediaMetadata.METADATA_KEY_TITLE) ?: ""
        val playing = c.playbackState?.state == PlaybackState.STATE_PLAYING
        val want = hPos + (if (hPlaying) host.owd + (latMs - host.lat) + offsetMs else 0L)
        if (title.isNotEmpty() && mine != title) {
            if (now - lastSwitch > 7000) {
                lastSwitch = now
                if (mediaId.isNotEmpty()) tc.playFromMediaId(mediaId, null) else tc.playFromSearch(title + " " + artist, null)
                pendTitle = title
                pendPos = want
                pendAt = now
                pendPlay = hPlaying
                say("Sinusundan ang kanta ng host: " + title, 4000)
            }
            return
        }
        if (hPlaying != playing) {
            if (hPlaying) { tc.play(); tc.seekTo(max(0L, want)) } else { tc.pause(); tc.seekTo(max(0L, hPos)) }
        } else if (hPlaying) {
            val diff = want - localPos(c)
            if (abs(diff) > 120 && (force || now - lastCorr > 3000)) {
                lastCorr = now
                if (abs(diff) > 1500) tc.seekTo(max(0L, want))
                else if (diff > 0) send("SMX|HD|" + myId + "|" + diff, host.ip)
                else {
                    selfHoldUntil = now + (-diff) + 400
                    tc.pause()
                    h.postDelayed({ tc.play() }, -diff)
                }
            }
            offsetDirty = false
        } else if (force) {
            tc.seekTo(max(0L, hPos))
        }
    }

    private fun loop(g: Int) {
        if (!on || g != gen) return
        tick++
        val now = SystemClock.uptimeMillis()
        if (tick % 4 == 0) {
            val m = "SMX|HI|" + myId + "|" + sx(myName) + "|" + role
            send(m, bcast())
            send(m, InetAddress.getByName("255.255.255.255"))
        }
        for (e in nearby.values) if (now - e.seen > 5000) nearby.remove(e.id)
        for (m in members.values) {
            if (now - m.seen > 7000) { members.remove(m.id); say("Naputol ang koneksyon kay " + m.name, 5000) }
        }
        if (tick % 5 == 0) for (m in members.values) send("SMX|PING|" + myId + "|" + System.nanoTime(), m.ip)
        if (role == 'C' && LivePlayer.active && SystemClock.uptimeMillis() - liveLast > 6000) { LivePlayer.stop(); liveIn = false }
        if (tick % 10 == 1) latMs = estLat()
        if (tick % 4 == 0 && members.isNotEmpty()) sendState()
        try { if (role == 'H') hostPoll(now) else connPoll(now) } catch (e: Throwable) {}
        h.postDelayed({ loop(g) }, 300)
    }

    // Host: broadcast state to every connector
    private fun hostPoll(now: Long) {
        if (members.isEmpty()) return
        if (now < holdUntil) { lastPlaying = true; lastPosT = now; return }
        if (forceNext || tick % 15 == 0) sendArt()
        val c = ctl()
        if (c == null) { say("Walang makitang player. I-on ang song info at magpatugtog.", 2000); return }
        val md = c.metadata
        val playing = c.playbackState?.state == PlaybackState.STATE_PLAYING
        val title = md?.getString(MediaMetadata.METADATA_KEY_TITLE) ?: ""
        val pos = localPos(c)
        val exp = lastPos + (if (lastPlaying) now - lastPosT else 0L)
        val changed = title != lastTitle || playing != lastPlaying || abs(pos - exp) > 1500
        lastTitle = title; lastPlaying = playing; lastPos = pos; lastPosT = now
        val force = changed || forceNext
        if (force || tick % 3 == 0) {
            forceNext = false
            val id = sx(md?.getString(MediaMetadata.METADATA_KEY_MEDIA_ID) ?: "")
            val ar = sx(md?.getString(MediaMetadata.METADATA_KEY_ARTIST) ?: "")
            val msg = "SMX|SY|" + myId + "|" + (if (playing) "1" else "0") + "|" + pos + "|" + (if (force) "1" else "0") + "|" + id + "|" + sx(title) + "|" + ar + "|" + (if (Broadcaster.running && (!playing || now - Broadcaster.lastSound < 4000)) "1" else "0")
            for (m in members.values) send(msg, m.ip)
        }
    }

    private fun connPoll(now: Long) {
        if (pendTitle.isEmpty()) return
        val c = ctl() ?: return
        val title = c.metadata?.getString(MediaMetadata.METADATA_KEY_TITLE) ?: ""
        if (title == pendTitle) {
            if (pendPlay) c.transportControls.play()
            c.transportControls.seekTo(max(0L, pendPos + (now - pendAt)))
            pendTitle = ""
        } else if (now - pendAt > 7000) {
            say("Hindi nasunod ng player ang kanta: " + pendTitle + ". Piliin mo ito sa player mo.", 8000)
            pendTitle = ""
        }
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
    private var regT = 0L
    private val devCb = object : AudioDeviceCallback() {
        override fun onAudioDevicesAdded(addedDevices: Array<out AudioDeviceInfo>?) {
            if (addedDevices == null || SystemClock.uptimeMillis() - regT < 2000L) return
            for (d in addedDevices) {
                if (!d.isSink) continue
                val t = d.type
                if (t == AudioDeviceInfo.TYPE_BLUETOOTH_A2DP || t == 26 || t == 27) { Announcer.say("Bluetooth mode", 3000L); return }
                if (t == AudioDeviceInfo.TYPE_WIRED_HEADPHONES || t == AudioDeviceInfo.TYPE_WIRED_HEADSET || t == AudioDeviceInfo.TYPE_USB_HEADSET || t == AudioDeviceInfo.TYPE_USB_DEVICE || t == AudioDeviceInfo.TYPE_LINE_ANALOG || t == AudioDeviceInfo.TYPE_AUX_LINE) { Announcer.say("Aux mode", 3000L); return }
            }
        }
    }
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
        Engine.enabled = getSharedPreferences("mix", MODE_PRIVATE).getBoolean("on", true)
        Announcer.init(this)
        regT = SystemClock.uptimeMillis()
        try { getSystemService(AudioManager::class.java).registerAudioDeviceCallback(devCb, null) } catch (e: Throwable) {}
        Engine.open(0)
    }

    override fun onDestroy() {
        try { unregisterReceiver(rx) } catch (e: Throwable) {}
        PairLink.stop()
        try { getSystemService(AudioManager::class.java).unregisterAudioDeviceCallback(devCb) } catch (e: Throwable) {}
        Engine.closeAll()
        super.onDestroy()
    }
}

class KnobView(c: Context, private val def: Float, private val fmt: (Float) -> String, private val cb: (Float) -> Unit) : View(c) {
    var v = def
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val oval = RectF()
    var sizeDp = 132
    private var lastStep = -1
    private var sg: SweepGradient? = null
    private var bodyG: RadialGradient? = null
    var dragging = false
    private var dv = def
    private var x0 = 0f
    private var y0 = 0f
    private var v0 = 0f
    private var t0 = 0L
    private var tap = 0L
    private var moved = false

    fun set(nv: Float) { v = nv.coerceIn(0f, 1f); cb(v); invalidate() }
    fun show(nv: Float) { v = nv.coerceIn(0f, 1f); invalidate() }

    override fun onMeasure(w: Int, h: Int) {
        val s = (sizeDp * d).toInt()
        setMeasuredDimension(s, s)
    }

    override fun onSizeChanged(w: Int, h: Int, ow: Int, oh: Int) {
        val cx = w / 2f
        val cy = h / 2f
        val g = SweepGradient(cx, cy, intArrayOf(CYAN, VIO, PINK, PINK), floatArrayOf(0f, 0.4f, 0.75f, 1f))
        val m = Matrix()
        m.setRotate(135f, cx, cy)
        g.setLocalMatrix(m)
        sg = g
        bodyG = RadialGradient(cx, cy * 0.8f, w / 2f, intArrayOf(0xFF2B2760.toInt(), 0xFF0D0C22.toInt()), null, Shader.TileMode.CLAMP)
    }

    override fun onDraw(cv: Canvas) {
        if (abs(v - dv) > 0.002f) { dv += (v - dv) * 0.35f; postInvalidateOnAnimation() } else dv = v
        val cx = width / 2f
        val cy = height / 2f
        val r = width / 2f - 8 * d
        oval.set(cx - r, cy - r, cx + r, cy + r)
        p.shader = null
        p.style = Paint.Style.STROKE
        p.strokeCap = Paint.Cap.ROUND
        p.strokeWidth = 6 * d
        p.color = 0x1FFFFFFF
        cv.drawArc(oval, 135f, 270f, false, p)
        if (dv > 0.005f) {
            p.shader = sg
            if (!Engine.videoMode) {
                p.strokeWidth = 16 * d
                p.alpha = (40 + 90 * Engine.pulseNow()).toInt()
                cv.drawArc(oval, 135f, 270f * dv, false, p)
                p.strokeWidth = 10 * d
                p.alpha = 80
                cv.drawArc(oval, 135f, 270f * dv, false, p)
            }
            p.strokeWidth = 6 * d
            p.alpha = 255
            cv.drawArc(oval, 135f, 270f * dv, false, p)
            p.shader = null
        }
        p.shader = null
        p.style = Paint.Style.STROKE
        p.strokeWidth = 1.5f * d
        p.strokeCap = Paint.Cap.ROUND
        for (k in 0..27) {
            val fr = k / 27f
            val an = Math.toRadians((135 + 270 * fr).toDouble())
            p.color = if (fr <= dv) Engine.accent else 0x33FFFFFF
            val r0 = r + 4.5f * d
            val r1 = r + (if (k % 9 == 0) 7f else 6f) * d
            cv.drawLine(cx + (cos(an) * r0).toFloat(), cy + (sin(an) * r0).toFloat(), cx + (cos(an) * r1).toFloat(), cy + (sin(an) * r1).toFloat(), p)
        }
        p.style = Paint.Style.FILL
        p.shader = bodyG
        cv.drawCircle(cx, cy, r * 0.74f, p)
        p.shader = null
        p.style = Paint.Style.STROKE
        p.strokeWidth = 1.2f * d
        p.color = 0x33FFFFFF
        cv.drawCircle(cx, cy, r * 0.74f, p)
        val a = Math.toRadians((135 + 270 * dv).toDouble())
        val tx = cx + (cos(a) * r * 0.58).toFloat()
        val ty = cy + (sin(a) * r * 0.58).toFloat()
        p.style = Paint.Style.FILL
        p.color = 0x55FFFFFF
        cv.drawCircle(tx, ty, 6 * d, p)
        p.color = Color.WHITE
        cv.drawCircle(tx, ty, 3.2f * d, p)
        p.color = TX
        p.typeface = Typeface.DEFAULT_BOLD
        p.textSize = 16 * d * sizeDp / 132f
        p.textAlign = Paint.Align.CENTER
        cv.drawText(fmt(v), cx, cy + 6 * d, p)
    }

    override fun onTouchEvent(e: MotionEvent): Boolean {
        when (e.action) {
            MotionEvent.ACTION_DOWN -> {
                parent?.requestDisallowInterceptTouchEvent(true)
                x0 = e.x; y0 = e.y; v0 = v; moved = false; t0 = e.eventTime; dragging = true
            }
            MotionEvent.ACTION_MOVE -> {
                val dv = ((y0 - e.y) + (e.x - x0)) / (200 * d)
                if (abs(dv) > 0.02f) moved = true
                v = (v0 + dv).coerceIn(0f, 1f)
                val stp = (v * 20).toInt()
                if (stp != lastStep) { lastStep = stp; performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK) }
                cb(v); invalidate()
            }
            MotionEvent.ACTION_CANCEL -> dragging = false
            MotionEvent.ACTION_UP -> {
                dragging = false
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
    var style = 0
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val p2 = Paint(Paint.ANTI_ALIAS_FLAG)
    private val pp = Paint(Paint.ANTI_ALIAS_FLAG)
    private val pm = Paint(Paint.ANTI_ALIAS_FLAG)
    private val pl = Paint(Paint.ANTI_ALIAS_FLAG)
    private val pg = Paint(Paint.ANTI_ALIAS_FLAG)
    private val hv = FloatArray(3)
    var label = ""
    private val lr = RectF()
    private val pt = Paint(Paint.ANTI_ALIAS_FLAG).apply { typeface = Typeface.create(Typeface.MONOSPACE, Typeface.BOLD); textAlign = Paint.Align.CENTER; letterSpacing = 0.12f }
    private val line = Path()
    private val fill = Path()
    private val disp = FloatArray(32)
    private val peak = FloatArray(32)
    private var base = 0f
    private var lt = 0L

    override fun onSizeChanged(w: Int, h: Int, ow: Int, oh: Int) {
        base = h * 0.54f
        p.shader = LinearGradient(0f, base, 0f, 0f, intArrayOf(CYAN, VIO, PINK), floatArrayOf(0f, 0.55f, 1f), Shader.TileMode.CLAMP)
        p2.shader = LinearGradient(0f, base, 0f, h.toFloat(), 0x66FFFFFF, 0x00FFFFFF, Shader.TileMode.CLAMP)
        pm.shader = LinearGradient(0f, 0f, 0f, h.toFloat(), intArrayOf(PINK, VIO, CYAN, VIO, PINK), floatArrayOf(0f, 0.25f, 0.5f, 0.75f, 1f), Shader.TileMode.CLAMP)
        pl.shader = LinearGradient(0f, 0f, w.toFloat(), 0f, intArrayOf(CYAN, VIO, PINK), null, Shader.TileMode.CLAMP)
        pl.style = Paint.Style.STROKE
        pl.strokeWidth = 3 * d
        pl.strokeCap = Paint.Cap.ROUND
        pp.color = 0xCCFFFFFF.toInt()
    }

    override fun onDraw(cv: Canvas) {
        val bw = width / 32f
        val up = base - 8 * d
        val dn = height - base - 4 * d
        val rr = bw * 0.3f
        val nowT = SystemClock.uptimeMillis()
        val fdt = if (lt == 0L) 1f else min(4f, (nowT - lt) / 16.7f)
        lt = nowT
        val w = width.toFloat()
        pg.style = Paint.Style.STROKE
        pg.strokeWidth = 1f
        pg.color = 0x1AFFFFFF
        pg.strokeWidth = 2 * d
        pg.strokeCap = Paint.Cap.ROUND
        pg.color = Engine.accent
        val bl = 12 * d
        val bm = 4 * d
        val hh = height.toFloat()
        cv.drawLine(bm, bm + bl, bm, bm, pg); cv.drawLine(bm, bm, bm + bl, bm, pg)
        cv.drawLine(w - bm - bl, bm, w - bm, bm, pg); cv.drawLine(w - bm, bm, w - bm, bm + bl, pg)
        cv.drawLine(bm, hh - bm - bl, bm, hh - bm, pg); cv.drawLine(bm, hh - bm, bm + bl, hh - bm, pg)
        cv.drawLine(w - bm - bl, hh - bm, w - bm, hh - bm, pg); cv.drawLine(w - bm, hh - bm - bl, w - bm, hh - bm, pg)
        val sx = (nowT % 2400L) / 2400f * w
        pg.strokeWidth = 1.5f * d
        pg.color = 0x66FFFFFF
        cv.drawLine(sx, 0f, sx, hh, pg)
        if (label.isNotEmpty()) {
            val lc = if (label.startsWith("BLUE")) 0xFF4DABF7.toInt() else if (label.startsWith("AUX")) 0xFFFFB347.toInt() else 0xFF69DB7C.toInt()
            val pu = Engine.pulseNow()
            pt.textSize = 20 * d * (1f + 0.06f * pu)
            val tw = pt.measureText(label)
            val ph = 34 * d
            val cx0 = w / 2f
            val cy0 = hh * 0.86f
            lr.set(cx0 - tw / 2 - 30 * d, cy0 - ph / 2, cx0 + tw / 2 + 18 * d, cy0 + ph / 2)
            pg.style = Paint.Style.FILL
            pg.color = 0xB005060B.toInt()
            cv.drawRoundRect(lr, 8 * d, 8 * d, pg)
            pg.style = Paint.Style.STROKE
            pg.strokeWidth = 2 * d
            pg.color = lc
            cv.drawRoundRect(lr, 8 * d, 8 * d, pg)
            pg.style = Paint.Style.FILL
            pg.alpha = (120 + 135 * (sin(nowT / 300.0) * 0.5 + 0.5)).toInt()
            cv.drawCircle(lr.left + 16 * d, cy0, 4.5f * d, pg)
            pt.color = lc
            pt.setShadowLayer(10 * d, 0f, 0f, lc)
            cv.drawText(label, cx0 + 6 * d, cy0 + 7 * d, pt)
            pt.clearShadowLayer()
        }
        val ku = 1f - Math.pow(0.5, fdt.toDouble()).toFloat()
        val kd = 1f - Math.pow(0.86, fdt.toDouble()).toFloat()
        val src = Engine.levelSrc
        val volDb = 30f * log10(max(0.02f, Engine.volFrac))
        for (i in 0 until 32) {
            val db = 20 * log10(Engine.level[i] + 0.05f) + volDb + (if (src == 1 && Engine.enabled) Engine.effGain(i) else 0f)
            val tgt = ((db + 10) / 50f).coerceIn(0f, 1f)
            disp[i] += (tgt - disp[i]) * (if (tgt > disp[i]) ku else kd)
            if (disp[i] > peak[i]) peak[i] = disp[i] else peak[i] = max(0f, peak[i] - 0.006f * fdt)
        }
        if (style == 3) {
            val cx = w / 2f
            val cy = hh / 2f
            val r0 = min(w, hh) * 0.22f
            val rot = (nowT % 20000L) / 20000f * 360f
            val pu = Engine.pulseNow()
            p.shader = null
            p.style = Paint.Style.STROKE
            p.strokeCap = Paint.Cap.ROUND
            p.strokeWidth = 3.5f * d
            for (j in 0 until 64) {
                val i = if (j < 32) j else 63 - j
                val ang = Math.toRadians((rot + j * 360.0 / 64))
                val len = r0 * 0.15f + disp[i] * r0 * 1.1f
                hv[0] = 190f + 140f * i / 32f
                hv[1] = 0.65f
                hv[2] = 1f
                p.color = Color.HSVToColor(hv)
                val ca = cos(ang).toFloat()
                val sa = sin(ang).toFloat()
                cv.drawLine(cx + ca * r0, cy + sa * r0, cx + ca * (r0 + len), cy + sa * (r0 + len), p)
            }
            p.strokeWidth = 2 * d
            p.color = Engine.accent
            p.alpha = 90
            cv.drawCircle(cx, cy, r0 - 5 * d, p)
            p.style = Paint.Style.FILL
            p.color = Engine.accent
            p.alpha = (40 + 140 * pu).toInt()
            cv.drawCircle(cx, cy, r0 * 0.55f * (1f + pu * 0.35f), p)
            p.alpha = 255
            p.shader = LinearGradient(0f, base, 0f, 0f, intArrayOf(CYAN, VIO, PINK), floatArrayOf(0f, 0.55f, 1f), Shader.TileMode.CLAMP)
            return
        }
        if (style == 1) {
            line.reset()
            var lx = 0f
            var ly = 0f
            for (i in 0 until 32) {
                val x = (i + 0.5f) * bw
                val y = base - max(2 * d, disp[i] * up)
                if (i == 0) { line.moveTo(0f, y); line.lineTo(x, y) } else { val mx = (lx + x) / 2; line.cubicTo(mx, ly, mx, y, x, y) }
                lx = x
                ly = y
            }
            line.lineTo(width.toFloat(), ly)
            fill.set(line)
            fill.lineTo(width.toFloat(), base)
            fill.lineTo(0f, base)
            fill.close()
            p.alpha = 110
            cv.drawPath(fill, p)
            p.alpha = 255
            cv.drawPath(line, pl)
            return
        }
        if (style == 2) {
            val cy = height / 2f
            for (i in 0 until 32) {
                val bh = max(2 * d, disp[i] * (height * 0.46f))
                val x0 = i * bw + bw * 0.2f
                val x1 = i * bw + bw * 0.8f
                cv.drawRoundRect(x0, cy - bh, x1, cy + bh, rr, rr, pm)
            }
            return
        }
        for (i in 0 until 32) {
            val bh = max(3 * d, disp[i] * up)
            val x0 = i * bw + bw * 0.18f
            val x1 = i * bw + bw * 0.82f
            if (!Engine.videoMode) {
                p.alpha = (60 + 80 * Engine.surround).toInt()
                val ex = (2 + 6 * Engine.surround) * d
                cv.drawRoundRect(x0 - ex, base - bh - ex, x1 + ex, base, rr, rr, p)
            }
            p.alpha = 255
            cv.drawRoundRect(x0, base - bh, x1, base, rr, rr, p)
            val refH = max(0f, min(bh * 0.5f, (hh * 0.86f - 17 * d) - base - 8 * d))
            if (refH > 1f) cv.drawRoundRect(x0, base + 3 * d, x1, base + 3 * d + refH, rr, rr, p2)
            val py = base - max(bh, peak[i] * up) - 5 * d
            cv.drawRoundRect(x0, py, x1, py + 2.5f * d, rr, rr, pp)
        }
    }
}

class AuroraView(c: Context) : View(c) {
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val cols = intArrayOf(0xFFFFB3D9.toInt(), 0xFF9BEAFF.toInt(), 0xFFA8F0C6.toInt(), 0xFFFFE29A.toInt(), 0xFFD4B8FF.toInt())
    private var shaders: Array<RadialGradient>? = null
    private val m = Matrix()
    private val hsv = floatArrayOf(230f, 0.5f, 0.95f)

    override fun onSizeChanged(w: Int, h: Int, ow: Int, oh: Int) {
        val r = max(w, h) * 0.6f
        shaders = Array(cols.size) { RadialGradient(0f, 0f, r, cols[it], cols[it] and 0x00FFFFFF, Shader.TileMode.CLAMP) }
    }

    override fun onDraw(cv: Canvas) {
        val sh = shaders ?: return
        val t = SystemClock.uptimeMillis() / 1000.0
        hsv[0] = (220 + 70 * sin(t * 0.05)).toFloat()
        cv.drawColor(Color.HSVToColor(hsv))
        val w = width.toFloat()
        val h = height.toFloat()
        for (i in sh.indices) {
            val a = t * (0.05 + i * 0.013) + i * 1.7
            val x = w * (0.5 + 0.45 * sin(a))
            val y = h * (0.5 + 0.45 * cos(a * 0.8 + i))
            m.setTranslate(x.toFloat(), y.toFloat())
            sh[i].setLocalMatrix(m)
            p.shader = sh[i]
            p.alpha = (255 * (0.65 + 0.3 * sin(t * 0.07 * (i + 1) + i * 2.1))).toInt()
            cv.drawPaint(p)
        }
    }
}

class ParticleView(c: Context) : View(c) {
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val vp = Paint()
    private val n = 36
    private val px = FloatArray(n) { Math.random().toFloat() }
    private val py = FloatArray(n) { Math.random().toFloat() }
    private val ps = FloatArray(n) { 0.2f + Math.random().toFloat() * 0.8f }
    private var lastT = 0L
    private var amp = 0f
    private var prevAmp = 0f
    private val rx = FloatArray(4)
    private val ry = FloatArray(4)
    private val rt = FloatArray(4) { -1f }

    fun ripple(x: Float, y: Float) {
        for (k in 0 until 4) { if (rt[k] < 0f) { rx[k] = x; ry[k] = y; rt[k] = 0f; return } }
    }
    private val dn = c.resources.displayMetrics.density
    private val ringR = FloatArray(4) { -1f }
    private val ringC = IntArray(4)
    private var vig: RadialGradient? = null
    private var vigColor = 0
    private var barG: LinearGradient? = null
    private val bp = Paint()

    override fun onSizeChanged(w: Int, h: Int, ow: Int, oh: Int) { vigColor = 0 }

    override fun onDraw(cv: Canvas) {
        val now = SystemClock.uptimeMillis()
        val dt = if (lastT == 0L) 16f else min(64L, now - lastT).toFloat()
        lastT = now
        val pn = Engine.pulseNow()
        amp += (pn - amp) * 0.15f
        val acc = Engine.accent
        val vf = 0.1f + 0.9f * Engine.volFrac
        val w = width.toFloat()
        val h = height.toFloat()
        if (pn - prevAmp > 0.14f && pn > 0.25f && !Engine.videoMode) {
            for (k in 0 until 4) {
                if (ringR[k] < 0f) { ringR[k] = 0f; ringC[k] = if (k % 2 == 0) acc else PINK; break }
            }
        }
        prevAmp = pn
        if (amp > 0.03f && !Engine.videoMode) {
            if (vig == null || vigColor != acc) {
                vigColor = acc
                vig = RadialGradient(w / 2f, h / 2f, max(w, h) * 0.75f, intArrayOf(acc and 0x00FFFFFF, acc and 0x00FFFFFF, acc), floatArrayOf(0f, 0.6f, 1f), Shader.TileMode.CLAMP)
                barG = LinearGradient(0f, 0f, 0f, 46 * dn, acc, acc and 0x00FFFFFF, Shader.TileMode.CLAMP)
            }
            vp.shader = vig
            vp.alpha = (amp * 150 * vf).toInt().coerceIn(0, 170)
            cv.drawRect(0f, 0f, w, h, vp)
            bp.shader = barG
            bp.alpha = (amp * 240 * vf).toInt().coerceIn(0, 240)
            cv.drawRect(0f, 0f, w, 46 * dn, bp)
            cv.save()
            cv.translate(0f, h)
            cv.scale(1f, -1f)
            cv.drawRect(0f, 0f, w, 46 * dn, bp)
            cv.restore()
        }
        p.style = Paint.Style.STROKE
        val maxR = max(w, h) * 0.7f
        for (k in 0 until 4) {
            if (ringR[k] >= 0f) {
                ringR[k] += dt * 0.55f * dn
                if (ringR[k] > maxR) { ringR[k] = -1f; continue }
                val a = 1f - ringR[k] / maxR
                p.color = ringC[k]
                p.alpha = (110 * a * vf).toInt()
                p.strokeWidth = (3f + 6f * a) * dn
                cv.drawCircle(w / 2f, h * 0.38f, ringR[k], p)
            }
        }
        for (k in 0 until 4) {
            if (rt[k] >= 0f) {
                rt[k] += dt * 0.5f * dn
                val mr = 90 * dn
                if (rt[k] > mr) { rt[k] = -1f; continue }
                val a = 1f - rt[k] / mr
                p.style = Paint.Style.STROKE
                p.strokeWidth = 2.5f * dn
                p.color = acc
                p.alpha = (140 * a).toInt()
                cv.drawCircle(rx[k], ry[k], rt[k], p)
            }
        }
        p.style = Paint.Style.FILL
        for (i in 0 until n) {
            py[i] -= dt * 0.00004f * (0.05f + ps[i] * 0.1f + amp * 14f * (0.4f + ps[i]))
            if (py[i] < -0.05f) { py[i] = 1.05f; px[i] = Math.random().toFloat() }
            val x = px[i] * w + sin(now / 1500.0 + i).toFloat() * 10 * dn * (0.15f + amp)
            val y = py[i] * h
            val r = (1.5f + ps[i] * 3f + amp * 5f * ps[i]) * dn
            p.color = if (i % 3 == 0) acc else if (i % 3 == 1) VIO else PINK
            p.alpha = (20 + 30 * ps[i] + 50 * amp).toInt().coerceIn(0, 120)
            cv.drawCircle(x, y, r * 2.4f, p)
            p.alpha = (60 + 90 * ps[i] + 100 * amp).toInt().coerceIn(0, 230)
            cv.drawCircle(x, y, r, p)
        }
    }
}

object Boot { var done = false }

object Torch {
    @Volatile var enabled = false
    private var cm: CameraManager? = null
    private var id: String? = null
    private var maxLvl = 1
    private var last = -1
    private var lastT = 0L

    fun init(c: Context) {
        if (cm != null) return
        try {
            val m = c.getSystemService(Context.CAMERA_SERVICE) as CameraManager
            for (cid in m.cameraIdList) {
                val ch = m.getCameraCharacteristics(cid)
                if (ch.get(CameraCharacteristics.FLASH_INFO_AVAILABLE) == true && ch.get(CameraCharacteristics.LENS_FACING) == CameraCharacteristics.LENS_FACING_BACK) {
                    id = cid
                    if (Build.VERSION.SDK_INT >= 33) maxLvl = ch.get(CameraCharacteristics.FLASH_INFO_STRENGTH_MAXIMUM_LEVEL) ?: 1
                    break
                }
            }
            cm = m
        } catch (e: Throwable) {}
    }

    private var avg = 0f
    private var offAt = 0L
    private var lastBeat = 0L
    private var beatInt = 0f

    fun update(intensity: Float) {
        val now = SystemClock.uptimeMillis()
        avg += (intensity - avg) * 0.03f
        if (enabled && intensity > 0.1f && intensity > avg * 1.2f + 0.04f && now - lastBeat > 160L) {
            lastBeat = now
            offAt = now + 110L
            beatInt = intensity
        }
        val m = cm ?: return
        val cid = id ?: return
        if (now - lastT < 50L) return
        lastT = now
        val on = enabled && now < offAt
        val lvl = if (!on) 0 else if (maxLvl > 1) 1 + (beatInt.coerceIn(0f, 1f) * (maxLvl - 1)).toInt() else 1
        if (lvl == last) return
        last = lvl
        try {
            if (lvl == 0) m.setTorchMode(cid, false)
            else if (Build.VERSION.SDK_INT >= 33 && maxLvl > 1) m.turnOnTorchWithStrengthLevel(cid, lvl)
            else m.setTorchMode(cid, true)
        } catch (e: Throwable) {}
    }

    fun off() {
        last = -1
        offAt = 0L
        try {
            val m = cm
            val cid = id
            if (m != null && cid != null) m.setTorchMode(cid, false)
        } catch (e: Throwable) {}
    }
}

object OnlineAI {
    fun call(key: String, text: String, state: String, cb: (String?) -> Unit) {
        Thread {
            var out: String? = null
            try {
                val cn = URL("https://api.anthropic.com/v1/messages").openConnection() as java.net.HttpURLConnection
                cn.requestMethod = "POST"
                cn.connectTimeout = 10000
                cn.readTimeout = 25000
                cn.doOutput = true
                cn.setRequestProperty("x-api-key", key)
                cn.setRequestProperty("anthropic-version", "2023-06-01")
                cn.setRequestProperty("content-type", "application/json")
                val sys = "You control an Android audio mixer app. Reply ONLY with JSON: {\"reply\":\"short friendly reply in the user's language\",\"actions\":[...]}. Action objects: {\"do\":\"bass\",\"v\":0..1}, {\"do\":\"gain\",\"v\":-12..12 dB}, {\"do\":\"volume\",\"v\":0..1}, {\"do\":\"surround\",\"v\":0..1}, {\"do\":\"left\",\"v\":0..1}, {\"do\":\"right\",\"v\":0..1}, {\"do\":\"eq\",\"lo\":Hz,\"hi\":Hz,\"db\":-12..12}, {\"do\":\"preset\",\"v\":\"FLAT|BASS|VOCAL|TREBLE|ROCK|CHILL\"}, {\"do\":\"mixer\",\"v\":\"on|off\"}, {\"do\":\"auto\",\"v\":\"on|off\"}, {\"do\":\"media\",\"v\":\"play|pause|next|prev\"}, {\"do\":\"pair\",\"v\":\"off\"}. Current state: " + state
                val body = JSONObject()
                body.put("model", "claude-haiku-5-5")
                body.put("max_tokens", 500)
                body.put("system", sys)
                val msgs = JSONArray()
                msgs.put(JSONObject().put("role", "user").put("content", text))
                body.put("messages", msgs)
                cn.outputStream.use { it.write(body.toString().toByteArray()) }
                val code = cn.responseCode
                val txt = (if (code >= 200 && code < 300) cn.inputStream else cn.errorStream).bufferedReader().use { it.readText() }
                out = if (code >= 200 && code < 300) JSONObject(txt).getJSONArray("content").getJSONObject(0).getString("text") else "ERR " + code
            } catch (e: Throwable) { out = null }
            cb(out)
        }.start()
    }
}

object Announcer {
    private var tts: TextToSpeech? = null
    private var ready = false
    private var pending: String? = null
    private val h = Handler(Looper.getMainLooper())
    private var appCtx: Context? = null
    private var duck: AudioFocusRequest? = null

    private fun grab() {
        try {
            val am = appCtx?.getSystemService(AudioManager::class.java)
            val fr = AudioFocusRequest.Builder(AudioManager.AUDIOFOCUS_GAIN_TRANSIENT_MAY_DUCK)
                .setAudioAttributes(AudioAttributes.Builder().setUsage(AudioAttributes.USAGE_MEDIA).setContentType(AudioAttributes.CONTENT_TYPE_SPEECH).build())
                .setOnAudioFocusChangeListener { }
                .build()
            am?.requestAudioFocus(fr)
            duck = fr
        } catch (e: Throwable) {}
    }

    private fun release() {
        try {
            val f = duck
            if (f != null) appCtx?.getSystemService(AudioManager::class.java)?.abandonAudioFocusRequest(f)
        } catch (e: Throwable) {}
        duck = null
    }

    fun init(c: Context) {
        if (tts != null) return
        appCtx = c.applicationContext
        tts = TextToSpeech(c.applicationContext) { st ->
            if (st == TextToSpeech.SUCCESS) {
                try {
                    tts?.setLanguage(Locale.US)
                    tts?.setAudioAttributes(AudioAttributes.Builder().setUsage(AudioAttributes.USAGE_MEDIA).setContentType(AudioAttributes.CONTENT_TYPE_SPEECH).build())
                } catch (e: Throwable) {}
                tts?.setOnUtteranceProgressListener(object : UtteranceProgressListener() {
                    override fun onStart(id: String?) {}
                    override fun onDone(id: String?) { release() }
                    override fun onError(id: String?) { release() }
                })
                ready = true
                val p = pending
                pending = null
                if (p != null) { grab(); tts?.speak(p, TextToSpeech.QUEUE_FLUSH, null, "ann") }
            }
        }
    }

    fun say(text: String, delayMs: Long) {
        h.postDelayed({
            if (ready) { grab(); tts?.speak(text, TextToSpeech.QUEUE_FLUSH, null, "ann") } else pending = text
        }, delayMs)
    }
}

class HudLinear(c: Context) : LinearLayout(c) {
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val d = c.resources.displayMetrics.density
    init { setWillNotDraw(false) }

    override fun dispatchDraw(cv: Canvas) {
        super.dispatchDraw(cv)
        p.style = Paint.Style.STROKE
        p.strokeWidth = 2 * d
        p.strokeCap = Paint.Cap.ROUND
        p.color = Engine.accent
        p.alpha = 200
        val l = 14 * d
        val m = 6 * d
        val w = width.toFloat()
        val h = height.toFloat()
        cv.drawLine(m, m + l, m, m, p); cv.drawLine(m, m, m + l, m, p)
        cv.drawLine(w - m - l, m, w - m, m, p); cv.drawLine(w - m, m, w - m, m + l, p)
        cv.drawLine(m, h - m - l, m, h - m, p); cv.drawLine(m, h - m, m + l, h - m, p)
        cv.drawLine(w - m - l, h - m, w - m, h - m, p); cv.drawLine(w - m, h - m - l, w - m, h - m, p)
    }
}

object Chat { val msgs = ArrayList<Pair<String, Boolean>>() }

class EqView(c: Context, private val rows: Int, private val onUser: () -> Unit) : View(c) {
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val per = 32 / rows
    private var act = -1
    private val shown = FloatArray(32)
    private var gs: LinearGradient? = null
    private val gm = Matrix()

    override fun onSizeChanged(w: Int, h: Int, ow: Int, oh: Int) {
        gs = LinearGradient(0f, 0f, 0f, h / rows.toFloat(), intArrayOf(PINK, VIO, CYAN), null, Shader.TileMode.CLAMP)
    }
    private val labs = Array(32) { i ->
        val f = Engine.freqs[i]
        if (f < 1000) f.roundToInt().toString() else if (f < 10000) String.format("%.1fk", f / 1000) else (f / 1000).roundToInt().toString() + "k"
    }

    private fun top(row: Int) = row * height / rows.toFloat() + 24 * d
    private fun bot(row: Int) = (row + 1) * height / rows.toFloat() - 26 * d

    override fun onDraw(cv: Canvas) {
        var anim = false
        for (i in 0 until 32) {
            val dd = Engine.bands[i] - shown[i]
            if (abs(dd) <= 0.02f) shown[i] = Engine.bands[i] else { shown[i] += dd * 0.35f; anim = true }
        }
        if (anim) postInvalidateOnAnimation()
        val colW = width / per.toFloat()
        val hw = min(9 * d, colW * 0.42f)
        for (row in 0 until rows) {
            p.style = Paint.Style.FILL
            p.color = MUTED
            p.textSize = 11 * d
            p.textAlign = Paint.Align.LEFT
            val title = if (rows == 1) "20 Hz – 20 kHz" else if (row == 0) "20 – 570 Hz" else "700 Hz – 20 kHz"
            cv.drawText(title, 8 * d, row * height / rows.toFloat() + 16 * d, p)
            val y0 = top(row)
            val y1 = bot(row)
            val yc = (y0 + y1) / 2
            for (col in 0 until per) {
                val i = row * per + col
                val cx = (col + 0.5f) * colW
                p.style = Paint.Style.STROKE
                p.strokeWidth = 4 * d
                p.strokeCap = Paint.Cap.ROUND
                p.color = 0x22FFFFFF
                cv.drawLine(cx, y0, cx, y1, p)
                val y = y0 + (12 - shown[i]) / 24f * (y1 - y0)
                val g2 = gs
                if (g2 != null) { gm.setTranslate(0f, row * height / rows.toFloat()); g2.setLocalMatrix(gm); p.shader = g2 } else p.color = CYAN
                p.strokeWidth = 5 * d
                cv.drawLine(cx, yc, cx, y, p)
                p.shader = null
                p.style = Paint.Style.FILL
                p.color = 0x44FFFFFF
                cv.drawCircle(cx, y, hw * 1.35f, p)
                p.color = TX
                cv.drawCircle(cx, y, hw * 0.8f, p)
                p.color = MUTED
                p.textSize = 9 * d
                p.textAlign = Paint.Align.CENTER
                cv.drawText(labs[i], cx, y1 + 20 * d, p)
            }
        }
    }

    private fun setFrom(y: Float) {
        val row = act / per
        val y0 = top(row)
        val y1 = bot(row)
        val nv = (12 - (y - y0) / (y1 - y0) * 24f).coerceIn(-12f, 12f)
        if (abs(nv - Engine.bands[act]) > 0.05f) { Engine.bands[act] = nv; Engine.requestApply(); invalidate() }
    }

    override fun onTouchEvent(e: MotionEvent): Boolean {
        parent?.requestDisallowInterceptTouchEvent(true)
        when (e.action) {
            MotionEvent.ACTION_DOWN -> {
                val row = (e.y / (height / rows.toFloat())).toInt().coerceIn(0, rows - 1)
                val col = (e.x / (width / per.toFloat())).toInt().coerceIn(0, per - 1)
                act = row * per + col
                onUser()
                setFrom(e.y)
            }
            MotionEvent.ACTION_MOVE -> if (act >= 0) setFrom(e.y)
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> act = -1
        }
        return true
    }
}

val RAINBOW = intArrayOf(0xFFFF5C5C.toInt(), 0xFFFFA94D.toInt(), 0xFFFFE066.toInt(), 0xFF69DB7C.toInt(), 0xFF4DABF7.toInt(), 0xFFB197FC.toInt())

class RainbowTextView(c: Context) : TextView(c) {
    private var sh: LinearGradient? = null
    private val m = Matrix()

    override fun onSizeChanged(w: Int, h: Int, ow: Int, oh: Int) {
        super.onSizeChanged(w, h, ow, oh)
        val cols = IntArray(RAINBOW.size + 1) { if (it < RAINBOW.size) RAINBOW[it] else RAINBOW[0] }
        sh = LinearGradient(0f, 0f, max(1, w).toFloat(), 0f, cols, null, Shader.TileMode.REPEAT)
    }

    override fun onDraw(cv: Canvas) {
        val s = sh
        if (s != null) {
            m.setTranslate((SystemClock.uptimeMillis() % 4000L) / 4000f * width, 0f)
            s.setLocalMatrix(m)
            paint.shader = s
        }
        super.onDraw(cv)
        postInvalidateOnAnimation()
    }
}

class Band5View(c: Context, private val vals: FloatArray, private val onUser: (Int, Float) -> Unit) : View(c) {
    private val d = c.resources.displayMetrics.density
    private val p = Paint(Paint.ANTI_ALIAS_FLAG)
    private val labs = arrayOf("60", "250", "1k", "4k", "12k")
    private var act = -1

    override fun onMeasure(w: Int, h: Int) {
        setMeasuredDimension(View.MeasureSpec.getSize(w), (150 * d).toInt())
    }

    private fun y0() = 18 * d
    private fun y1() = height - 26 * d

    override fun onDraw(cv: Canvas) {
        val colW = width / 5f
        val a = y0()
        val b = y1()
        val yc = (a + b) / 2
        for (i in 0 until 5) {
            val cx = (i + 0.5f) * colW
            p.style = Paint.Style.STROKE
            p.strokeWidth = 5 * d
            p.strokeCap = Paint.Cap.ROUND
            p.color = 0x22FFFFFF
            cv.drawLine(cx, a, cx, b, p)
            val y = a + (12 - vals[i]) / 24f * (b - a)
            p.color = RAINBOW[i]
            cv.drawLine(cx, yc, cx, y, p)
            p.style = Paint.Style.FILL
            p.color = (RAINBOW[i] and 0x00FFFFFF) or 0x44000000
            cv.drawCircle(cx, y, 15 * d, p)
            p.color = TX
            cv.drawCircle(cx, y, 9 * d, p)
            p.color = RAINBOW[i]
            cv.drawCircle(cx, y, 5 * d, p)
            p.color = MUTED
            p.textSize = 11 * d
            p.textAlign = Paint.Align.CENTER
            val v = vals[i]
            cv.drawText((if (v > 0) "+" else "") + v.roundToInt() + " dB", cx, a - 5 * d, p)
            cv.drawText(labs[i], cx, b + 18 * d, p)
        }
    }

    override fun onTouchEvent(e: MotionEvent): Boolean {
        parent?.requestDisallowInterceptTouchEvent(true)
        when (e.action) {
            MotionEvent.ACTION_DOWN, MotionEvent.ACTION_MOVE -> {
                if (e.action == MotionEvent.ACTION_DOWN) act = (e.x / (width / 5f)).toInt().coerceIn(0, 4)
                if (act >= 0) {
                    val nv = (((12 - (e.y - y0()) / (y1() - y0()) * 24f) * 2).roundToInt() / 2f).coerceIn(-12f, 12f)
                    if (nv != vals[act]) { vals[act] = nv; onUser(act, nv); invalidate() }
                }
            }
            MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> act = -1
        }
        return true
    }
}

class MainActivity : Activity(), SensorEventListener {
    private val ui = Handler(Looper.getMainLooper())
    private val d by lazy { resources.displayMetrics.density }
    private lateinit var pages: Array<View>
    private lateinit var tabs: Array<TextView>
    private lateinit var spec: SpectrumView
    private lateinit var eqv: EqView
    private lateinit var kB: KnobView
    private lateinit var kV: KnobView
    private lateinit var permTv: TextView
    private lateinit var powerTv: TextView
    private lateinit var pairTv: TextView
    private lateinit var lightTv: TextView
    private var pairDlg: AlertDialog? = null
    private lateinit var pairBody: LinearLayout
    private var pairSig = ""
    private lateinit var pairPageBody: LinearLayout
    private var pairPgSig = "x"
    private val pairRefs = ArrayList<() -> Unit>()
    private var pairStTv: TextView? = null
    private var popup: AlertDialog? = null
    private var lastPairOn = false
    private lateinit var liveTv: TextView
    private lateinit var ctrRow: LinearLayout
    private var askedLive = false
    private var emptyAt = 0L
    private var lastE = 0L
    private var lastAtt = 0L
    private lateinit var kVol: KnobView
    private lateinit var kSur: KnobView
    private lateinit var kL: KnobView
    private lateinit var kR: KnobView
    private var lastVol = -1
    private val am by lazy { getSystemService(AudioManager::class.java) }
    private lateinit var st: TextView
    private lateinit var an: TextView
    private lateinit var eqSt: TextView
    private lateinit var mM: TextView
    private lateinit var mA: TextView
    private lateinit var log: LinearLayout
    private lateinit var logSv: ScrollView
    private var tab = 0
    private var land = false
    private var startTab = 0
    private lateinit var bgIv: ImageView
    private lateinit var aurora: AuroraView
    private lateinit var dimV: View
    private var standby = true
    private var hasArt = false
    private var lastA = 0L
    private lateinit var particles: ParticleView
    private var lastP = 0L
    private var lastArtVer = -1
    private lateinit var sleepChip: TextView
    private lateinit var shakeChip: TextView
    private lateinit var capChip: TextView
    private var sleepEnd = 0L
    private var sleepStep = 0
    private var preSleepVol = -1
    private var shakeOn = false
    private var lastShake = 0L
    private var capPct = 0
    private var onlineOn = false
    private lateinit var onlineChip: TextView
    private lateinit var colL: LinearLayout
    private lateinit var colR: LinearLayout
    private lateinit var ttlView: RainbowTextView
    private val hsvA = FloatArray(3)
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
            val granted = checkSelfPermission(Manifest.permission.RECORD_AUDIO) == PackageManager.PERMISSION_GRANTED
            val nowT = SystemClock.uptimeMillis()
            val playingNow = ctl?.playbackState?.state == PlaybackState.STATE_PLAYING
            if (granted && nowT - lastAtt > 2500 && (!Engine.visOk || (playingNow && nowT - Engine.lastFft > 4000))) {
                lastAtt = nowT
                if (Engine.visOk) Engine.preferGlobal = !Engine.preferGlobal
                Engine.attach()
            }
            permTv.visibility = if (granted) View.GONE else View.VISIBLE
            val note = if (!granted && !PairLink.liveIn) "Hindi gagana ang spectrum at Auto kung walang Record audio permission."
                else if (!Engine.visOk && !PairLink.liveIn) "Spectrum error: " + Engine.visErr
                else if (playingNow && nowT - Engine.lastFft > 4000) "Naghihintay ng data mula sa Android…"
                else if (!Engine.enabled) "Naka-OFF ang mixer. Normal ang tunog."
                else Engine.note
            if (tab == 0) {
                val pl = if (PairLink.on) "\n" + (if (PairLink.role == 'H') "PAIRING MODE IS ON" else "PAIR MODE ON") + " • " + PairLink.statusText() else ""
                spec.label = routeLabel()
                setT(st, note + pl)
            }
            updateMedia()
            if (tab == 1) { setT(eqSt, if (Engine.auto) "Auto: " + note else "Manual: drag the bands."); if (Engine.auto) eqv.invalidate() }
            if (tab == 2) setT(an, note)
            val curV = am.getStreamVolume(AudioManager.STREAM_MUSIC)
            Engine.volFrac = curV.toFloat() / max(1, am.getStreamMaxVolume(AudioManager.STREAM_MUSIC))
            if (curV != lastVol && !kVol.dragging) {
                lastVol = curV
                kVol.show(curV.toFloat() / max(1, am.getStreamMaxVolume(AudioManager.STREAM_MUSIC)))
            }
            if (sleepEnd > 0L) {
                val rem = sleepEnd - nowT
                if (rem <= 0L) {
                    ctl?.transportControls?.pause()
                    if (preSleepVol >= 0) { try { am.setStreamVolume(AudioManager.STREAM_MUSIC, preSleepVol, 0) } catch (e: Throwable) {}; preSleepVol = -1 }
                    sleepEnd = 0L
                    sleepStep = 0
                } else if (rem < 20000L) {
                    if (preSleepVol < 0) preSleepVol = curV
                    try { am.setStreamVolume(AudioManager.STREAM_MUSIC, (preSleepVol * rem / 20000f).toInt().coerceAtLeast(0), 0) } catch (e: Throwable) {}
                }
            }
            setT(sleepChip, if (sleepEnd > 0L) "SLEEP " + ((sleepEnd - nowT) / 60000 + 1) + "m" else "SLEEP OFF")
            if (capPct > 0) {
                val capV = (am.getStreamMaxVolume(AudioManager.STREAM_MUSIC) * capPct / 100f).toInt()
                if (curV > capV) { try { am.setStreamVolume(AudioManager.STREAM_MUSIC, capV, 0) } catch (e: Throwable) {} }
            }
            if (lastPairOn != PairLink.on) { lastPairOn = PairLink.on; updatePair() }
            if (pairDlg != null) { refreshPair(); attachPress(pairBody) }
            val paired = PairLink.members.isNotEmpty()
            val want = if (paired) View.VISIBLE else View.GONE
            if (tabs[3].visibility != want) tabs[3].visibility = want
            if (!paired && tab == 3) show(0)
            if (tab == 3) { refreshPairPage(); attachPress(pairPageBody) }
            checkIncoming()
            if (PairLink.on && PairLink.role == 'H' && PairLink.members.isNotEmpty() && !Broadcaster.running && !askedLive) { askedLive = true; startLive() }
            if (PairLink.members.isEmpty()) {
                askedLive = false
                if (Broadcaster.running) { if (emptyAt == 0L) emptyAt = SystemClock.uptimeMillis() else if (SystemClock.uptimeMillis() - emptyAt > 8000) { Broadcaster.stop(); emptyAt = 0L } }
            } else emptyAt = 0L
            ui.postDelayed(this, 250)
        }
    }

    private var lastT = 0L
    private val frameCb = object : Choreographer.FrameCallback {
        override fun doFrame(t: Long) {
            if (tab == 0) spec.invalidate()
            if (aurora.visibility == View.VISIBLE) aurora.invalidate()
            run {
                particles.invalidate()
                val pu = Engine.pulseNow()
                artIv.scaleX = 1f + 0.07f * pu
                artIv.scaleY = 1f + 0.07f * pu
            }
            if (tab == 1 && Engine.auto) eqv.invalidate()
            if (Torch.enabled) Torch.update(Engine.pulseNow() * (0.35f + 0.65f * Engine.volFrac))
            val pu2 = Engine.pulseNow()
            ttlView.setShadowLayer(1f + 10f * pu2 * dp(1), 2f * pu2 * dp(2), 0f, Engine.accent)
            ttlView.translationX = if (pu2 > 0.75f) (Math.random().toFloat() - 0.5f) * dp(4) else 0f
            if (!hasArt) {
                hsvA[0] = (SystemClock.uptimeMillis() / 50f) % 360f
                hsvA[1] = 0.6f
                hsvA[2] = 1f
                Engine.accent = Color.HSVToColor(hsvA)
            }
            Choreographer.getInstance().postFrameCallback(this)
        }
    }

    private fun routeLabel(): String {
        var bt = false
        var aux = false
        try {
            for (dv in am.getDevices(AudioManager.GET_DEVICES_OUTPUTS)) {
                val t = dv.type
                if (t == AudioDeviceInfo.TYPE_BLUETOOTH_A2DP || t == 26 || t == 27) bt = true
                else if (t == AudioDeviceInfo.TYPE_WIRED_HEADPHONES || t == AudioDeviceInfo.TYPE_WIRED_HEADSET || t == AudioDeviceInfo.TYPE_USB_HEADSET || t == AudioDeviceInfo.TYPE_USB_DEVICE || t == AudioDeviceInfo.TYPE_LINE_ANALOG || t == AudioDeviceInfo.TYPE_AUX_LINE) aux = true
            }
        } catch (e: Throwable) {}
        return if (aux) "AUX MODE" else if (bt) "BLUETOOTH MODE" else "PHONE"
    }

    private fun goFull() {
        try {
            if (Build.VERSION.SDK_INT >= 30) {
                val ic = window.insetsController
                if (ic != null) {
                    ic.hide(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                    ic.systemBarsBehavior = WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
                }
            } else {
                window.decorView.systemUiVisibility = View.SYSTEM_UI_FLAG_HIDE_NAVIGATION or View.SYSTEM_UI_FLAG_FULLSCREEN or View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY or View.SYSTEM_UI_FLAG_LAYOUT_STABLE or View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION or View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN
            }
        } catch (e: Throwable) {}
    }

    override fun onWindowFocusChanged(hasFocus: Boolean) {
        super.onWindowFocusChanged(hasFocus)
        if (hasFocus) goFull()
    }

    private fun setT(v: TextView, t: String) { if (v.text.toString() != t) v.text = t }

    private fun dp(x: Int) = (x * d).toInt()
    private fun tv(t: String, sz: Float, col: Int): TextView {
        val v = TextView(this)
        v.text = t; v.textSize = sz; v.setTextColor(col)
        if (col != DARK) v.setShadowLayer(3 * d, 0f, 1f * d, 0x66000000)
        return v
    }
    private fun bg(col: Int, r: Int): Drawable {
        val g = GradientDrawable()
        g.cornerRadius = r * d
        val red = 0xFFFF8A8A.toInt()
        var accent = true
        if (col == GOLD) { g.setOrientation(GradientDrawable.Orientation.LEFT_RIGHT); g.setColors(intArrayOf(GOLD, CYAN)) }
        else if (col == CYAN) { g.setOrientation(GradientDrawable.Orientation.LEFT_RIGHT); g.setColors(intArrayOf(CYAN, 0xFF7CF5C8.toInt())) }
        else if (col == red) { g.setOrientation(GradientDrawable.Orientation.LEFT_RIGHT); g.setColors(intArrayOf(red, PINK)) }
        else { g.setColor(col); accent = false }
        val glass = (col ushr 24) < 0xC0
        if (glass) g.setStroke(dp(1), 0x40FFFFFF)
        if (!glass && !accent) return g
        val gl = GradientDrawable(GradientDrawable.Orientation.TOP_BOTTOM,
            intArrayOf(if (accent) 0x66FFFFFF else 0x2EFFFFFF, if (accent) 0x14FFFFFF else 0x08FFFFFF, 0x00FFFFFF))
        gl.cornerRadius = r * d
        return LayerDrawable(arrayOf<Drawable>(g, gl))
    }

    private fun attachPress(v: View) {
        if (v is SeekBar || v is KnobView || v is EqView || v is Band5View || v is SpectrumView) return
        if (v.hasOnClickListeners() && v.tag != "p") {
            v.tag = "p"
            v.setOnTouchListener { view, e ->
                when (e.action) {
                    MotionEvent.ACTION_DOWN -> view.animate().scaleX(0.93f).scaleY(0.93f).setDuration(90).start()
                    MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> view.animate().scaleX(1f).scaleY(1f).setDuration(280).setInterpolator(OvershootInterpolator(3f)).start()
                }
                false
            }
        }
        if (v is ViewGroup) for (i in 0 until v.childCount) attachPress(v.getChildAt(i))
    }

    private fun lp(w: Int, h: Int, wt: Float = 0f) = LinearLayout.LayoutParams(w, h, wt)

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        window.statusBarColor = BG
        window.navigationBarColor = 0xFF0C0D14.toInt()
        land = resources.configuration.orientation == android.content.res.Configuration.ORIENTATION_LANDSCAPE
        startTab = b?.getInt("tab") ?: 0
        if (b == null) Engine.load(this)
        if (b == null) {
            val need = ArrayList<String>()
            if (Build.VERSION.SDK_INT >= 33) need.add(Manifest.permission.POST_NOTIFICATIONS)
            need.add(Manifest.permission.RECORD_AUDIO)
            requestPermissions(need.toTypedArray(), 1)
        }
        startForegroundService(Intent(this, MixerService::class.java))
        try { window.attributes.layoutInDisplayCutoutMode = WindowManager.LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_SHORT_EDGES } catch (e: Throwable) {}
        build()
        goFull()
        loop.run()
        Choreographer.getInstance().postFrameCallback(frameCb)
    }

    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        Engine.attach()
        if (requestCode == 2 && grantResults.isNotEmpty() && grantResults[0] != PackageManager.PERMISSION_GRANTED)
            startActivity(Intent(Settings.ACTION_APPLICATION_DETAILS_SETTINGS, Uri.parse("package:" + packageName)))
    }

    private var tx = 0f
    private var ty = 0f

    override fun onSensorChanged(e: SensorEvent) {
        tx += ((-e.values[0] / 9.8f).coerceIn(-1f, 1f) - tx) * 0.08f
        ty += ((e.values[1] / 9.8f).coerceIn(-1f, 1f) - ty) * 0.08f
        val k = dp(5).toFloat()
        aurora.translationX = tx * k
        aurora.translationY = ty * k
        bgIv.translationX = tx * k
        bgIv.translationY = ty * k
        particles.translationX = tx * k * 1.8f
        particles.translationY = ty * k * 1.8f
        if (shakeOn) {
            val ax = e.values[0]
            val ay = e.values[1]
            val az = e.values[2]
            val g = sqrt(ax * ax + ay * ay + az * az)
            val tn = SystemClock.uptimeMillis()
            if (abs(g - 9.8f) > 13f && tn - lastShake > 1200L) {
                lastShake = tn
                ctl?.transportControls?.skipToNext()
            }
        }
    }

    override fun onAccuracyChanged(sn: Sensor?, a: Int) {}

    override fun onResume() {
        super.onResume()
        val sm = getSystemService(SensorManager::class.java)
        val acc = sm.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)
        if (acc != null) sm.registerListener(this, acc, SensorManager.SENSOR_DELAY_GAME)
    }

    override fun onPause() {
        super.onPause()
        Engine.save(this)
        if (Torch.enabled) Torch.off()
        try { getSystemService(SensorManager::class.java).unregisterListener(this) } catch (e: Throwable) {}
    }

    override fun dispatchTouchEvent(ev: MotionEvent): Boolean {
        if (ev.action == MotionEvent.ACTION_DOWN) {
            try {
                val loc = IntArray(2)
                particles.getLocationOnScreen(loc)
                particles.ripple((ev.rawX - loc[0]) / particles.scaleX, (ev.rawY - loc[1]) / particles.scaleY)
            } catch (e: Throwable) {}
        }
        return super.dispatchTouchEvent(ev)
    }

    override fun onSaveInstanceState(o: Bundle) {
        super.onSaveInstanceState(o)
        o.putInt("tab", tab)
    }

    override fun onDestroy() {
        ui.removeCallbacks(loop)
        pairDlg?.dismiss()
        popup?.dismiss()
        Choreographer.getInstance().removeFrameCallback(frameCb)
        super.onDestroy()
    }

    private fun build() {
        val root = LinearLayout(this)
        root.orientation = if (land) LinearLayout.HORIZONTAL else LinearLayout.VERTICAL
        root.setPadding(0, dp(if (land) 6 else 28), 0, 0)
        val frame = FrameLayout(this)
        pages = arrayOf(mixerPage(), eqPage(), aiPage(), pairPage())
        for (pg in pages) frame.addView(pg, FrameLayout.LayoutParams(-1, -1))
        val nav = LinearLayout(this)
        nav.orientation = if (land) LinearLayout.VERTICAL else LinearLayout.HORIZONTAL
        nav.background = bg(0xB30C0D1E.toInt(), 26)
        nav.setPadding(dp(8), dp(6), dp(8), dp(8))
        val names = arrayOf("MIXER", "EQ", "AI", "PAIR")
        tabs = Array(4) { i ->
            val t: TextView = if (i == 3) RainbowTextView(this) else tv(names[i], 14f, MUTED)
            if (i == 3) { t.text = names[i]; t.textSize = 14f; t.typeface = Typeface.DEFAULT_BOLD }
            t.gravity = Gravity.CENTER
            t.setPadding(0, dp(12), 0, dp(12))
            t.letterSpacing = 0.12f
            t.textSize = 12f
            t.setOnClickListener { show(i) }
            t
        }
        for (t in tabs) nav.addView(t, if (land) lp(-1, 0, 1f) else lp(0, -2, 1f))
        if (land) {
            val nl = lp(dp(104), -1)
            nl.setMargins(dp(10), dp(10), 0, dp(10))
            root.addView(nav, nl)
            root.addView(frame, lp(0, -1, 1f))
        } else {
            root.addView(frame, lp(-1, 0, 1f))
            val nl = lp(-1, -2)
            nl.setMargins(dp(14), 0, dp(14), dp(12))
            root.addView(nav, nl)
        }
        val stack = FrameLayout(this)
        stack.setBackgroundColor(BG)
        bgIv = ImageView(this)
        bgIv.scaleType = ImageView.ScaleType.CENTER_CROP
        bgIv.alpha = 0f
        aurora = AuroraView(this)
        stack.addView(aurora, FrameLayout.LayoutParams(-1, -1))
        stack.addView(bgIv, FrameLayout.LayoutParams(-1, -1))
        dimV = View(this)
        dimV.setBackgroundColor(0x59070810.toInt())
        dimV.alpha = 0f
        stack.addView(dimV, FrameLayout.LayoutParams(-1, -1))
        particles = ParticleView(this)
        aurora.scaleX = 1.1f
        aurora.scaleY = 1.1f
        bgIv.scaleX = 1.1f
        bgIv.scaleY = 1.1f
        particles.scaleX = 1.12f
        particles.scaleY = 1.12f
        stack.addView(particles, FrameLayout.LayoutParams(-1, -1))
        stack.addView(root, FrameLayout.LayoutParams(-1, -1))
        if (!Boot.done) {
            Boot.done = true
            val bt = TextView(this)
            bt.typeface = Typeface.MONOSPACE
            bt.textSize = 13f
            bt.setTextColor(Engine.accent)
            bt.letterSpacing = 0.15f
            bt.gravity = Gravity.CENTER
            bt.setBackgroundColor(BG)
            bt.text = "SOUND MIXER\n> INITIALIZING AUDIO CORE"
            stack.addView(bt, FrameLayout.LayoutParams(-1, -1))
            ui.postDelayed({ bt.text = "SOUND MIXER\n> AUDIO CORE ONLINE" }, 500)
            ui.postDelayed({ bt.animate().alpha(0f).setDuration(450).withEndAction { stack.removeView(bt) }.start() }, 1000)
        }
        setContentView(stack)
        tabs[3].visibility = View.GONE
        show(startTab)
        setAuto(Engine.auto)
        attachPress(stack)
    }

    private fun show(i: Int) {
        tab = i
        for (k in 0..3) {
            pages[k].visibility = if (k == i) View.VISIBLE else View.GONE
            tabs[k].setTextColor(if (k == i) DARK else MUTED)
            tabs[k].background = if (k == i) (if (k == 3) bg(0x40FFFFFF, 20) else bg(GOLD, 20)) else null
        }
        val pgi = pages[i]
        pgi.alpha = 0f
        pgi.translationY = dp(14).toFloat()
        pgi.scaleX = 0.96f
        pgi.scaleY = 0.96f
        pgi.animate().alpha(1f).translationY(0f).scaleX(1f).scaleY(1f).setDuration(300).setInterpolator(OvershootInterpolator(1.2f)).start()
        tabs[i].performHapticFeedback(HapticFeedbackConstants.CLOCK_TICK)
        if (i == 3) refreshPairPage()
    }

    private fun mixerPage(): View {
        val hdr = LinearLayout(this)
        hdr.gravity = Gravity.CENTER_VERTICAL
        val ttl = RainbowTextView(this)
        ttl.text = "SOUND MIXER"
        ttl.textSize = if (land) 14f else 18f
        ttl.typeface = Typeface.DEFAULT_BOLD
        ttl.letterSpacing = 0.14f
        ttlView = ttl
        hdr.addView(ttl, lp(0, -2, 1f))
        lightTv = tv("LIGHT", 13f, TX)
        lightTv.gravity = Gravity.CENTER
        lightTv.setPadding(dp(10), dp(8), dp(10), dp(8))
        lightTv.setOnClickListener {
            Torch.init(applicationContext)
            Torch.enabled = !Torch.enabled
            if (!Torch.enabled) Torch.off()
            updateLight()
        }
        val lm = lp(-2, -2)
        lm.rightMargin = dp(6)
        hdr.addView(lightTv, lm)
        updateLight()
        pairTv = tv("PAIR", 13f, TX)
        pairTv.gravity = Gravity.CENTER
        pairTv.setPadding(dp(12), dp(8), dp(12), dp(8))
        pairTv.setOnClickListener { showPairDialog() }
        val pm = lp(-2, -2)
        pm.rightMargin = dp(6)
        hdr.addView(pairTv, pm)
        updatePair()
        powerTv = tv("ON", 13f, DARK)
        powerTv.gravity = Gravity.CENTER
        powerTv.setPadding(dp(12), dp(8), dp(12), dp(8))
        powerTv.setOnClickListener { setPower(!Engine.enabled) }
        hdr.addView(powerTv, lp(-2, -2))
        setPower(getSharedPreferences("mix", MODE_PRIVATE).getBoolean("on", true))
        st = tv("", 12f, MUTED)
        st.setPadding(0, dp(8), 0, dp(6))
        st.typeface = Typeface.MONOSPACE
        permTv = tv("Payagan ang Record audio para gumana ang spectrum", 13f, DARK)
        permTv.gravity = Gravity.CENTER
        permTv.setPadding(dp(10), dp(10), dp(10), dp(10))
        permTv.background = bg(GOLD, 12)
        permTv.visibility = View.GONE
        permTv.setOnClickListener { requestPermissions(arrayOf(Manifest.permission.RECORD_AUDIO), 2) }
        val pl = lp(-1, -2)
        pl.bottomMargin = dp(8)
        spec = SpectrumView(this)
        spec.background = bg(0x40080A18, 20)
        spec.setOnClickListener { spec.style = (spec.style + 1) % 2 }
        kB = KnobView(this, 0f, { "${(it * 100).roundToInt()}%" }) { Engine.bass = it; Engine.requestApply() }
        kV = KnobView(this, 0.5f, { "${((it - 0.5f) * 24).roundToInt()} dB" }) { Engine.gainDb = (it - 0.5f) * 24f; Engine.requestApply() }
        kVol = KnobView(this, 0.5f, { "${(it * 100).roundToInt()}%" }) {
            try {
                val mx = am.getStreamMaxVolume(AudioManager.STREAM_MUSIC)
                am.setStreamVolume(AudioManager.STREAM_MUSIC, (it * mx).roundToInt(), 0)
                Engine.volFrac = it
            } catch (e: Throwable) {}
        }
        kSur = KnobView(this, 0f, { "${(it * 100).roundToInt()}%" }) { Engine.surround = it; Engine.requestApply() }
        kL = KnobView(this, 1f, { "${(it * 100).roundToInt()}%" }) { Engine.chL = chDb(it); Engine.requestApply() }
        kR = KnobView(this, 1f, { "${(it * 100).roundToInt()}%" }) { Engine.chR = chDb(it); Engine.requestApply() }
        for (k in arrayOf(kB, kV, kVol, kSur, kL, kR)) k.sizeDp = if (land) 62 else 88
        kL.show(chV(Engine.chL))
        kR.show(chV(Engine.chR))
        kB.show(Engine.bass)
        kV.show(Engine.gainDb / 24f + 0.5f)
        kSur.show(Engine.surround)
        kVol.show(am.getStreamVolume(AudioManager.STREAM_MUSIC).toFloat() / max(1, am.getStreamMaxVolume(AudioManager.STREAM_MUSIC)))
        fun col(k: View, name: String): LinearLayout {
            val l = LinearLayout(this)
            l.orientation = LinearLayout.VERTICAL
            l.gravity = Gravity.CENTER_HORIZONTAL
            l.addView(k)
            val t = tv(name, 12f, TX)
            t.setPadding(0, dp(4), 0, 0)
            l.addView(t)
            return l
        }
        val r1 = LinearLayout(this)
        r1.setPadding(0, dp(if (land) 2 else 14), 0, 0)
        r1.addView(col(kB, "Bass Booster"), lp(0, -2, 1f))
        r1.addView(col(kV, "Volume Gain"), lp(0, -2, 1f))
        r1.addView(col(kVol, "Volume"), lp(0, -2, 1f))
        val r2 = LinearLayout(this)
        r2.setPadding(0, dp(if (land) 6 else 10), 0, dp(if (land) 0 else 8))
        r2.addView(col(kSur, "Surround"), lp(0, -2, 1f))
        colL = col(kL, "L Channel")
        colR = col(kR, "R Channel")
        r2.addView(colL, lp(0, -2, 1f))
        r2.addView(colR, lp(0, -2, 1f))
        if (land) {
            val left = LinearLayout(this)
            left.orientation = LinearLayout.VERTICAL
            left.setPadding(dp(14), dp(8), dp(6), dp(8))
            left.addView(hdr)
            left.addView(permTv, pl)
            left.addView(spec, lp(-1, 0, 1f))
            left.addView(st)
            val mid = LinearLayout(this)
            mid.orientation = LinearLayout.VERTICAL
            mid.gravity = Gravity.CENTER
            mid.setPadding(dp(6), dp(8), dp(6), dp(8))
            mid.addView(r1)
            mid.addView(r2)
            val right = LinearLayout(this)
            right.orientation = LinearLayout.VERTICAL
            right.gravity = Gravity.CENTER
            right.setPadding(dp(6), dp(8), dp(14), dp(8))
            right.addView(mediaCard(), lp(-1, -2))
            val wide = LinearLayout(this)
            wide.addView(left, lp(0, -1, 1f))
            wide.addView(mid, lp(0, -1, 1f))
            wide.addView(right, lp(0, -1, 1f))
            return wide
        }
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        c.setPadding(dp(16), dp(12), dp(16), dp(8))
        c.addView(hdr)
        c.addView(permTv, pl)
        c.addView(spec, lp(-1, dp(150)))
        c.addView(st)
        c.addView(r1)
        c.addView(r2)
        val sv = ScrollView(this)
        sv.addView(c)
        val page = LinearLayout(this)
        page.orientation = LinearLayout.VERTICAL
        page.addView(sv, lp(-1, 0, 1f))
        val ml = lp(-1, -2)
        ml.setMargins(dp(16), dp(8), dp(16), dp(12))
        page.addView(mediaCard(), ml)
        return page
    }

    private fun mediaCard(): View {
        val card = HudLinear(this)
        card.orientation = LinearLayout.VERTICAL
        card.background = bg(0x40080A18, 20)
        card.setPadding(dp(10), dp(10), dp(10), dp(10))
        allowTv = tv("Payagan ang song info (Notification access)", 13f, DARK)
        allowTv.gravity = Gravity.CENTER
        allowTv.setPadding(dp(10), dp(10), dp(10), dp(10))
        allowTv.background = bg(GOLD, 12)
        allowTv.visibility = View.GONE
        allowTv.setOnClickListener { startActivity(Intent(Settings.ACTION_NOTIFICATION_LISTENER_SETTINGS)) }
        val al = lp(-1, -2)
        al.bottomMargin = dp(10)
        card.addView(allowTv, al)
        liveTv = tv("", 12f, 0xFFFF5C5C.toInt())
        liveTv.visibility = View.GONE
        liveTv.setPadding(0, 0, 0, dp(6))
        card.addView(liveTv)
        val top = LinearLayout(this)
        top.gravity = Gravity.CENTER_VERTICAL
        artIv = ImageView(this)
        artIv.scaleType = ImageView.ScaleType.CENTER_CROP
        artIv.background = bg(0x22FFFFFF, 14)
        artIv.clipToOutline = true
        top.addView(artIv, lp(dp(88), dp(88)))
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
        timeTv.typeface = Typeface.MONOSPACE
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
        ctrRow = ctr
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

    private fun setBg(b: Bitmap?) {
        try {
            if (b == null) { hasArt = false; bgIv.setImageDrawable(null); Engine.accent = CYAN; return }
            bgIv.setImageBitmap(Bitmap.createScaledBitmap(b, 48, 48, true))
            hasArt = true
            val hv = FloatArray(3)
            Color.colorToHSV(Bitmap.createScaledBitmap(b, 1, 1, true).getPixel(0, 0), hv)
            hv[1] = max(hv[1], 0.55f)
            hv[2] = 1f
            Engine.accent = Color.HSVToColor(hv)
            if (Build.VERSION.SDK_INT >= 31) bgIv.setRenderEffect(RenderEffect.createBlurEffect(40f, 40f, Shader.TileMode.CLAMP))
        } catch (e: Throwable) {}
    }

    private fun setStandby(b: Boolean) {
        if (b == standby) return
        standby = b
        aurora.visibility = View.VISIBLE
        aurora.animate().alpha(if (b) 1f else 0f).setDuration(1000).withEndAction { if (!standby) aurora.visibility = View.INVISIBLE }.start()
        bgIv.animate().alpha(if (b) 0f else 0.9f).setDuration(1000).start()
        dimV.animate().alpha(if (b) 0f else 1f).setDuration(1000).start()
    }

    private fun fmtT(ms: Long): String {
        val s = ms / 1000
        return "" + (s / 60) + ":" + (s % 60).toString().padStart(2, '0')
    }

    private fun updateMedia() {
        val now = SystemClock.uptimeMillis()
        val liveIn = PairLink.liveIn
        val liveOut = Broadcaster.running
        liveTv.visibility = if (liveIn || liveOut) View.VISIBLE else View.GONE
        if (liveIn) setT(liveTv, "● LIVE  •  broadcast mula sa Host: " + PairLink.hostName)
        else if (liveOut) setT(liveTv, "● LIVE  •  nag-bo-broadcast sa " + PairLink.members.size + " device")
        ctrRow.visibility = if (liveIn) View.GONE else View.VISIBLE
        seekBar.visibility = if (liveIn) View.GONE else View.VISIBLE
        if (liveIn) {
            setT(songTv, if (PairLink.hostTitle.isEmpty()) "Naghihintay ng tunog…" else PairLink.hostTitle)
            setT(artistTv, PairLink.hostArtist)
            setT(timeTv, "LIVE")
            val hb = PairLink.hostArtBmp
            if (PairLink.hostArtVer != lastArtVer) {
                lastArtVer = PairLink.hostArtVer
                if (hb != null) { artIv.setImageBitmap(hb); setBg(hb); artKey = "live" } else { artIv.setImageDrawable(null); setBg(null); artKey = "" }
            }
            setStandby(!(PairLink.hostPlaying && hasArt))
            return
        }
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
            Engine.videoMode = false
            if (colL.visibility != View.VISIBLE) { colL.visibility = View.VISIBLE; colR.visibility = View.VISIBLE }
            setT(songTv, "Walang tumutugtog")
            setT(artistTv, "")
            setT(timeTv, "0:00 / 0:00")
            setT(playTv, "▶")
            if (artKey != "") { artIv.setImageDrawable(null); setBg(null); artKey = "" }
            setStandby(true)
            return
        }
        Engine.videoMode = isVideoPkg(c.packageName ?: "")
        val vv = if (Engine.videoMode) View.GONE else View.VISIBLE
        if (colL.visibility != vv) { colL.visibility = vv; colR.visibility = vv }
        val md = c.metadata
        setT(songTv, md?.getString(MediaMetadata.METADATA_KEY_TITLE) ?: "—")
        setT(artistTv, md?.getString(MediaMetadata.METADATA_KEY_ARTIST) ?: md?.getString(MediaMetadata.METADATA_KEY_ALBUM) ?: "")
        loadArt(md)
        val ps = c.playbackState
        val dur = md?.getLong(MediaMetadata.METADATA_KEY_DURATION) ?: 0L
        var pos = ps?.position ?: 0L
        val playing = ps != null && ps.state == PlaybackState.STATE_PLAYING
        setStandby(!(playing && hasArt))
        if (ps != null && playing) pos += ((SystemClock.elapsedRealtime() - ps.lastPositionUpdateTime) * ps.playbackSpeed).toLong()
        pos = pos.coerceIn(0L, if (dur > 0) dur else Long.MAX_VALUE)
        setT(playTv, if (playing) "❚❚" else "▶")
        setT(timeTv, fmtT(pos) + " / " + fmtT(dur))
        if (!seeking) {
            val mx = max(1, dur.toInt())
            if (seekBar.max != mx) seekBar.max = mx
            if (seekBar.progress != pos.toInt()) seekBar.progress = pos.toInt()
        }
    }

    private fun loadArt(md: MediaMetadata?) {
        if (md == null) { artIv.setImageDrawable(null); artKey = ""; return }
        val bmp = md.getBitmap(MediaMetadata.METADATA_KEY_ALBUM_ART) ?: md.getBitmap(MediaMetadata.METADATA_KEY_ART) ?: md.getBitmap(MediaMetadata.METADATA_KEY_DISPLAY_ICON)
        val uri = md.getString(MediaMetadata.METADATA_KEY_ALBUM_ART_URI) ?: md.getString(MediaMetadata.METADATA_KEY_ART_URI) ?: md.getString(MediaMetadata.METADATA_KEY_DISPLAY_ICON_URI)
        val key = (md.getString(MediaMetadata.METADATA_KEY_TITLE) ?: "") + "|" + (uri ?: "") + "|" + (bmp != null)
        if (key == artKey) return
        artKey = key
        if (bmp != null) { artIv.setImageBitmap(bmp); setBg(bmp); PairLink.setHostArt(bmp); return }
        artIv.setImageDrawable(null)
        setBg(null)
        PairLink.setHostArt(null)
        if (uri == null) return
        Thread {
            try {
                val b = if (uri.startsWith("http")) BitmapFactory.decodeStream(URL(uri).openStream())
                else contentResolver.openInputStream(Uri.parse(uri))?.use { BitmapFactory.decodeStream(it) }
                if (b != null) runOnUiThread { if (key == artKey) { artIv.setImageBitmap(b); setBg(b); PairLink.setHostArt(b) } }
            } catch (e: Throwable) {}
        }.start()
    }

    private fun gb(f: Double, c: Double, w: Double, g: Double): Float = (g * exp(-(ln(f / c) * ln(f / c)) / (2 * w * w))).toFloat()

    private fun applyPreset(n: String) {
        setAuto(false)
        snapshot()
        for (i in 0 until 32) {
            val f = Engine.freqs[i]
            val g = when (n) {
                "BASS" -> gb(f, 60.0, 0.6, 8.0) + gb(f, 150.0, 0.5, 3.0)
                "VOCAL" -> gb(f, 2000.0, 0.6, 5.0) + gb(f, 250.0, 0.5, -2.0)
                "TREBLE" -> gb(f, 10000.0, 0.7, 7.0) + gb(f, 4000.0, 0.5, 2.0)
                "ROCK" -> gb(f, 80.0, 0.6, 5.0) + gb(f, 3000.0, 0.6, 4.0) + gb(f, 500.0, 0.5, -3.0)
                "CHILL" -> gb(f, 100.0, 0.6, 3.0) + gb(f, 6000.0, 0.8, -4.0)
                else -> 0f
            }
            Engine.bands[i] = g.coerceIn(-12f, 12f)
        }
        Engine.requestApply()
        eqv.invalidate()
    }

    private fun presetBar(): View {
        val hs = HorizontalScrollView(this)
        hs.isHorizontalScrollBarEnabled = false
        val row = LinearLayout(this)
        fun chip(t: String, act: () -> Unit): TextView {
            val ch = tv(t, 11f, TX)
            ch.typeface = Typeface.MONOSPACE
            ch.letterSpacing = 0.08f
            ch.setPadding(dp(12), dp(8), dp(12), dp(8))
            ch.background = bg(0x1AFFFFFF, 14)
            ch.setOnClickListener { act() }
            val l = lp(-2, -2)
            l.rightMargin = dp(6)
            row.addView(ch, l)
            return ch
        }
        for (n in arrayOf("FLAT", "BASS", "VOCAL", "TREBLE", "ROCK", "CHILL")) chip(n) { applyPreset(n) }
        sleepChip = chip("SLEEP OFF") {
            sleepStep = (sleepStep + 1) % 4
            val mins = intArrayOf(0, 15, 30, 60)[sleepStep]
            sleepEnd = if (mins == 0) 0L else SystemClock.uptimeMillis() + mins * 60000L
            if (mins == 0 && preSleepVol >= 0) {
                try { am.setStreamVolume(AudioManager.STREAM_MUSIC, preSleepVol, 0) } catch (e: Throwable) {}
                preSleepVol = -1
            }
        }
        shakeChip = chip("SHAKE OFF") {
            shakeOn = !shakeOn
            shakeChip.text = if (shakeOn) "SHAKE ON" else "SHAKE OFF"
        }
        capChip = chip("CAP OFF") {
            capPct = if (capPct == 0) 70 else if (capPct == 70) 85 else 0
            capChip.text = if (capPct == 0) "CAP OFF" else "CAP " + capPct + "%"
        }
        hs.addView(row)
        return hs
    }

    private fun eqPage(): View {
        val c = LinearLayout(this)
        c.orientation = LinearLayout.VERTICAL
        if (land) c.setPadding(dp(12), dp(8), dp(12), dp(8)) else c.setPadding(dp(12), dp(16), dp(12), dp(8))
        val seg = LinearLayout(this)
        seg.background = bg(0x4D000000, 16)
        seg.setPadding(dp(4), dp(4), dp(4), dp(4))
        mM = tv("Manual", 15f, TX)
        mA = tv("Auto", 15f, TX)
        for (t in arrayOf(mM, mA)) { t.gravity = Gravity.CENTER; t.setPadding(0, dp(if (land) 6 else 10), 0, dp(if (land) 6 else 10)); seg.addView(t, lp(0, -2, 1f)) }
        mM.setOnClickListener { setAuto(false) }
        mA.setOnClickListener { setAuto(true) }
        eqSt = tv("", 13f, MUTED)
        eqSt.typeface = Typeface.MONOSPACE
        eqv = EqView(this, if (land) 1 else 2) { if (Engine.auto) setAuto(false) }
        eqv.background = bg(0x40080A18, 20)
        val rs = tv("Reset mixer", 15f, TX)
        rs.gravity = Gravity.CENTER
        rs.background = bg(0x1AFFFFFF, 14)
        rs.setOnClickListener { setAuto(false); Engine.reset(); kB.set(0f); kV.set(0.5f); kSur.set(0f); kL.set(1f); kR.set(1f); eqv.invalidate() }
        val chipBar = presetBar()
        val cbl = lp(-1, -2)
        cbl.topMargin = dp(6)
        cbl.bottomMargin = dp(2)
        if (land) {
            val top = LinearLayout(this)
            top.gravity = Gravity.CENTER_VERTICAL
            top.addView(seg, lp(dp(210), -2))
            eqSt.setPadding(dp(12), 0, dp(12), 0)
            top.addView(eqSt, lp(0, -2, 1f))
            rs.setPadding(dp(16), dp(10), dp(16), dp(10))
            top.addView(rs, lp(-2, -2))
            c.addView(top)
            c.addView(chipBar, cbl)
            val el = lp(-1, 0, 1f)
            el.topMargin = dp(8)
            c.addView(eqv, el)
        } else {
            c.addView(seg)
            eqSt.setPadding(dp(4), dp(8), 0, dp(8))
            c.addView(eqSt)
            c.addView(chipBar, cbl)
            c.addView(eqv, lp(-1, 0, 1f))
            rs.setPadding(0, dp(12), 0, dp(12))
            val rl = lp(-1, -2)
            rl.topMargin = dp(10)
            c.addView(rs, rl)
        }
        return c
    }

    private fun peerRow(label: String, btn: String, enabled: Boolean, act: () -> Unit): View {
        val r = LinearLayout(this)
        r.gravity = Gravity.CENTER_VERTICAL
        r.setPadding(0, dp(6), 0, dp(6))
        r.addView(tv(label, 14f, TX), lp(0, -2, 1f))
        val b = tv(btn, 13f, if (enabled) DARK else MUTED)
        b.gravity = Gravity.CENTER
        b.setPadding(dp(14), dp(8), dp(14), dp(8))
        b.background = bg(if (enabled) GOLD else 0x22FFFFFF, 14)
        if (enabled) b.setOnClickListener { act() }
        r.addView(b, lp(-2, -2))
        return r
    }

    private fun pairRole(r: Char) {
        if (PairLink.on) PairLink.start(applicationContext, r) else PairLink.role = r
        pairSig = ""
    }

    private fun showPairDialog() {
        if (pairDlg != null) return
        val sv = ScrollView(this)
        pairBody = LinearLayout(this)
        pairBody.orientation = LinearLayout.VERTICAL
        pairBody.setPadding(dp(18), dp(16), dp(18), dp(8))
        sv.addView(pairBody)
        val dlg = AlertDialog.Builder(this).setView(sv).setNegativeButton("Isara", null).create()
        dlg.setOnDismissListener { pairDlg = null }
        pairDlg = dlg
        pairSig = ""
        dlg.show()
        dlg.window?.setBackgroundDrawable(bg(0xFF16172B.toInt(), 22))
        refreshPair()
    }

    private fun refreshPair() {
        pairStTv?.text = PairLink.statusText()
        val sb = StringBuilder()
        sb.append(PairLink.on).append(PairLink.role)
        val near = PairLink.nearby.values.sortedBy { it.name }
        val mem = PairLink.members.values.sortedBy { it.name }
        for (e in near) sb.append("|n").append(e.id).append(e.role).append(e.name)
        for (m in mem) sb.append("|m").append(m.id)
        val sig = sb.toString()
        if (sig == pairSig) return
        pairSig = sig
        pairBody.removeAllViews()
        pairBody.addView(tv("Pair mode", 20f, TX))
        val sub = tv("Host: susundan ng ibang device ang tugtog mo. Connector: susunod ka sa tugtog ng Host.", 12f, MUTED)
        sub.setPadding(0, dp(4), 0, dp(10))
        pairBody.addView(sub)
        val seg = LinearLayout(this)
        seg.background = bg(0x4D000000, 16)
        seg.setPadding(dp(4), dp(4), dp(4), dp(4))
        for ((lbl, r) in listOf("Host" to 'H', "Connector" to 'C')) {
            val b = tv(lbl, 15f, if (PairLink.role == r) DARK else TX)
            b.gravity = Gravity.CENTER
            b.setPadding(0, dp(10), 0, dp(10))
            if (PairLink.role == r) b.background = bg(GOLD, 12)
            b.setOnClickListener { pairRole(r) }
            seg.addView(b, lp(0, -2, 1f))
        }
        pairBody.addView(seg)
        val pw = tv(if (PairLink.on) "I-off ang Pair" else "I-on ang Pair", 15f, DARK)
        pw.gravity = Gravity.CENTER
        pw.setPadding(0, dp(12), 0, dp(12))
        pw.background = bg(if (PairLink.on) 0xFFFF8A8A.toInt() else CYAN, 14)
        pw.setOnClickListener {
            if (PairLink.on) PairLink.stop() else PairLink.start(applicationContext, PairLink.role)
            pairSig = ""
        }
        val pwl = lp(-1, -2)
        pwl.topMargin = dp(10)
        pairBody.addView(pw, pwl)
        val stv = tv(PairLink.statusText(), 13f, GOLD)
        stv.setPadding(0, dp(10), 0, dp(6))
        pairStTv = stv
        pairBody.addView(stv)
        if (!PairLink.on) return
        val h1 = tv("Mga device sa malapit", 14f, TX)
        h1.setPadding(0, dp(6), 0, dp(2))
        pairBody.addView(h1)
        if (near.isEmpty()) pairBody.addView(tv("Wala pang nakikita. Buksan din ang Pair sa kabilang phone na nasa parehong WiFi.", 12f, MUTED))
        for (e in near) {
            val rt = if (e.role == 'H') "Host" else "Connector"
            if (PairLink.members.containsKey(e.id)) pairBody.addView(peerRow(e.name + " • " + rt, "Nakakonekta", false) {})
            else if (e.role != PairLink.role) pairBody.addView(peerRow(e.name + " • " + rt, "Pair", true) {
                PairLink.request(e)
                Toast.makeText(this, "Humingi na ng pair kay " + e.name, Toast.LENGTH_SHORT).show()
            })
            else pairBody.addView(peerRow(e.name + " • " + rt, "Parehong role", false) {})
        }
        if (mem.isNotEmpty()) {
            val h2 = tv("Nakakonekta", 14f, TX)
            h2.setPadding(0, dp(12), 0, dp(2))
            pairBody.addView(h2)
            for (m in mem) pairBody.addView(peerRow(m.name, "Alis", true) { PairLink.disconnect(m.id); pairSig = "" })
        }
    }

    private fun pairPage(): View {
        val sv = ScrollView(this)
        pairPageBody = LinearLayout(this)
        pairPageBody.orientation = LinearLayout.VERTICAL
        pairPageBody.setPadding(dp(14), dp(12), dp(14), dp(12))
        sv.addView(pairPageBody)
        return sv
    }

    private fun localVolPct(): Int = am.getStreamVolume(AudioManager.STREAM_MUSIC) * 100 / max(1, am.getStreamMaxVolume(AudioManager.STREAM_MUSIC))

    private fun refreshPairPage() {
        val mem = PairLink.members.values.sortedBy { it.name }
        val sig = mem.joinToString(",") { it.id }
        if (sig != pairPgSig) {
            pairPgSig = sig
            pairRefs.clear()
            pairPageBody.removeAllViews()
            val hd = RainbowTextView(this)
            hd.text = "PAIR"
            hd.textSize = 26f
            hd.typeface = Typeface.DEFAULT_BOLD
            pairPageBody.addView(hd)
            val sub = tv("Volume at 5-band mixer ng bawat nakakonektang device.", 12f, MUTED)
            sub.setPadding(0, dp(2), 0, dp(10))
            pairPageBody.addView(sub)
            if (PairLink.role == 'H') {
                val lb = tv("", 14f, DARK)
                lb.gravity = Gravity.CENTER
                lb.setPadding(0, dp(12), 0, dp(12))
                lb.setOnClickListener { if (Broadcaster.running) Broadcaster.stop() else startLive() }
                val ll = lp(-1, -2)
                ll.bottomMargin = dp(12)
                pairPageBody.addView(lb, ll)
                pairRefs.add {
                    val on = Broadcaster.running
                    val t = if (on) "● LIVE ON — i-tap para i-stop" else "I-start ang Live broadcast"
                    if (lb.text.toString() != t) { lb.text = t; lb.background = bg(if (on) 0xFFFF5C5C.toInt() else GOLD, 14) }
                }
            }
            pairPageBody.addView(deviceCard("Ikaw • " + Build.MODEL, null))
            for (m in mem) pairPageBody.addView(deviceCard(m.name, m))
        }
        for (r in pairRefs) r()
    }

    private fun deviceCard(title: String, m: PeerInfo?): View {
        val card = HudLinear(this)
        card.orientation = LinearLayout.VERTICAL
        card.background = bg(0x40080A18, 20)
        card.setPadding(dp(12), 0, dp(12), dp(10))
        val strip = View(this)
        val gd = GradientDrawable(GradientDrawable.Orientation.LEFT_RIGHT, RAINBOW)
        gd.cornerRadius = dp(2).toFloat()
        strip.background = gd
        card.addView(strip, lp(-1, dp(4)))
        val nm = tv(title, 16f, TX)
        nm.setPadding(0, dp(10), 0, dp(4))
        card.addView(nm)
        val vr = LinearLayout(this)
        vr.gravity = Gravity.CENTER_VERTICAL
        vr.addView(tv("Volume", 13f, MUTED), lp(dp(64), -2))
        val sb = SeekBar(this)
        sb.max = 100
        sb.progressTintList = ColorStateList.valueOf(CYAN)
        sb.thumbTintList = ColorStateList.valueOf(CYAN)
        var dragging = false
        sb.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(s: SeekBar?, pr: Int, user: Boolean) {
                if (!user) return
                if (m == null) {
                    try {
                        val mx = am.getStreamMaxVolume(AudioManager.STREAM_MUSIC)
                        am.setStreamVolume(AudioManager.STREAM_MUSIC, (pr / 100f * mx).roundToInt(), 0)
                    } catch (e: Throwable) {}
                } else PairLink.control(m.id, "V", 0, pr.toFloat())
            }
            override fun onStartTrackingTouch(s: SeekBar?) { dragging = true }
            override fun onStopTrackingTouch(s: SeekBar?) { dragging = false }
        })
        vr.addView(sb, lp(0, -2, 1f))
        card.addView(vr)
        val showSync = if (m == null) PairLink.role == 'C' else m.role == 'C'
        if (showSync) {
            val sr = LinearLayout(this)
            sr.gravity = Gravity.CENTER_VERTICAL
            sr.addView(tv("Sync", 13f, MUTED), lp(dp(64), -2))
            val ssb = SeekBar(this)
            ssb.max = 1000
            ssb.progressTintList = ColorStateList.valueOf(GOLD)
            ssb.thumbTintList = ColorStateList.valueOf(GOLD)
            val vt = tv("0 ms", 12f, GOLD)
            vt.gravity = Gravity.END
            var dragS = false
            ssb.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
                override fun onProgressChanged(s: SeekBar?, pr: Int, user: Boolean) {
                    if (!user) return
                    val o = pr - 500
                    vt.text = (if (o > 0) "+" else "") + o + " ms"
                    if (m == null) PairLink.setOffset(o) else PairLink.control(m.id, "O", 0, o.toFloat())
                }
                override fun onStartTrackingTouch(s: SeekBar?) { dragS = true }
                override fun onStopTrackingTouch(s: SeekBar?) { dragS = false }
            })
            vt.setOnClickListener { if (m == null) PairLink.setOffset(0) else PairLink.control(m.id, "O", 0, 0f) }
            sr.addView(ssb, lp(0, -2, 1f))
            sr.addView(vt, lp(dp(70), -2))
            card.addView(sr)
            val info = tv("", 11f, MUTED)
            card.addView(info)
            pairRefs.add {
                val o = if (m == null) PairLink.offsetMs else m.off
                val lat = if (m == null) PairLink.latMs else m.lat
                if (!dragS) {
                    if (ssb.progress != o + 500) ssb.progress = o + 500
                    vt.text = (if (o > 0) "+" else "") + o + " ms"
                }
                val txt = "Auto latency ~" + lat + " ms. Itaas ang Sync kung huli ang tunog ng device na ito."
                if (info.text.toString() != txt) info.text = txt
            }
        }
        val vals = if (m == null) Engine.pairBands else m.eq
        val bv = Band5View(this, vals) { i, v -> if (m == null) Engine.setPair(i, v) else PairLink.control(m.id, "E", i, v) }
        card.addView(bv, lp(-1, -2))
        pairRefs.add {
            if (!dragging) {
                val cur = if (m == null) localVolPct() else m.vol
                if (sb.progress != cur) sb.progress = cur
            }
            bv.invalidate()
        }
        val cl = lp(-1, -2)
        cl.bottomMargin = dp(12)
        card.layoutParams = cl
        return card
    }

    private fun startLive() {
        if (Build.VERSION.SDK_INT < 29) {
            Toast.makeText(this, "Kailangan ng Android 10 pataas para sa Live.", Toast.LENGTH_LONG).show()
            return
        }
        val mpm = getSystemService(MediaProjectionManager::class.java)
        startActivityForResult(mpm.createScreenCaptureIntent(), 77)
    }

    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (requestCode == 77) {
            if (resultCode == RESULT_OK && data != null) {
                val i = Intent(this, CaptureService::class.java)
                i.putExtra("code", resultCode)
                i.putExtra("data", data)
                startForegroundService(i)
            } else Toast.makeText(this, "Hindi pinayagan ang audio capture.", Toast.LENGTH_SHORT).show()
        }
    }

    private fun checkIncoming() {
        if (popup != null || isFinishing) return
        val pi = PairLink.pending.peek() ?: return
        val rt = if (pi.role == 'H') "Host" else "Connector"
        val msg = pi.name + " (" + rt + ") ay gustong makipag-pair sa iyo. " +
            (if (pi.role == 'H') "Susundan mo ang tugtog niya." else "Susundan niya ang tugtog mo.")
        val d = AlertDialog.Builder(this).setTitle("Pair request").setMessage(msg).setCancelable(false)
            .setPositiveButton("Accept") { _, _ -> PairLink.accept(pi); popup = null; pairSig = "" }
            .setNegativeButton("Decline") { _, _ -> PairLink.decline(pi); popup = null }
            .create()
        popup = d
        d.show()
    }

    private fun updateLight() {
        lightTv.setTextColor(if (Torch.enabled) DARK else TX)
        lightTv.background = if (Torch.enabled) bg(GOLD, 16) else bg(0x40FFFFFF, 16)
    }

    private fun updatePair() {
        pairTv.setTextColor(if (PairLink.on) DARK else TX)
        pairTv.background = if (PairLink.on) bg(CYAN, 16) else bg(0x40FFFFFF, 16)
    }

    private fun setPower(on: Boolean) {
        Engine.enabled = on
        Engine.requestApply()
        getSharedPreferences("mix", MODE_PRIVATE).edit().putBoolean("on", on).apply()
        powerTv.text = if (on) "ON" else "OFF"
        powerTv.setTextColor(if (on) DARK else TX)
        powerTv.background = if (on) bg(GOLD, 16) else bg(0x40FFFFFF, 16)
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
        if (land) c.setPadding(dp(14), dp(6), dp(14), dp(6)) else c.setPadding(dp(16), dp(16), dp(16), dp(8))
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
        et.imeOptions = EditorInfo.IME_ACTION_SEND or EditorInfo.IME_FLAG_NO_EXTRACT_UI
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
        if (Chat.msgs.isNotEmpty()) { for (m in Chat.msgs) addBubble(m.first, m.second) } else say("Uy, kumusta! Ako ang mix assistant mo. Pwede mo akong kausapin nang casual, halimbawa “ang sakit sa tenga” o “gawin mong chill”, at ako na ang gagalaw ng mixer.", false)
        return c
    }

    private fun say(t: String, me: Boolean) {
        Chat.msgs.add(Pair(t, me))
        addBubble(t, me)
    }

    private fun addBubble(t: String, me: Boolean) {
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
        Engine.requestApply()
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

    private var lastDo: (() -> String)? = null
    private var hasSnap = false
    private var snapBass = 0f
    private var snapGain = 0.5f
    private val snapB = FloatArray(32)
    private val rnd = java.util.Random()
    private fun pick(vararg o: String): String = o[rnd.nextInt(o.size)]

    private fun snapshot() {
        for (i in 0 until 32) snapB[i] = Engine.bands[i]
        snapBass = kB.v; snapGain = kV.v; hasSnap = true
    }

    private fun restore() {
        for (i in 0 until 32) Engine.bands[i] = snapB[i]
        kB.set(snapBass); kV.set(snapGain)
        Engine.requestApply(); eqv.invalidate()
    }

    private fun toggleOnline() {
        val sp = getSharedPreferences("mix", MODE_PRIVATE)
        if (onlineOn) { onlineOn = false; onlineChip.text = "ONLINE AI: OFF"; return }
        val key = sp.getString("apikey", "") ?: ""
        if (key.isNotEmpty()) { onlineOn = true; onlineChip.text = "ONLINE AI: ON"; return }
        val et = EditText(this)
        et.hint = "Anthropic API key (sk-ant-...)"
        et.setSingleLine(true)
        AlertDialog.Builder(this).setTitle("Online AI").setMessage("Ilagay ang API key mo. Naka-save lang ito sa phone na ito.").setView(et)
            .setPositiveButton("Save") { _, _ ->
                val k = et.text.toString().trim()
                if (k.isNotEmpty()) { sp.edit().putString("apikey", k).apply(); onlineOn = true; onlineChip.text = "ONLINE AI: ON" }
            }.setNegativeButton("Cancel", null).show()
    }

    private fun execAction(a: JSONObject) {
        val v = a.optDouble("v", 0.0).toFloat()
        when (a.optString("do")) {
            "bass" -> kB.set(v)
            "gain" -> kV.set(v / 24f + 0.5f)
            "volume" -> kVol.set(v)
            "surround" -> kSur.set(v)
            "left" -> kL.set(v)
            "right" -> kR.set(v)
            "eq" -> { setAuto(false); bump(a.optDouble("lo", 20.0), a.optDouble("hi", 20000.0), a.optDouble("db", 0.0).toFloat()) }
            "preset" -> applyPreset(a.optString("v").uppercase())
            "mixer" -> setPower(a.optString("v") != "off")
            "auto" -> setAuto(a.optString("v") == "on")
            "media" -> {
                val tc = ctl?.transportControls
                val m = a.optString("v")
                if (m == "play") tc?.play() else if (m == "pause") tc?.pause() else if (m == "next") tc?.skipToNext() else if (m == "prev") tc?.skipToPrevious()
            }
            "pair" -> PairLink.stop()
        }
    }

    private fun askOnline(q: String) {
        val key = getSharedPreferences("mix", MODE_PRIVATE).getString("apikey", "") ?: ""
        val state = "bass=" + (Engine.bass * 100).toInt() + "%, gainDb=" + Engine.gainDb + ", surround=" + (Engine.surround * 100).toInt() + "%, mixerOn=" + Engine.enabled + ", auto=" + Engine.auto
        OnlineAI.call(key, q, state) { out ->
            runOnUiThread {
                if (out == null || out.startsWith("ERR")) say("Hindi maabot ang online AI (" + (out ?: "walang internet") + "). I-check ang internet o ang API key.", false)
                else {
                    try {
                        val j = JSONObject(out.substring(out.indexOf('{'), out.lastIndexOf('}') + 1))
                        val acts = j.optJSONArray("actions")
                        if (acts != null) for (i in 0 until acts.length()) execAction(acts.getJSONObject(i))
                        say(j.optString("reply", "Sige!"), false)
                    } catch (e: Throwable) { say(out, false) }
                }
            }
        }
    }

    private fun ask(q: String) {
        askLocal(q)
    }

    private fun askLocal(q: String) {
        say(q, true)
        val s = q.lowercase().trim()
        fun has(r: String) = Regex(r).containsMatchIn(s)
        val dn = has("baba|bawas|less|reduce|tone down|hina|lower|ibaba|konti na|onti na")
        fun act(change: () -> String): String {
            setAuto(false); snapshot(); lastDo = change
            return change()
        }
        val tc = ctl?.transportControls
        val noCtl = "Hindi ko makontrol ang player ngayon. I-on muna ang song info sa Mixer tab."
        val r: String = when {
            Regex("(bass|surround|volume|gain|kaliwa|left|kanan|right)\\D{0,14}(\\d{1,3})").containsMatchIn(s) -> {
                val m = Regex("(bass|surround|volume|gain|kaliwa|left|kanan|right)\\D{0,14}(\\d{1,3})").find(s)!!
                val n = (m.groupValues[2].toFloatOrNull() ?: 0f).coerceIn(0f, 100f) / 100f
                when (m.groupValues[1]) {
                    "bass" -> kB.set(n)
                    "surround" -> kSur.set(n)
                    "volume" -> kVol.set(n)
                    "gain" -> kV.set(n)
                    "kaliwa", "left" -> kL.set(n)
                    else -> kR.set(n)
                }
                "Ginawa kong " + (n * 100).toInt() + "% ang " + m.groupValues[1] + "."
            }
            has("^(hi|hello|hey|uy|hoy|kumusta|kamusta|musta|good (morning|evening|afternoon)|magandang)") ->
                pick("Uy! Ano ang pakikinggan natin ngayon?", "Hello! Handa na ang mixer. Ano ang tugtog mo?", "Hey, kumusta! Sabihin mo lang kung may gusto kang baguhin sa tunog.")
            has("salamat|thanks|thank you|tenkyu|\\bty\\b") ->
                pick("Walang anuman! Sabihin mo lang kung may gusto ka pang baguhin.", "Sige lang, enjoy ang tugtog!", "Anytime! Nandito lang ako.")
            has("sino ka|ano ka|who are you|pangalan mo") ->
                "Ako ang mix assistant ng Sound Mixer. Ako ang gumagalaw ng EQ, bass at volume para sa iyo. Hindi ako totoong AI model na nasa internet, pero marunong akong makipag-kwentuhan tungkol sa tunog."
            has("ano.*(kaya|pwede) mo|help|tulong|paano gamitin") ->
                "Kaya kong ayusin ang bass, vocals, init sa tenga, at putik. Kaya ko ring mag-next, pause, at i-analyze ang tunog. Subukan mo: “ang sakit sa tenga”, “linawin ang boses”, “taasan ang bass”, o “gawin mong party”."
            has("joke|biro|patawa") ->
                pick("Bakit hindi nagkita ang bass at treble? Kasi lagi silang nasa magkabilang dulo ng EQ!", "Ano ang paboritong pagkain ng speaker? Bass-ta!", "Bakit kinakabahan ang mic? Kasi lagi siyang pinapa-check, check, one two.")
            has("ano.*(tumutugtog|pinapatugtog|nagpe-play|kanta|tugtog)|what.*playing") -> {
                val md = ctl?.metadata
                val ti = md?.getString(MediaMetadata.METADATA_KEY_TITLE)
                if (ti == null) "Wala akong nakikitang tumutugtog. Baka kailangan pang i-on ang song info sa Mixer tab."
                else "Ngayon: " + ti + (md.getString(MediaMetadata.METADATA_KEY_ARTIST)?.let { " – " + it } ?: "")
            }
            has("undo|ibalik|balik mo|bawiin|bawi ") ->
                if (hasSnap) { restore(); "Ibinalik ko na sa dati." } else "Wala pa akong nababago, kaya wala pang maibabalik."
            has("^(ulit|again|mas pa|pa more|more|konti pa|dagdagan pa)") ->
                lastDo?.let { it() } ?: "Wala pa akong nagagawang pagbabago. Sabihin mo muna kung ano ang gusto mo."
            has("mixer.*(off|patay)|(off|patay).*mixer|bypass|normal na tunog") -> { setPower(false); "Naka-OFF na ang mixer. Normal na ang tunog ngayon." }
            has("mixer.*\\bon\\b|buksan.*mixer|i-on.*mixer") -> { setPower(true); "Naka-ON na ulit ang mixer." }
            has("sleep|tulog|patulog") -> { sleepStep = 2; sleepEnd = SystemClock.uptimeMillis() + 30 * 60000L; "Sleep timer ON: hihina ang volume at magpa-pause pagkalipas ng 30 minuto." }
            has("\\bpair\\b|ipares|kapares|ipareha") -> {
                if (has("off|patay|tigil|stop|alis|disconnect")) { PairLink.stop(); "Pinatay ko na ang pair mode." }
                else { showPairDialog(); "Binuksan ko ang Pair window. Piliin kung Host o Connector, i-on, at pumili ng device." }
            }
            has("\\b(next|skip)\\b|susunod") -> if (tc == null) noCtl else { tc.skipToNext(); "Sige, susunod na kanta." }
            has("\\b(prev|previous)\\b|nakaraan|dating kanta") -> if (tc == null) noCtl else { tc.skipToPrevious(); "Balik sa nakaraang kanta." }
            has("\\bpause\\b|tigil|hinto|\\bstop\\b|patayin") -> if (tc == null) noCtl else { tc.pause(); "Naka-pause na." }
            has("\\bplay\\b|ituloy|simulan|patugtugin") -> if (tc == null) noCtl else { tc.play(); "Tuloy ang tugtog!" }
            has("pagod|stress|lungkot|malungkot|antok|badtrip|bad trip|\\bsad\\b|chill|relax") ->
                act { bump(2500.0, 12000.0, -2f); bump(60.0, 200.0, 1.5f); "Medyo mabigat ang araw, ano? Ginawa kong mas malambot at mainit ang tunog para mas relax." }
            has("masaya|happy|party|gala|sayaw|gym|workout") ->
                act { kB.set(0.5f); bump(6000.0, 20000.0, 2f); "Game! Dinagdagan ko ang bass at liwanag ng tunog para mas masigla." }
            has("ganda|galing|ayos na|ok na|okay na|perfect|sarap|panalo|solid") ->
                pick("Ayos! Masaya ako na swak na sa tenga mo.", "Nice! Sabihin mo lang kung gusto mo pang i-tweak.", "Solid! Enjoy ang tugtog.")
            has("pangit|panget|di maganda|hindi maganda|sira|basag") ->
                "Sorry, ayusin natin. Mas gusto mo ba ng mas malinaw na boses, mas malakas na bass, o i-on ko ang Auto?"
            has("reset|flat|zero") -> { setAuto(false); Engine.reset(); kB.set(0f); kV.set(0.5f); "Na-reset ko na ang lahat: flat ang 32 bands, 0% bass, 0 dB gain." }
            has("\\bauto\\b") -> { setAuto(true); "Auto mode ON. Babantayan ko ang tunog at aayusin kapag may putik, init, o boomy na bass." }
            has("manual") -> { setAuto(false); "Manual mode na. Ikaw na ang hahawak ng bands." }
            has("analy|report|check|kumusta ang tunog|ayos ba|ano.*tunog") -> report()
            has("surround|3d|spacious|malawak|lawak") -> act { kSur.set(kSur.v + if (dn) -0.25f else 0.3f); if (dn) "Binawasan ko ang Surround." else "Dinagdagan ko ang Surround. Mas gumagana ito sa headphones." }
            has("bass") -> act { kB.set(kB.v + if (dn) -0.2f else 0.2f); if (dn) "Binawasan ko ang Bass Booster." else "Dinagdagan ko ang Bass Booster. Kapag umuugong na, sabihin mo lang." }
            has("putik|muddy|mud|malabo|bugbog|ugong") -> act { bump(150.0, 500.0, -4f); "Binawasan ko ang 150–500 Hz para mawala ang putik." }
            has("init|harsh|matalim|sharp|sibilan|masakit|sakit.*tenga") -> act { bump(2500.0, 8000.0, -4f); "Binawasan ko ang 2.5–8 kHz para hindi na masakit sa tenga." }
            has("vocal|boses|vox|malinaw|clear|linaw") -> act { bump(200.0, 500.0, -2f); bump(1500.0, 4500.0, 3f); "Nilinis ko ang low-mids at itinaas ang 1.5–4.5 kHz para lumabas ang boses." }
            has("treble|bright|high|liwanag|crisp") -> act { bump(6000.0, 20000.0, if (dn) -3f else 3f); if (dn) "Binawasan ko ang treble." else "Itinaas ko ang treble para mas maliwanag." }
            has("loud|lakas|volume|louder|hina|quiet") -> act { kV.set(kV.v + if (dn) -0.1f else 0.1f); if (dn) "Binabaan ko ang Volume Gain." else "Itinaas ko ang Volume Gain." }
            else -> pick(
                "Hehe, hindi ko sigurado ang ibig mong sabihin. Sabihin mo kung ano ang naririnig mo: masakit sa tenga, mahina ang boses, o may putik?",
                "Medyo nawala ako doon. Subukan mo: “linawin ang boses”, “taasan ang bass”, o “gawin mong chill”.",
                "Di ko pa gets, pero kaya kong ayusin ang tunog. Ano ang gusto mong marinig?"
            )
        }
        ui.postDelayed({ say(r, false) }, 350)
    }
}
