package com.soundmixer

import android.Manifest
import android.app.*
import android.content.*
import android.content.pm.ServiceInfo
import android.media.audiofx.AudioEffect
import android.media.audiofx.BassBoost
import android.media.audiofx.DynamicsProcessing
import android.os.*
import android.widget.*
import kotlin.math.min
import kotlin.math.pow

object Engine {
    val freqs = DoubleArray(32) { 20.0 * 1000.0.pow(it / 31.0) }
    val bands = FloatArray(32)
    var bass = 0f
    var gainDb = 0f
    var onChange: (() -> Unit)? = null

    private class Fx(val dp: DynamicsProcessing?, val bb: BassBoost?)
    private val sessions = HashMap<Int, Fx>()

    fun count(): Int = synchronized(this) { sessions.size }

    @Synchronized
    fun open(id: Int) {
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
        onChange?.invoke()
    }

    @Synchronized
    fun close(id: Int) {
        val fx = sessions.remove(id)
        if (fx != null) {
            try { fx.dp?.release() } catch (e: Throwable) {}
            try { fx.bb?.release() } catch (e: Throwable) {}
        }
        onChange?.invoke()
    }

    @Synchronized
    fun closeAll() {
        for (id in sessions.keys.toList()) close(id)
    }

    @Synchronized
    fun apply() {
        for (fx in sessions.values) {
            try { fx.bb?.setStrength((bass * 1000).toInt().toShort()) } catch (e: Throwable) {}
            val dp = fx.dp ?: continue
            try {
                for (c in 0 until 2) {
                    for (b in 0 until 32) {
                        val cut = min(20000.0, freqs[b] * 1.1178).toFloat()
                        val boost = if (freqs[b] < 200) bass * 9f * (1f - (freqs[b] / 200).toFloat() * 0.6f) else 0f
                        dp.setPreEqBandByChannelIndex(c, b, DynamicsProcessing.EqBand(true, cut, bands[b] + boost))
                    }
                }
                dp.setInputGainAllChannelsTo(gainDb)
            } catch (e: Throwable) {}
        }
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

class MainActivity : Activity() {
    private lateinit var status: TextView

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        if (Build.VERSION.SDK_INT >= 33) requestPermissions(arrayOf(Manifest.permission.POST_NOTIFICATIONS), 1)
        val d = resources.displayMetrics.density
        val pad = (16 * d).toInt()
        val root = LinearLayout(this)
        root.orientation = LinearLayout.VERTICAL
        root.setPadding(pad, pad * 2, pad, pad * 2)
        root.setBackgroundColor(0xFF07080D.toInt())

        val title = TextView(this)
        title.text = "Sound Mixer"
        title.textSize = 28f
        title.setTextColor(0xFFF0C879.toInt())
        root.addView(title)

        status = TextView(this)
        status.setTextColor(0xFF8E8AA6.toInt())
        status.setPadding(0, pad / 2, 0, pad)
        root.addView(status)
        Engine.onChange = { runOnUiThread { showStatus() } }
        showStatus()

        row(root, "Bass Booster", 100, 0, { "$it%" }) { Engine.bass = it / 100f; Engine.apply() }
        row(root, "Volume Gain", 24, 12, { "${it - 12} dB" }) { Engine.gainDb = (it - 12).toFloat(); Engine.apply() }

        val eqTitle = TextView(this)
        eqTitle.text = "32-band equalizer"
        eqTitle.textSize = 20f
        eqTitle.setTextColor(0xFFECEAF4.toInt())
        eqTitle.setPadding(0, pad, 0, 0)
        root.addView(eqTitle)
        for (i in 0 until 32) {
            val f = Engine.freqs[i]
            val name = if (f < 1000) "${f.toInt()} Hz" else String.format("%.1f kHz", f / 1000)
            row(root, name, 24, 12, { "${it - 12} dB" }) { Engine.bands[i] = (it - 12).toFloat(); Engine.apply() }
        }
        val sv = ScrollView(this)
        sv.addView(root)
        setContentView(sv)
        startForegroundService(Intent(this, MixerService::class.java))
    }

    private fun showStatus() {
        status.text = "Players connected: ${Engine.count()}\nBuksan ang Spotify o YT Music at magpatugtog. Kung 0 pa rin, hindi nagbabahagi ng audio session ang player na iyon."
    }

    private fun row(root: LinearLayout, label: String, mx: Int, start: Int, fmt: (Int) -> String, cb: (Int) -> Unit) {
        val t = TextView(this)
        t.setTextColor(0xFFECEAF4.toInt())
        t.text = label + ": " + fmt(start)
        val s = SeekBar(this)
        s.max = mx
        s.progress = start
        s.setOnSeekBarChangeListener(object : SeekBar.OnSeekBarChangeListener {
            override fun onProgressChanged(sb: SeekBar?, p: Int, u: Boolean) { t.text = label + ": " + fmt(p); cb(p) }
            override fun onStartTrackingTouch(sb: SeekBar?) {}
            override fun onStopTrackingTouch(sb: SeekBar?) {}
        })
        root.addView(t)
        root.addView(s)
    }
}
