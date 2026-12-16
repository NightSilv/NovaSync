/*
 * NovaSync v1.6 - copia archivos entre 2 PS3 por internet (PSL1GHT)
 *
 *   - Conexion directa host <-> cliente por TCP, sin servidor (la red sale de NesNet v2.0:
 *     codigo de sala de 10 digitos = IP publica del host, UPnP para abrir el puerto, ipify para la IP).
 *   - SIEMPRE copia: el archivo original de quien envia solo se lee, nunca se mueve ni se borra.
 *   - Quien recibe elige la carpeta destino ANTES de aceptar.
 *   - Cada archivo se verifica con CRC32 (se calcula mientras viaja); si no coincide, se borra y se avisa.
 *   - El ultimo codigo escrito al UNIRSE se guarda en USRDIR/nova.txt (aunque se apague la PS3).
 *
 * Se compila de 2 formas:
 *   -DNOVA_PS3   -> aplicacion real para PS3
 *   -DNOVA_HOST  -> version de pruebas para PC (sin video; botones por guion; carpetas bajo NOVA_ROOT)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdarg.h>
#include <unistd.h>
#include <errno.h>
#include <dirent.h>
#include <sys/stat.h>
#include <ctype.h>

#ifdef NOVA_PS3
#include <ppu-types.h>
#include <malloc.h>
#include <sys/process.h>
#include <sys/systime.h>
#include <sys/file.h>
#include <io/pad.h>
#include <rsx/rsx.h>
#include <sysutil/sysutil.h>
#include <sysutil/video.h>
#include <sys/socket.h>
#include <arpa/inet.h>
#include <net/net.h>
#include <net/netdb.h>
#include <net/netctl.h>
#include <sysmodule/sysmodule.h>
#include <netinet/in.h>
SYS_PROCESS_PARAM(1001, 0x100000);
int closesocket(int s);      /* definida en libnet, pero sin prototipo en las cabeceras */
#else
#include <time.h>
#include <poll.h>
#include <fcntl.h>
#include <netdb.h>
#include <sys/socket.h>
#include <sys/statvfs.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#define closesocket close
#endif

#ifndef TCP_NODELAY
#define TCP_NODELAY 1
#endif

/* ------------------------------------------------------------------ */
/* Constantes                                                          */
/* ------------------------------------------------------------------ */
#define APP_VER        "v1.7.1"
#define PROTO_MAGIC    0x4E4F5641u          /* "NOVA" */
#define PROTO_VER      1
#define DEFAULT_PORT   7790                 /* distinto de NesNet (7777), Katari (7779) y los otros emuladores */
#define HDR            16                   /* cabecera de cada mensaje */
#define MAXPAY         (80 * 1024)          /* carga maxima de un mensaje */
#define CHUNK          (64 * 1024)          /* trozo de archivo por mensaje DATA */
#define TXCAP          (256 * 1024)
#define RXCAP          (256 * 1024)
#define MARK_MAX       256                  /* archivos marcados por envio */
#define LIST_MAX       2048                 /* entradas por carpeta en el explorador */
#define NAME_MAX_      255
#define PATH_CAP       1024
#define PING_MS        2000
#define LOST_MS        20000

/* mensajes: [0]=tipo [1]=a [2..3]=b [4..7]=v1 [8..11]=v2 [12..15]=bytes de carga */
enum { M_HELLO = 1, M_PING, M_OFFER, M_ANSWER, M_FBEGIN, M_DATA, M_FEND, M_FRESULT, M_CANCEL, M_DONE, M_BYE,
       M_BULK, M_STREAM };   /* v1.1: M_BULK = mensaje numerado por una conexion de datos; M_STREAM = saludo de esa conexion */
enum { ANS_REJECT = 0, ANS_ACCEPT = 1, ANS_BUSY = 2 };
enum { FR_OK = 1, FR_BADCRC = 2, FR_WRITE = 3 };
enum { CX_USER = 1, CX_READ = 2, CX_WRITE = 3, CX_OPEN = 4 };

/* Botones de la interfaz */
#define UI_UP     0x01
#define UI_DOWN   0x02
#define UI_LEFT   0x04
#define UI_RIGHT  0x08
#define UI_OK     0x10
#define UI_CANCEL 0x20
#define UI_START  0x40
#define UI_SQUARE 0x80
#define UI_TRI    0x100

/* ------------------------------------------------------------------ */
/* Estado global                                                       */
/* ------------------------------------------------------------------ */
/* v1.0.2: medidas de velocidad para el log */
static uint32_t g_dg_t, g_dg_send_ms, g_dg_poll0, g_dg_sends, g_dg_write_ms, g_dg_draw_ms, g_dg_draws, g_dg_net_ms;
static uint64_t g_dg_b;
static uint32_t g_dg_again, g_dg_skew;      /* v1.1: sends que no cupieron y desorden maximo (en mensajes) */
static char     g_dir[256] = "/dev_hdd0/game/NOVA00001/USRDIR";   /* carpeta de la app (ruta logica) */
static char     g_root[256] = "";          /* solo pruebas de PC: prefijo real de las rutas logicas */
static FILE    *g_log;
static int      g_running = 1;
static int      g_port = DEFAULT_PORT;
static int      g_upnp_on = 1;
/* v1.1 (se pueden cambiar en config.txt: streams=, netmem=, sockbuf=) */
static int      g_streams_cfg = 0;         /* conexiones de datos extra por TCP: 0 (v1.5: con 2 o mas la PS3 se quedaba sin memoria de red, error 105) */
static int      g_netmem_kb = 8192;        /* memoria de red de la PS3 (la normal es 128 KB: ahi se atoraba) */
static int      g_streams_live;            /* v1.4: ya hay conexiones de datos abiertas en esta sesion */
static int      g_sockbuf_kb = 128;        /* buffer de cada socket (v1.3: 256 KB; con 128 KB el tope era ~670 KB/s por el RTT de ~190 ms) */
static char     g_cfg_public_ip[32];
static char     g_last_code[16];

static uint32_t now_ms(void)
{
#ifdef NOVA_PS3
    u64 s, n;
    sysGetCurrentTime(&s, &n);
    return (uint32_t)(s * 1000ULL + n / 1000000ULL);
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint32_t)(ts.tv_sec * 1000ULL + ts.tv_nsec / 1000000ULL);
#endif
}

static void sleep_ms(int ms) { usleep((useconds_t)ms * 1000); }

static void logf_(const char *fmt, ...)
{
    char buf[600];
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(buf, sizeof buf, fmt, ap);
    va_end(ap);
    if (g_log) { fprintf(g_log, "[%u] %s\n", (unsigned)now_ms(), buf); fflush(g_log); }
#ifdef NOVA_HOST
    fprintf(stderr, "[%s] %s\n", getenv("NOVA_TAG") ? getenv("NOVA_TAG") : "nova", buf);
#endif
}

/* CRC32 con tabla (la version bit a bit de NesNet seria demasiado lenta para archivos grandes) */
static uint32_t g_crctab[256];
static void crc_init(void)
{
    uint32_t i, c;
    int k;
    for (i = 0; i < 256; i++) {
        c = i;
        for (k = 0; k < 8; k++) c = (c >> 1) ^ (0xEDB88320u & (0u - (c & 1u)));
        g_crctab[i] = c;
    }
}
static uint32_t crc_upd(uint32_t c, const uint8_t *d, size_t n)   /* c empieza en 0xFFFFFFFF; el final es ~c */
{
    while (n--) c = g_crctab[(c ^ *d++) & 0xFF] ^ (c >> 8);
    return c;
}

static void put16(uint8_t *p, uint32_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)v; }
static void put32(uint8_t *p, uint32_t v) { p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16); p[2] = (uint8_t)(v >> 8); p[3] = (uint8_t)v; }
static void put64(uint8_t *p, uint64_t v) { put32(p, (uint32_t)(v >> 32)); put32(p + 4, (uint32_t)v); }
static uint32_t get16(const uint8_t *p) { return ((uint32_t)p[0] << 8) | p[1]; }
static uint32_t get32(const uint8_t *p) { return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3]; }
static uint64_t get64(const uint8_t *p) { return ((uint64_t)get32(p) << 32) | get32(p + 4); }

static void pump(void);

/* ------------------------------------------------------------------ */
/* Archivos (rutas logicas estilo PS3: /dev_hdd0/..., /dev_usb000/...) */
/* ------------------------------------------------------------------ */
static void rp(char *out, size_t cap, const char *lp) { snprintf(out, cap, "%s%s", g_root, lp); }

static FILE *lfopen(const char *lp, const char *mode) { char p[PATH_CAP + 256]; rp(p, sizeof p, lp); return fopen(p, mode); }
static int lremove(const char *lp) { char p[PATH_CAP + 256]; rp(p, sizeof p, lp); return remove(p); }
static int lrename(const char *a, const char *b) { char p[PATH_CAP + 256], q[PATH_CAP + 256]; rp(p, sizeof p, a); rp(q, sizeof q, b); return rename(p, q); }
static int lmkdir(const char *lp) { char p[PATH_CAP + 256]; rp(p, sizeof p, lp); return mkdir(p, 0777); }

/* 1 = existe; is_dir y size (64 bits) */
static int fs_stat(const char *lp, int *is_dir, uint64_t *size)
{
    char p[PATH_CAP + 256];
#ifdef NOVA_PS3
    sysFSStat st;
    rp(p, sizeof p, lp);
    if (sysLv2FsStat(p, &st) != 0) return 0;
    if (is_dir) *is_dir = (st.st_mode & S_IFMT) == S_IFDIR;
    if (size) *size = st.st_size;
    return 1;
#else
    struct stat st;
    rp(p, sizeof p, lp);
    if (stat(p, &st) != 0) return 0;
    if (is_dir) *is_dir = S_ISDIR(st.st_mode);
    if (size) *size = (uint64_t)st.st_size;
    return 1;
#endif
}

static int fs_isdir(const char *lp) { int d = 0; return fs_stat(lp, &d, NULL) && d; }
static int fs_exists(const char *lp) { return fs_stat(lp, NULL, NULL); }

/* crea la carpeta y las que falten por encima; 1 = existe al terminar */
static int mkdir_p(const char *lp)
{
    char t[PATH_CAP];
    size_t i, n;
    snprintf(t, sizeof t, "%s", lp);
    n = strlen(t);
    while (n > 1 && t[n - 1] == '/') t[--n] = 0;
    for (i = 1; i < n; i++) {
        if (t[i] != '/') continue;
        t[i] = 0;
        if (strncmp(t, "/dev_", 5) != 0 || strchr(t + 1, '/')) { if (!fs_exists(t)) lmkdir(t); }   /* la raiz del disco no se crea */
        t[i] = '/';
    }
    if (!fs_exists(t)) lmkdir(t);
    return fs_isdir(t);
}

/* raiz del dispositivo de una ruta: "/dev_usb000/a/b" -> "/dev_usb000" */
static void dev_root(const char *lp, char *out, size_t cap)
{
    const char *s = strchr(lp + 1, '/');
    size_t n = s ? (size_t)(s - lp) : strlen(lp);
    if (n >= cap) n = cap - 1;
    memcpy(out, lp, n); out[n] = 0;
}

/* espacio libre en bytes; UINT64_MAX = no se pudo saber */
static uint64_t fs_free(const char *lp)
{
    char dr[64], p[PATH_CAP + 256];
    dev_root(lp, dr, sizeof dr);
    rp(p, sizeof p, dr);
#ifdef NOVA_PS3
    {
        u32 bs = 0;
        u64 fb = 0;
        s32 r = sysFsGetFreeSize(p, &bs, &fb);
        if (r != 0) { logf_("espacio libre de %s: no se pudo leer (r=%08x)", p, (unsigned)r); return UINT64_MAX; }
        return (uint64_t)bs * (uint64_t)fb;
    }
#else
    {
        const char *e = getenv("NOVA_FREE");          /* prueba: forzar el espacio libre en bytes */
        struct statvfs sv;
        if (e) return (uint64_t)strtoull(e, NULL, 10);
        if (statvfs(p, &sv) != 0) return UINT64_MAX;
        return (uint64_t)sv.f_bavail * (uint64_t)sv.f_frsize;
    }
#endif
}

/* "35,2 MB" */
static void fmt_size(uint64_t b, char *out, size_t cap)
{
    if (b < 1024) snprintf(out, cap, "%u B", (unsigned)b);
    else if (b < 1024ULL * 1024) snprintf(out, cap, "%u KB", (unsigned)((b + 512) / 1024));
    else if (b < 1024ULL * 1024 * 1024) {
        unsigned t = (unsigned)((b * 10 + 512 * 1024) / (1024 * 1024));
        snprintf(out, cap, "%u,%u MB", t / 10, t % 10);
    } else {
        unsigned t = (unsigned)((b * 100 + 512ULL * 1024 * 1024) / (1024ULL * 1024 * 1024));
        snprintf(out, cap, "%u,%02u GB", t / 100, t % 100);
    }
}

static const char *base_name(const char *lp) { const char *s = strrchr(lp, '/'); return s ? s + 1 : lp; }

/* nombre recibido por la red -> nombre seguro (sin carpetas, sin caracteres que FAT32 no acepta) */
static void safe_name(const char *in, char *out, size_t cap)
{
    size_t k = 0;
    const unsigned char *p = (const unsigned char *)in;
    for (; *p && k + 1 < cap; p++) {
        unsigned char c = *p;
        if (c < 32 || c == '/' || c == '\\' || c == ':' || c == '*' || c == '?' || c == '"' || c == '<' || c == '>' || c == '|') c = '_';
        out[k++] = (char)c;
    }
    out[k] = 0;
    while (k > 0 && (out[k - 1] == ' ' || out[k - 1] == '.')) out[--k] = 0;   /* FAT32 no acepta punto o espacio al final */
    if (!out[0] || !strcmp(out, ".") || !strcmp(out, "..")) snprintf(out, cap, "archivo");
}

/* "a/juego.zip" -> "a/juego (2).zip" que no exista */
static void unique_path(const char *dir, const char *name, char *out, size_t cap)
{
    char base[NAME_MAX_ + 1], ext[NAME_MAX_ + 1];
    const char *dot = strrchr(name, '.');
    int k;
    if (dot && dot != name) {
        size_t n = (size_t)(dot - name);
        if (n > NAME_MAX_) n = NAME_MAX_;
        memcpy(base, name, n); base[n] = 0;
        snprintf(ext, sizeof ext, "%s", dot);
    } else { snprintf(base, sizeof base, "%s", name); ext[0] = 0; }
    for (k = 2; k < 1000; k++) {
        snprintf(out, cap, "%s/%s (%d)%s", dir, base, k, ext);
        if (!fs_exists(out)) return;
    }
    snprintf(out, cap, "%s/%s (%u)%s", dir, base, (unsigned)now_ms(), ext);
}

/* ------------------------------------------------------------------ */
/* Configuracion opcional (USRDIR/config.txt) y codigo guardado         */
/* ------------------------------------------------------------------ */
static void cfg_load(void)
{
    char path[400], line[200];
    FILE *f;
    snprintf(path, sizeof path, "%s/config.txt", g_dir);
    f = lfopen(path, "r");
    if (!f) return;
    while (fgets(line, sizeof line, f)) {
        char *v = strchr(line, '='), *e;
        if (line[0] == '#' || !v) continue;
        *v++ = 0;
        e = v + strlen(v);
        while (e > v && (e[-1] == '\n' || e[-1] == '\r' || e[-1] == ' ')) *--e = 0;
        if (!strcmp(line, "port")) { int p = atoi(v); if (p > 0 && p < 65536) g_port = p; }
        else if (!strcmp(line, "upnp")) g_upnp_on = strcmp(v, "off") != 0;
        else if (!strcmp(line, "public_ip")) snprintf(g_cfg_public_ip, sizeof g_cfg_public_ip, "%s", v);
        else if (!strcmp(line, "streams")) { /* v1.3: se ignora (el config.txt viejo traia streams=0) */ }
        else if (!strcmp(line, "netmem")) { int n = atoi(v); if (n >= 128 && n <= 16384) g_netmem_kb = n; }
        else if (!strcmp(line, "sockbuf")) { /* v1.3: se ignora (el config.txt viejo traia sockbuf=128) */ }
    }
    fclose(f);
    logf_("config.txt: puerto=%d upnp=%d public_ip=%s streams=%d netmem=%d KB sockbuf=%d KB", g_port, g_upnp_on, g_cfg_public_ip,
          g_streams_cfg, g_netmem_kb, g_sockbuf_kb);
}

static void code_load(void)
{
    char path[400], line[64];
    FILE *f;
    snprintf(path, sizeof path, "%s/nova.txt", g_dir);
    f = lfopen(path, "r");
    if (!f) return;
    while (fgets(line, sizeof line, f)) {
        if (!strncmp(line, "code=", 5)) {
            int k, ok = 1;
            for (k = 0; k < 10; k++) if (line[5 + k] < '0' || line[5 + k] > '9') ok = 0;
            if (ok) { memcpy(g_last_code, line + 5, 10); g_last_code[10] = 0; }
        }
    }
    fclose(f);
    if (g_last_code[0]) logf_("codigo guardado: %s", g_last_code);
}

static void code_save(void)
{
    char path[400], tmp[400];
    FILE *f;
    snprintf(path, sizeof path, "%s/nova.txt", g_dir);
    snprintf(tmp, sizeof tmp, "%s/nova.tmp", g_dir);
    f = lfopen(tmp, "w");
    if (!f) { logf_("AVISO: no pude guardar nova.txt"); return; }
    fprintf(f, "# NovaSync - ultimo codigo usado al UNIRSE\ncode=%s\n", g_last_code);
    fclose(f);
    lremove(path);
    if (lrename(tmp, path) != 0) logf_("AVISO: no pude renombrar nova.tmp");
}

/* ------------------------------------------------------------------ */
/* Dibujo en 1280x720 (fuente DejaVu de NesNet; diseno provisional propio) */
/* ------------------------------------------------------------------ */
#define HR_W 1280
#define HR_H 720
#define HC_WHITE 0xFFF2F4FFu
#define HC_DIM   0xFFA6B0DCu
#define HC_MUTE  0xFF5E6898u
#define HC_ACC   0xFF7B4FE0u            /* morado: fila marcada */
#define HC_CYAN  0xFF52C8F5u
#define HC_GREEN 0xFF62DC8Eu
#define HC_AMBER 0xFFFFC04Eu
#define HC_RED   0xFFF0506Au
#define HC_SHAD  0xFF03040Cu
#define HC_BX    0xFF3460D2u            /* boton X (azul) */
#define HC_BO    0xFFDE263Au            /* boton O (rojo) */
#define HC_BQ    0xFFD25AA8u            /* boton cuadrado (rosa) */
#define HC_BT    0xFF2EA87Eu            /* boton triangulo (verde) */
#define HC_BG    0xFF46466Eu            /* START y otros */

/* Astra Uni - fuente DejaVu Sans Bold (licencia libre Bitstream Vera / DejaVu), 5 tamanos, alfa de 4 bits.
 * Copiada tal cual de NesNet v2.0 (misma tabla y datos). */
/* ---- v1.9.7: fuente DejaVu Sans Bold (licencia libre Bitstream Vera / DejaVu), 5 tamanos, alfa de 4 bits, generada fuera de la PS3 ---- */
typedef struct { uint16_t cp; uint8_t adv; int8_t bx, by; uint8_t w, h; uint32_t off; } FGlyph;
enum { FS_S, FS_M, FS_L, FS_H, FS_X, FS_N };        /* 22, 28, 34, 46 y 88 px (alto) */
static const int fg_asc[FS_N] = { 21, 26, 32, 43, 82 };
static const int fg_start[FS_N + 1] = { 0, 113, 226, 339, 399, 415 };
#define FG_NDATA 127163
static const FGlyph fg_tab[415] = {
 {32,8,0,0,0,0,0u},{33,10,0,-16,10,16,0u},{34,11,0,-16,11,16,80u},{35,18,0,-16,18,16,168u},{36,15,0,-16,15,19,312u},
 {37,22,0,-16,22,16,455u},{38,19,0,-16,19,16,631u},{39,7,0,-16,7,16,783u},{40,10,0,-17,10,20,839u},
 {41,10,0,-17,10,20,939u},{42,12,0,-16,12,16,1039u},{43,18,0,-13,18,13,1135u},{44,8,0,-4,8,7,1252u},
 {45,9,0,-8,9,8,1280u},{46,8,0,-4,8,4,1316u},{47,8,0,-16,9,18,1332u},{48,15,0,-16,15,16,1413u},
 {49,15,0,-16,15,16,1533u},{50,15,0,-16,15,16,1653u},{51,15,0,-16,15,16,1773u},{52,15,0,-16,15,16,1893u},
 {53,15,0,-16,15,16,2013u},{54,15,0,-16,15,16,2133u},{55,15,0,-16,15,16,2253u},{56,15,0,-16,15,16,2373u},
 {57,15,0,-16,15,16,2493u},{58,9,0,-12,9,12,2613u},{59,9,0,-12,9,15,2667u},{60,18,0,-13,18,13,2735u},
 {61,18,0,-11,18,11,2852u},{62,18,0,-13,18,13,2951u},{63,13,0,-16,13,16,3068u},{64,22,0,-16,22,19,3172u},
 {65,17,0,-16,17,16,3381u},{66,17,0,-16,17,16,3517u},{67,16,0,-16,16,16,3653u},{68,18,0,-16,18,16,3781u},
 {69,15,0,-16,15,16,3925u},{70,15,0,-16,15,16,4045u},{71,18,0,-16,18,16,4165u},{72,18,0,-16,18,16,4309u},
 {73,8,0,-16,8,16,4453u},{74,8,-2,-16,10,20,4517u},{75,17,0,-16,18,16,4617u},{76,14,0,-16,14,16,4761u},
 {77,22,0,-16,22,16,4873u},{78,18,0,-16,18,16,5049u},{79,19,0,-16,19,16,5193u},{80,16,0,-16,16,16,5345u},
 {81,19,0,-16,19,19,5473u},{82,17,0,-16,17,16,5654u},{83,16,0,-16,16,16,5790u},{84,15,0,-16,15,16,5918u},
 {85,18,0,-16,18,16,6038u},{86,17,0,-16,17,16,6182u},{87,24,0,-16,24,16,6318u},{88,17,0,-16,17,16,6510u},
 {89,16,-1,-16,18,16,6646u},{90,16,0,-16,16,16,6790u},{91,10,0,-17,10,20,6918u},{92,8,0,-16,9,18,7018u},
 {93,10,0,-17,10,20,7099u},{94,18,0,-16,18,16,7199u},{95,11,0,0,11,5,7343u},{96,11,0,-18,11,18,7371u},
 {97,15,0,-12,15,12,7470u},{98,16,0,-17,16,17,7560u},{99,13,0,-12,13,12,7696u},{100,16,0,-17,16,17,7774u},
 {101,15,0,-12,15,12,7910u},{102,10,0,-17,10,17,8000u},{103,16,0,-12,16,17,8085u},{104,16,0,-17,16,17,8221u},
 {105,8,0,-17,8,17,8357u},{106,8,-1,-17,9,22,8425u},{107,15,0,-17,16,17,8524u},{108,8,0,-17,8,17,8660u},
 {109,23,0,-12,23,12,8728u},{110,16,0,-12,16,12,8866u},{111,15,0,-12,15,12,8962u},{112,16,0,-12,16,17,9052u},
 {113,16,0,-12,16,17,9188u},{114,11,0,-12,11,12,9324u},{115,13,0,-12,13,12,9390u},{116,11,0,-15,11,15,9468u},
 {117,16,0,-12,16,12,9551u},{118,14,0,-12,15,12,9647u},{119,20,0,-12,20,12,9737u},{120,14,0,-12,14,12,9857u},
 {121,14,0,-12,14,17,9941u},{122,13,0,-12,13,12,10060u},{123,16,0,-17,16,20,10138u},{124,8,0,-17,8,22,10298u},
 {125,16,0,-17,16,20,10386u},{126,18,0,-10,18,10,10546u},{161,10,0,-12,10,16,10636u},{176,11,0,-16,11,16,10716u},
 {183,8,0,-10,8,10,10804u},{191,13,0,-12,13,17,10844u},{193,17,0,-21,17,21,10955u},{201,15,0,-21,15,21,11134u},
 {205,8,0,-21,8,21,11292u},{209,18,0,-21,18,21,11376u},{211,19,0,-21,19,21,11565u},{218,18,0,-21,18,21,11765u},
 {220,18,0,-21,18,21,11954u},{225,15,0,-18,15,18,12143u},{233,15,0,-18,15,18,12278u},{237,8,0,-18,9,18,12413u},
 {241,16,0,-18,16,18,12494u},{243,15,0,-18,15,18,12638u},{250,16,0,-18,16,18,12773u},{252,16,0,-17,16,17,12917u},
 {32,10,0,0,0,0,0u},{33,13,0,-20,13,20,13053u},{34,15,0,-20,15,20,13183u},{35,23,0,-20,23,20,13333u},
 {36,19,0,-21,19,25,13563u},{37,28,0,-20,28,20,13801u},{38,24,0,-20,24,20,14081u},{39,9,0,-20,9,20,14321u},
 {40,13,0,-21,13,25,14411u},{41,13,0,-21,13,25,14574u},{42,15,0,-20,15,20,14737u},{43,23,0,-17,23,17,14887u},
 {44,11,0,-5,11,9,15083u},{45,12,0,-10,12,10,15133u},{46,11,0,-5,11,5,15193u},{47,10,0,-20,11,23,15221u},
 {48,19,0,-20,19,20,15348u},{49,19,0,-20,19,20,15538u},{50,19,0,-20,19,20,15728u},{51,19,0,-20,19,20,15918u},
 {52,19,0,-20,19,20,16108u},{53,19,0,-20,19,20,16298u},{54,19,0,-20,19,20,16488u},{55,19,0,-20,19,20,16678u},
 {56,19,0,-20,19,20,16868u},{57,19,0,-20,19,20,17058u},{58,11,0,-15,11,15,17248u},{59,11,0,-15,11,19,17331u},
 {60,23,0,-17,23,17,17436u},{61,23,0,-13,23,13,17632u},{62,23,0,-17,23,17,17782u},{63,16,0,-20,16,20,17978u},
 {64,28,0,-20,28,25,18138u},{65,22,0,-20,22,20,18488u},{66,21,0,-20,21,20,18708u},{67,21,0,-20,21,20,18918u},
 {68,23,0,-20,23,20,19128u},{69,19,0,-20,19,20,19358u},{70,19,0,-20,19,20,19548u},{71,23,0,-20,23,20,19738u},
 {72,23,0,-20,23,20,19968u},{73,10,0,-20,10,20,20198u},{74,10,-2,-20,12,26,20298u},{75,22,0,-20,23,20,20454u},
 {76,18,0,-20,18,20,20684u},{77,28,0,-20,28,20,20864u},{78,23,0,-20,23,20,21144u},{79,24,0,-20,24,20,21374u},
 {80,21,0,-20,21,20,21614u},{81,24,0,-20,24,24,21824u},{82,22,0,-20,22,20,22112u},{83,20,0,-20,20,20,22332u},
 {84,19,0,-20,19,20,22532u},{85,23,0,-20,23,20,22722u},{86,22,0,-20,22,20,22952u},{87,31,0,-20,31,20,23172u},
 {88,22,0,-20,22,20,23482u},{89,20,-1,-20,22,20,23702u},{90,20,0,-20,20,20,23922u},{91,13,0,-21,13,25,24122u},
 {92,10,0,-20,11,23,24285u},{93,13,0,-21,13,25,24412u},{94,23,0,-20,23,20,24575u},{95,14,0,0,14,7,24805u},
 {96,14,0,-22,14,22,24854u},{97,19,0,-15,19,15,25008u},{98,20,0,-21,20,21,25151u},{99,17,0,-15,17,15,25361u},
 {100,20,0,-21,20,21,25489u},{101,19,0,-15,19,15,25699u},{102,12,0,-21,13,21,25842u},{103,20,0,-15,20,21,25979u},
 {104,20,0,-21,20,21,26189u},{105,10,0,-21,10,21,26399u},{106,10,-1,-21,11,27,26504u},{107,19,0,-21,20,21,26653u},
 {108,10,0,-21,10,21,26863u},{109,29,0,-15,29,15,26968u},{110,20,0,-15,20,15,27186u},{111,19,0,-15,19,15,27336u},
 {112,20,0,-15,20,21,27479u},{113,20,0,-15,20,21,27689u},{114,14,0,-15,14,15,27899u},{115,17,0,-15,17,15,28004u},
 {116,13,0,-20,13,20,28132u},{117,20,0,-15,20,15,28262u},{118,18,0,-15,18,15,28412u},{119,26,0,-15,26,15,28547u},
 {120,18,0,-15,18,15,28742u},{121,18,0,-15,18,21,28877u},{122,16,0,-15,16,15,29066u},{123,20,0,-21,20,26,29186u},
 {124,10,0,-21,10,28,29446u},{125,20,0,-21,20,26,29586u},{126,23,0,-12,23,12,29846u},{161,13,0,-15,13,20,29984u},
 {176,14,0,-21,14,21,30114u},{183,11,0,-12,11,12,30261u},{191,16,0,-15,16,21,30327u},{193,22,0,-26,22,26,30495u},
 {201,19,0,-26,19,26,30781u},{205,10,0,-26,10,26,31028u},{209,23,0,-26,23,26,31158u},{211,24,0,-26,24,26,31457u},
 {218,23,0,-26,23,26,31769u},{220,23,0,-26,23,26,32068u},{225,19,0,-22,19,22,32367u},{233,19,0,-22,19,22,32576u},
 {237,10,0,-22,11,22,32785u},{241,20,0,-22,20,22,32906u},{243,19,0,-22,19,22,33126u},{250,20,0,-22,20,22,33335u},
 {252,20,0,-22,20,22,33555u},{32,12,0,0,0,0,0u},{33,16,0,-25,16,25,33775u},{34,18,0,-25,18,25,33975u},
 {35,28,0,-25,28,25,34200u},{36,24,0,-26,24,31,34550u},{37,34,0,-25,34,25,34922u},{38,30,0,-25,30,25,35347u},
 {39,10,0,-25,10,25,35722u},{40,16,0,-26,16,30,35847u},{41,16,0,-26,16,30,36087u},{42,18,0,-25,18,25,36327u},
 {43,28,0,-22,28,22,36552u},{44,13,0,-6,13,11,36860u},{45,14,0,-13,14,13,36932u},{46,13,0,-6,13,6,37023u},
 {47,12,0,-25,13,28,37062u},{48,24,0,-25,24,25,37244u},{49,24,0,-25,24,25,37544u},{50,24,0,-25,24,25,37844u},
 {51,24,0,-25,24,25,38144u},{52,24,0,-25,24,25,38444u},{53,24,0,-25,24,25,38744u},{54,24,0,-25,24,25,39044u},
 {55,24,0,-25,24,25,39344u},{56,24,0,-25,24,25,39644u},{57,24,0,-25,24,25,39944u},{58,14,0,-19,14,19,40244u},
 {59,14,0,-19,14,24,40377u},{60,28,0,-20,28,20,40545u},{61,28,0,-17,28,17,40825u},{62,28,0,-20,28,20,41063u},
 {63,20,0,-25,20,25,41343u},{64,34,0,-25,34,30,41593u},{65,26,0,-25,27,25,42103u},{66,26,0,-25,26,25,42441u},
 {67,25,0,-25,25,25,42766u},{68,28,0,-25,28,25,43079u},{69,23,0,-25,23,25,43429u},{70,23,0,-25,23,25,43717u},
 {71,28,0,-25,28,25,44005u},{72,28,0,-25,28,25,44355u},{73,13,0,-25,13,25,44705u},{74,13,-2,-25,15,32,44868u},
 {75,26,0,-25,28,25,45108u},{76,22,0,-25,22,25,45458u},{77,34,0,-25,34,25,45733u},{78,28,0,-25,28,25,46158u},
 {79,29,0,-25,29,25,46508u},{80,25,0,-25,25,25,46871u},{81,29,0,-25,29,30,47184u},{82,26,0,-25,26,25,47619u},
 {83,24,0,-25,24,25,47944u},{84,23,0,-25,24,25,48244u},{85,28,0,-25,28,25,48544u},{86,26,0,-25,27,25,48894u},
 {87,38,0,-25,38,25,49232u},{88,26,0,-25,26,25,49707u},{89,25,-1,-25,26,25,50032u},{90,25,0,-25,25,25,50357u},
 {91,16,0,-26,16,30,50670u},{92,12,0,-25,13,28,50910u},{93,16,0,-26,16,30,51092u},{94,28,0,-25,28,25,51332u},
 {95,17,0,0,17,8,51682u},{96,17,0,-27,17,27,51750u},{97,23,0,-19,23,19,51980u},{98,24,0,-26,24,26,52199u},
 {99,20,0,-19,20,19,52511u},{100,24,0,-26,24,26,52701u},{101,23,0,-19,23,19,53013u},{102,15,0,-26,16,26,53232u},
 {103,24,0,-19,24,26,53440u},{104,24,0,-26,24,26,53752u},{105,12,0,-26,12,26,54064u},{106,12,-2,-26,14,33,54220u},
 {107,23,0,-26,24,26,54451u},{108,12,0,-26,12,26,54763u},{109,35,0,-19,35,19,54919u},{110,24,0,-19,24,19,55252u},
 {111,23,0,-19,23,19,55480u},{112,24,0,-19,24,26,55699u},{113,24,0,-19,24,26,56011u},{114,17,0,-19,17,19,56323u},
 {115,20,0,-19,20,19,56485u},{116,16,0,-24,16,24,56675u},{117,24,0,-19,24,19,56867u},{118,22,0,-19,22,19,57095u},
 {119,31,0,-19,31,19,57304u},{120,22,0,-19,22,19,57599u},{121,22,0,-19,22,26,57808u},{122,20,0,-19,20,19,58094u},
 {123,24,0,-26,24,31,58284u},{124,12,0,-26,12,34,58656u},{125,24,0,-26,24,31,58860u},{126,28,0,-15,28,15,59232u},
 {161,16,0,-19,16,25,59442u},{176,17,0,-25,17,25,59642u},{183,13,0,-15,13,15,59855u},{191,20,0,-19,20,26,59953u},
 {193,26,0,-31,27,31,60213u},{201,23,0,-31,23,31,60632u},{205,13,0,-31,13,31,60989u},{209,28,0,-32,28,32,61191u},
 {211,29,0,-31,29,31,61639u},{218,28,0,-31,28,31,62089u},{220,28,0,-31,28,31,62523u},{225,23,0,-27,23,27,62957u},
 {233,23,0,-27,23,27,63268u},{237,12,0,-27,14,27,63579u},{241,24,0,-27,24,27,63768u},{243,23,0,-27,23,27,64092u},
 {250,24,0,-27,24,27,64403u},{252,24,0,-26,24,26,64727u},{32,16,0,0,0,0,0u},{33,21,0,-34,21,34,65039u},
 {37,46,0,-35,46,35,65396u},{40,21,0,-35,21,41,66201u},{41,21,0,-35,21,41,66632u},{43,39,0,-29,39,29,67063u},
 {44,17,0,-9,17,15,67629u},{45,19,0,-17,19,17,67757u},{46,17,0,-9,17,9,67919u},{47,17,0,-34,17,38,67996u},
 {48,32,0,-35,32,35,68319u},{49,32,0,-34,32,34,68879u},{50,32,0,-35,32,35,69423u},{51,32,0,-35,32,35,69983u},
 {52,32,0,-34,32,34,70543u},{53,32,0,-34,32,34,71087u},{54,32,0,-35,32,35,71631u},{55,32,0,-34,32,34,72191u},
 {56,32,0,-35,32,35,72735u},{57,32,0,-35,32,35,73295u},{58,18,0,-25,18,25,73855u},{60,39,0,-27,39,27,74080u},
 {62,39,0,-27,39,27,74607u},{63,27,0,-34,27,34,75134u},{65,36,0,-34,36,34,75593u},{66,35,0,-34,35,34,76205u},
 {67,34,0,-35,34,35,76800u},{68,38,0,-34,38,34,77395u},{69,31,0,-34,31,34,78041u},{70,31,0,-34,31,34,78568u},
 {71,38,0,-35,38,35,79095u},{72,38,0,-34,39,34,79760u},{73,17,0,-34,17,34,80423u},{74,17,-3,-34,20,43,80712u},
 {75,36,0,-34,38,34,81142u},{76,29,0,-34,29,34,81788u},{77,46,0,-34,46,34,82281u},{78,38,0,-34,39,34,83063u},
 {79,39,0,-35,39,35,83726u},{80,34,0,-34,34,34,84409u},{81,39,0,-35,39,42,84987u},{82,35,0,-34,35,34,85806u},
 {83,33,0,-35,33,35,86401u},{84,31,0,-34,32,34,86979u},{85,37,0,-34,37,34,87523u},{86,36,0,-34,36,34,88152u},
 {87,51,0,-34,51,34,88764u},{88,35,0,-34,35,34,89631u},{89,33,-1,-34,35,34,90226u},{90,33,0,-34,33,34,90821u},
 {161,21,0,-25,21,34,91382u},{183,17,0,-20,17,20,91739u},{191,27,0,-25,27,35,91909u},{193,36,0,-42,36,42,92382u},
 {201,31,0,-42,31,42,93138u},{205,17,0,-42,17,42,93789u},{209,38,0,-42,39,42,94146u},{211,39,0,-42,39,42,94965u},
 {218,37,0,-42,37,42,95784u},{220,37,0,-43,37,43,96561u},{32,31,0,0,0,0,0u},{48,61,0,-65,61,66,97357u},
 {49,61,0,-64,61,64,99370u},{50,61,0,-65,61,65,101322u},{51,61,0,-65,61,66,103305u},{52,61,0,-64,61,64,105318u},
 {53,61,0,-64,61,65,107270u},{54,61,0,-65,61,66,109253u},{55,61,0,-64,61,64,111266u},{56,61,0,-65,61,66,113218u},
 {57,61,0,-65,61,66,115231u},{63,51,0,-64,51,64,117244u},{69,60,0,-64,60,64,118876u},{78,74,0,-64,74,64,120796u},
 {83,63,0,-65,63,66,123164u},{84,60,0,-64,60,64,125243u},
};
static const char fg_b64[] =
"AA7/4AAADv/gAAAO/+AAAA7/4AAADv/gAAAO/+AAAAz/0AAAC/+wAAAJ/5AAAAf/cAAAAAAAAAAAAAAAAA7/4AAADv/gAAAO/+AAAA7/4AAA76A/9gAO+gP/"
"YADvoD/2AA76A/9gAO+gP/YADvoD/2AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC/oAf9AAAAAA"
"DvcAr6AAAAAAL/QA33AAAAAAX/EB/0AAAAAAj9AF/xAAAE/////////gAE/////////gAAAF/xAv9AAAAAAJ/ABv8QAAAAAN+ACfwAAACP////////sACP//"
"//////sAAACvsAb+AAAAAADvgAr7AAAAAAL/QA73AAAAAAb+AD/zAAAAAAAAP4AAAAAAAAP4AAAAAAKM7/2mIAAD7/////0AAN/5T4JIsAA//zP4AAAABP/4"
"P4AAAAAv///8cwAAAL/////9QAABr/////8wAAAnv///+gAAAAP5Xv/AAAAAP4Cv+wBMcyP4Pf9wBP//////sAADi97/2lAAAAAAP4AAAAAAAAP4AAAAAAAA"
"P4AAAAAAXO60AAAAf9EAAAb///9QAALvQAAADv0i7+AAC/oAAAA/+ACP8wBf4QAAAE/2AG/0Ae9gAAAAP/gAj/MJ/AAAAAAO/SLv4D/zAAAAAAb///9Qz4BL"
"7sUAAFzuxAf9Ff///2AAAAAAL/QN/jLf4QAAAAC/oD/5AH/0AAAABf4QT/cAb/UAAAAe9gA/+QB/9AAAAJ+wAA3+Mt/hAAAE/yAABf///2AAAA34AAAAS+7F"
"AAAABK3uxyAAAAAACP////4AAAAAAv/8ITawAAAAAE//oAAAAAAAAAHv/zAAAAAAAAAK//0gAAAAAAAK///8EADf9wAJ////+gAO/1AD//wu//gD//IAj/9A"
"P//1n/0ACv/xAG////+AAJ//MACf///hAAX/+QAAv//2AAAM//ghXf//sAAAHP///////7AAAAa+/tpiz/+wAO+gAA76AADvoAAO+gAA76AADvoAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD//EAAAv/kAAAT/8gAACv/AAAAf/2AAAG//IAAAr/4AAADf+wAAAP/6AAAB//kAAAH/+QAAAP/6AAAA"
"3/sAAACv/gAAAG//IAAAH/9gAAAK/7AAAAT/8gAAAL/5AAAAP/8QAe/zAAAAj/sAAAAf/0AAAAv/sAAABv/yAAAB//cAAADf+wAAAK/+AAAAn/8QAACP/yAA"
"AI//IAAAn/8QAACv/gAAAN/7AAAB//cAAAb/8gAAC/+wAAAf/0AAAI/7AAAB7/MAAAAAL6AAAAAAL6AAACxgL6AqgDz9j8r/kABL//6BAABL//6BADz9j8r/"
"kCxgL6AqgAAAL6AAAAAAL6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/gAAAAAAAAAH/gAAAAAAAAAH/gAAAAAAAAAH/gAAA"
"AAAAAAH/gAAAAACv////////IACv////////IACv////////IAAAAAH/gAAAAAAAAAH/gAAAAAAAAAH/gAAAAAAAAAH/gAAAAAAAAAH/gAAAAAC//yAAv/8g"
"AL//IADf/QAC//MABv9wAAr8AAAM///+AM///+AM///+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAv/8gAL//IAC//yAAv/8gAAAI/QAAAM+AAAAv9AAAB/4A"
"AAC/kAAAH/UAAAb+AAAAv6AAAB/1AAAF/xAAAK+wAAAO9gAABP8gAACfwAAADfcAAAP/IAAAj9AAAA34AAAAAABK3+tgAAAAn////8EAAI//YT7/wAAv/7AA"
"b/9gB//3AAL/+wC//1AAD//wDf/zAADv/yDv/zAADf/zDv/zAADf/zDf/zAADv/yC//1AAD//wB//3AAL/+wAv/7AAb/9gAI//YT7/wAAAn////8EAAABK7+"
"tgAAABSM//8gAAAI////8gAAAHtzz/8gAAAAAAz/8gAAAAAAz/8gAAAAAAz/8gAAAAAAz/8gAAAAAAz/8gAAAAAAz/8gAAAAAAz/8gAAAAAAz/8gAAAAAAz/"
"8gAAAAAAz/8gAAAAAAz/8gAAAG///////AAG///////AADe97+tQAAA//////7EAA/+jFO//kAA/UAAE//8QA0AAAA//8wAAAAAA7/8wAAAAAC//8QAAAAAI"
"//oAAAAABP/+IAAAAATv/kAAAAAG//5AAAAAB//+MAAAAAn//SAAAAAK//wQAAAABP//////9gBP//////9gACa97+txAAAN/////+MAALgxFM//0AAAAAAD"
"//8gAAAAAA//8gAAAAAD//4AAAAAFM//UAAADP///DAAAADP///8IAAAAAE7//4QAAAAAA3/9gAAAAAAn/+AAAAAAAz/9gB6UxE6//4QCP/////+QAAVnO/t"
"phAAAAAAHf//AAAAAAr///AAAAAG////AAAAA//u//AAAAHf9e//AAAAr/kO//AAAF/9EO//AAAu/0AO//AADP+QAO//AAD/0QAO//AAD////////0D/////"
"///0AAAAAO//AAAAAAAO//AAAAAAAO//AAAAAAAO//AAAK//////kAAK//////kAAK/5AAAAAAAK/5AAAAAAAK/5AAAAAAAK/5AAAAAAAK/+7+yCAAAK////"
"/+UAAJhCE6//8gAAAAAAv/+AAAAAAAf/+wAAAAAAf/+wAAAAAAz/+ABLcxE6//4gBP/////+MAADi97+txAAAAAFrf7JMAAAG/////8QABz/5iElsQAI//MA"
"AAAAAe/5AAAAAABf/5rf61AACP//////kACf//oiv/9gCf//IAP//QCP/9AADv/xBv/8AADf/xA//9AADv/wAM//IAP/+wAE//oiv/8wAAb////+UAAAAp3+"
"2SAACP//////+ACP//////+AAAAAAB7/9wAAAAAH//4QAAAAAN//kAAAAABP//IAAAAAC//6AAAAAAL//zAAAAAAj/+wAAAAAB7/9AAAAAAG//wAAAAAAM//"
"YAAAAABP/9AAAAAACv/3AAAAAAL//hAAAAAAj/+AAAAAAAKM7+2UAAAE7/////gAAN//YT7/8wA//8AAf/+ABP/6AAX/+AAf/8AAf/9QAI//YT7/wAAAbf//"
"/pEAABnv///7MAAd/+QSv/8wB//3AAL/+wCf/0AAD//gCP/3AAL//QA//+QSv/+AAH//////sAAAOc7+2lAAAAF879pAAAAD3////5AAAd/+QX//cAB//3AA"
"3/8QC//zAAn/9wDf/yAAj/+gDP/zAAn//ACf/3AAz//QA//+MX///QAG///////AAAOt/rf/+QAAAAAAX/9AAAAAAA3/wAAKcxFM/+IAAM/////TAAACfO/r"
"YQAAAI//UAAI//UAAI//UAAI//UAAAAAAAAAAAAAAAAAAAAAAAAAAI//UAAI//UAAI//UAAI//UAAI//UAAI//UAAI//UAAI//UAAAAAAAAAAAAAAAAAAAAA"
"AAAAAI//UAAI//UAAI//UAAK/+IAAO/2AAA/+wAAB/4QAAAAAAAAAAACfCAAAAAAABa//yAAAAABW////BAAAAWu///HIAAAOe///HIAAAAAr//HIAAAAAAA"
"r/+2EAAAAAAAOe//+2EAAAAAAAWu//+3IAAAAAABW////BAAAAAAABa//yAAAAAAAAACfCAAAAAAAAAAAAAAr////////yAAr////////yAAr////////yAA"
"AAAAAAAAAAAAAAAAAAAAAAAAr////////yAAr////////yAAr////////yAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAmUAAAAAAAAAAr/2DAAAAAAAA"
"fv//2CAAAAAAAEnv//xyAAAAAAAEnv//xgAAAAAAAEnv/yAAAAAAAEnv/yAAAAAEnv//xgAAAEnv//xyAAAAfv//2CAAAAAAr/2DAAAAAAAAmUAAAAAAAAAA"
"AAAAAAAAAAABWs79pQAAf/////gAB6UgPf/yAAAAAJ//QAAAAB3/8wAAABz/+wAAABz/+xAAAAr/+wAAAAL//RAAAABP/6AAAAAAAAAAAAAAAAAAAAAABP/5"
"AAAAAE//kAAAAAT/+QAAAABP/5AAAAAAAASd7ttyAAAAAAAEz/////+BAAAAAG/9cxAlr/wQAAAF/4AAAAAD38AAAC/2AAAAAAAd9wAAr6AAbf1q+QP+AAH/"
"IAj///35AM9ABfsAL/sir/kAn2AH+QBv8QAf+QCfYAj3AI/gAA75AM9AB/gAb/EAH/kD/hAF+wAv+yGv+V74AAH/EAj///3//5AAAK+QAG39av2kAAAAL/YA"
"AAAAAAAAAAAG/3AAAAAHcAAAAAB//XMRJ9/hAAAAAATf/////mAAAAAAAAWd79pgAAAAAAAC///zAAAAAACP//+AAAAAAA3///0AAAAABP////QAAAAAn/9/"
"/6AAAAAe/9Df/hAAAAb/+Aj/9gAAAL//MC//sAAAL//QAM//IAAH//cAB//4AADf///////QAD////////9ACf/yAAAC//kA7/0AAAAN/+Ff/6AAAACf/1v/"
"9gAAAAX/+wD////+yTAAAA///////3AAAP//IAX//zAAD//yAAv/9wAA//8gAJ//gAAP//IAC//2AAD//yAF//4QAA///////TAAAP//////+QAAD//yACv/"
"+QAA//8gAB//8QAP//IAAO//MAD//yAAH//yAA//8gAr//wAAP///////jAAD/////63EAAAAAKM7+24MAABn/////+wABz//EETjrAAr/+wAAACgAP//yAA"
"AAAACP/7AAAAAAAM//cAAAAAAA3/9gAAAAAADf/2AAAAAAAM//cAAAAAAAj/+wAAAAAAA///IAAAAAAAr/+wAAACgAAc//xBE46wAAGf/////7AAAAKM7+24"
"MAD////tuDAAAAD///////sQAAD//yAUv//iAAD//yAACP/9AAD//yAAAN//YAD//yAAAH//sAD//yAAAE//8AD//yAAAD//8QD//yAAAD//8QD//yAAAE//"
"8AD//yAAAH//sAD//yAAAN//YAD//yAACf/9AAD//yAUv//iAAD///////sQAAD////tuDAAAAD///////MAD///////MAD//yAAAAAAD//yAAAAAAD//yAA"
"AAAAD//yAAAAAAD//yAAAAAAD//////8AAD//////8AAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAD///////YAD///////YAD/////"
"//MAD///////MAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//////8AAD//////8AAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//yAA"
"AAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAAAAnve/tt0AAABn//////9AAAc//1RAVr9AACv/7EAAAApAAP//yAAAAAAAAj/+wAAAAAAAAz/9wAAAAAAAA3/"
"9gAA////cA3/9gAA////cAz/9wAAAH//cAj/+wAAAH//cAP//yAAAH//cACv/7AAAH//cAAc//xRAq//cAABn///////cAAAAozv7cpzAAD//yAAAL//YAD/"
"/yAAAL//YAD//yAAAL//YAD//yAAAL//YAD//yAAAL//YAD//yAAAL//YAD//yAAAL//YAD/////////YAD/////////YAD//yAAAL//YAD//yAAAL//YAD/"
"/yAAAL//YAD//yAAAL//YAD//yAAAL//YAD//yAAAL//YAD//yAAAL//YAD//yAA//8gAP//IAD//yAA//8gAP//IAD//yAA//8gAP//IAD//yAA//8gAP//"
"IAD//yAA//8gAP//IAD//yAAAP//IAAA//8gAAD//yAAAP//IAAA//8gAAD//yAAAP//IAAA//8gAAD//yAAAP//IAAA//8gAAD//yAAAP//IAAA//8gAAD/"
"/yAAAf//IAAE//4AAE3/+QBP//+xAE/tpQAAAP//IAAG//9gAP//IABv//YAAP//IAb//2AAAP//IH//9gAAAP//J///UAAAAP//r//1AAAAAP////9QAAAA"
"AP////cAAAAAAP////4wAAAAAP//7//jAAAAAP//Xf/+MAAAAP//It//4wAAAP//IC3//jAAAP//IALf/+QAAP//IAAt//5AAP//IAAC3//kAP//IAAAAAD/"
"/yAAAAAA//8gAAAAAP//IAAAAAD//yAAAAAA//8gAAAAAP//IAAAAAD//yAAAAAA//8gAAAAAP//IAAAAAD//yAAAAAA//8gAAAAAP//IAAAAAD//yAAAAAA"
"///////2AP//////9gD///cAAACf//0AAP///QAAAe///QAA////UAAH///9AAD////AAA3///0AAP/+7/MAX/7//QAA//6P+QC/9//9AAD//i//Ev/i//0A"
"AP/+C/95/5H//QAA//4E/97/Mf/9AAD//gDf//sB//0AAP/+AG//9QH//QAA//4AHv/QAf/9AAD//gAJ/3AB//0AAP/+AAAAAAH//QAA//4AAAAAAf/9AAD/"
"/gAAAAAB//0AAP//0AAAj/9gAP//9wAAj/9gAP///hAAj/9gAP///4AAj/9gAP///+EAj/9gAP/+z/gAj/9gAP/+T/8gj/9gAP/+C/+Qj/9gAP/+A//yj/9g"
"AP/+AK/6j/9gAP/+AC//v/9gAP/+AAn///9gAP/+AAL///9gAP/+AACP//9gAP/+AAAe//9gAP/+AAAH//9gAAAEne/sggAAAAAs//////kAAAAu//ggO//7"
"AAAM//cAAAz/9wAE//4AAABP/+AAn/+gAAAA7/9ADP/3AAAADP/3AN//YAAAAK//gA3/9gAAAAv/+ADP/3AAAADP/3AJ//oAAAAO//QAT//gAAAE//4AAM//"
"cAAAz/9wAALv/4IDv/+wAAACz/////+QAAAAAEne/sggAAAA/////tpQAAD///////sQAP//IATf/5AA//8gAF//4QD//yAAL//zAP//IAAv//MA//8gAF//"
"4QD//yAE3/+QAP//////+xAA/////9pQAAD//yAAAAAAAP//IAAAAAAA//8gAAAAAAD//yAAAAAAAP//IAAAAAAA//8gAAAAAAAABJ3v7IIAAAAAK//////5"
"AAAALv/4IDv/+gAAC//3AAAM//cABP/+AAAAT//gAJ//oAAAAO//QAz/9wAAAAz/9wDf/2AAAACv/4AN//YAAAAL//kAz/9wAAAAz/9wCf/5AAAADv/1AE//"
"4AAABP/+EADP/3AAAM//gAAC7/+CA7//wAAAAs//////sQAAAABJ3v//cAAAAAAAAAC//SAAAAAAAAAB3/0QAAAAAAAAAu/8EAAA/////skgAAAP//////9Q"
"AAD//yAY//4QAA//8gAN//UAAP//IAC//2AAD//yAAv/9QAA//8gAN//IAAP//IBj/+AAAD//////nAAAA//////6AAAAP//IE3/+AAAD//yAD//8wAA//8g"
"AK//sAAP//IAAv//QAD//yAACv/7AA//8gAAL//0AAF87+7KgQAALf/////zAADP/lETjvMAA//3AAABgwAG//YAAAAAAAb//TAAAAAAA////acwAAAAr///"
"//1QAAAJ//////cAAAAWrf///gAAAAAAOv//MAAAAAAA3/8wBIEAAADf/xAE/pQQKP/6AAT//////8EAAWm97/22AADf////////3f////////0AAAj/+QAA"
"AAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAAAAAAj/+QAA"
"AAAAj/+QAAAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA"
"//8gAAT//QAA7/8wAAX//AAA3/9AAAb/+wAAn/+AAAr/9wAAL//mEX//4QAABe/////9MAAAACe+/+txAAC//3AAAABv/7X//AAAAAz/9Q7/8gAAAv/+EJ//"
"gAAAf/+QA//9AAAN//QADf/0AAP//QAAf/+QAJ//gAAC//4ADv/yAAAL//UE//sAAABv/6Cv/2AAAAHv/y7/4QAAAAn/+//6AAAAAE////9AAAAAAN///9AA"
"AAAACP//+AAAAAAAL///MAAAP/+wAADv/0AAB//3Dv/gAAP//3AAC//zC//zAAf//7AADv/gCP/3AAr//+AAP/+wBP/6AA7+v/MAb/+AAf/+AC/7f/YAr/9A"
"AM//MG/3T/oA7/8QAI//YK/0D/0C//wAAF//oN/xC/8m//kAAB//0v/ACP9p//UAAA3/9/+ABP+d//EAAAn//v9QAf/v/9AAAAb///8QAM///5AAAAL///wA"
"AJ///2AAAADf//kAAF///yAAAACv//UAAB///gAAHv/0AAAG//0QX//hAALv/0AAr/+gAL//kAAB7/9Qb//RAAAE//4+//QAAAAJ////+AAAAAAd///8AAAA"
"AABP//8wAAAAAAf///YAAAAAA////+IAAAAAz//f/7AAAACP/8Hf/3AAAD//8gP//yAADf/3AAf//AAI//sAAAz/9wT//iAAAC//8x3/+QAAAL//wAT//0AA"
"Bf//MACf/9EAHv/3AAAd//gAr//AAAAE//80//8wAAAAn//N//gAAAAAHf///8AAAAAABP///zAAAAAAAJ//+AAAAAAAAC//8QAAAAAAAC//8AAAAAAAAC//"
"8AAAAAAAAC//8AAAAAAAAC//8AAAAAAAAC//8AAAAAAAAC//8AAAAAz///////+wDP///////7AAAAAADP//oAAAAACP//4gAAAABf//9QAAAAAu//+QAAAA"
"AM///AAAAAAJ///iAAAAAG///1AAAAAD7//4AAAAAB3//7AAAAAAr//+IAAAAAb///QAAAAAD///cAAAAAAP////////8A/////////wAv///4AC////gAL/"
"+AAAAv/4AAAC//gAAAL/+AAAAv/4AAAC//gAAAL/+AAAAv/4AAAC//gAAAL/+AAAAv/4AAAC//gAAAL/+AAAAv/4AAAC//gAAAL/+AAAAv///4AC////gN+A"
"AAAI/QAAAD/yAAAA33AAAAn8AAAAT/IAAADvYAAACvsAAABf8QAAAf9QAAAL+gAAAG/gAAAB/1AAAAv5AAAAf+AAAAL/QAAADPgAAACP0Aj///8wCP///zAA"
"AH//MAAAf/8wAAB//zAAAH//MAAAf/8wAAB//zAAAH//MAAAf/8wAAB//zAAAH//MAAAf/8wAAB//zAAAH//MAAAf/8wAAB//zAAAH//MAj///8wCP///zAA"
"AAAJ/9IAAAAAAACP//0QAAAAAAf//v/BAAAAAG/+Qa/8EAAABv+yAAf/sAAAX/gAAAA9+wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD//////////////wB/9gAAAACP8w"
"AAAACP0QAAAACPoAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"ACe9/+txAAAP/////9IAAMYxAn//oAAAAAAAz/4AABjO////8QA+//////8gC//4EAz/8gD//gAA3/8gD//gAE//8gDP/3FN//8gBP///7z/8gADvv1wz/8g"
"Av/6AAAAAAAC//oAAAAAAAL/+gAAAAAAAv/6AAAAAAAC//oAAAAAAAL/+gff6SAAAv/7z///4wAC///CFv/9AAL//yAAr/9QAv/9AABv/5AC//sAAE//sAL/"
"+wAAT/+wAv/9AABv/5AC//8gAK//UAL//8IW//0AAv/7z///4wAC//oH3+ogAAABa+/scQAD3////4AB7/+CE3cAj/+QAAAADf/zAAAAAP//AAAAAA//8AAA"
"AADf/zAAAAAI//kAAAAAHv/4ICdwAD3////4AAAWvv7HEAAAAAAA//4AAAAAAAD//gAAAAAAAP/+AAAAAAAA//4AAAAAAAD//gAABL7sUP/+AABv///4//4A"
"Av/+QE7//gAJ//YAB//+AA3/8gAC//4AD//wAAD//gAP//AAAP/+AA3/8gAC//4ACf/2AAf//gAC//5ATv/+AABv///4//4AAAS+7FD//gAAAXvv62AAAAPf"
"////wgAC7/5BTv/AAJ//UABv/1AN//EAAv/6AP///////8AP///////9AN/+AAAAAAAJ//UAAAAAAC7/5hEkfEAAPf/////0AAAWvv7bcwAAAq3//AAu///8"
"AH//gAAAr/8wAACv/zAAn/////ef////9wCv/zAAAK//MAAAr/8wAACv/zAAAK//MAAAr/8wAACv/zAAAK//MAAAr/8wAACv/zAAAAS+7FD//gAAb///+P/+"
"AAL//kBO//4ACf/3AAf//gAN//IAAv/+AA//8AAA//4AD//wAAD//gAN//IAAv/+AAn/9gAH//4AAv/+QE7//gAAb///+P/+AAAEvuxQ//0AAAAAAAL/+wAA"
"AAAACP/2AAB5QgKP/8AAAI/////8IAAAFr3+2lAAAAL/+gAAAAAAAv/6AAAAAAAC//oAAAAAAAL/+gAAAAAAAv/6AAAAAAAC//oH3+swAAL/+7////MAAv//"
"wxn/+gAC//8gAf/9AAL//AAA7/4AAv/7AADv/gAC//oAAO/+AAL/+gAA7/4AAv/6AADv/gAC//oAAO/+AAL/+gAA7/4AAv/6AADv/gAC//oAAv/6AAL/+gAC"
"//oAAAAAAAL/+gAC//oAAv/6AAL/+gAC//oAAv/6AAL/+gAC//oAAv/6AAL/+gAC//oAAv/6AAAv/6AAAv/6AAAv/6AAAv/6AAAAAAAAAv/6AAAv/6AAAv/6"
"AAAv/6AAAv/6AAAv/6AAAv/6AAAv/6AAAv/6AAAv/6AAAv/6AAAv/6AAAv/6AABP/5AAGv/1AL//+wAL/9gQAAL/+gAAAAAAAv/6AAAAAAAC//oAAAAAAAL/"
"+gAAAAAAAv/6AAAAAAAC//oABv/9IAL/+gBv/9IAAv/6Bv/8EAAC//pv/8EAAAL//v/7EAAAAv///+EAAAAC////+gAAAAL/+8//oAAAAv/6HP/5AAAC//oB"
"3/+QAAL/+gAt//kAAv/6AALv/4AC//oAAv/6AAL/+gAC//oAAv/6AAL/+gAC//oAAv/6AAL/+gAC//oAAv/6AAL/+gAC//oAAv/6AAL/+gAC//oAAv/6AAP/"
"+hjf1wBb7sUAAD//vP//+Y////YAA///si3//4FP/+AAP//xAI//0AC//yAD//wAB//4AAr/8wA//7AAb/9wAK//MAP/+gAG//cACv/zAD//oABv/3AAr/8w"
"A//6AAb/9wAK//MAP/+gAG//cACv/zAD//oABv/3AAr/8wA//6AAb/9wAK//MAL/+gff6zAAAv/7v///8wAC///DGf/6AAL//yAB//0AAv/8AADv/gAC//sA"
"AO/+AAL/+gAA7/4AAv/6AADv/gAC//oAAO/+AAL/+gAA7/4AAv/6AADv/gAC//oAAO/+AAABe+/sggAAA+/////lAALv/kA9//MAn/9wAF//sA3/8gAA//8A"
"//8AAA3/8g//8AAA3/8g3/8gAA//8An/9wAF//sALv/kA9//MAA+/////lAAABe+/sggAAL/+gff6SAAAv/7z///4wAC///CFv/9AAL//yAAr/9QAv/9AABv"
"/5AC//sAAE//sAL/+wAAT/+wAv/9AABv/5AC//8gAK//UAL//8IW//0AAv/7z///4wAC//oH3+ogAAL/+gAAAAAAAv/6AAAAAAAC//oAAAAAAAL/+gAAAAAA"
"Av/6AAAAAAAABL7sUP/+AABv///4//4AA//+QE7//gAJ//YAB//+AA3/8gAC//4AD//wAAD//gAP//AAAP/+AA3/8gAC//4ACf/2AAf//gAC//5ATv/+AABv"
"///4//4AAAS+7FD//gAAAAAAAP/+AAAAAAAA//4AAAAAAAD//gAAAAAAAP/+AAAAAAAA//4AAv/6GN/AL/+8//wC///UEAAv//MAAAL//QAAAC//sAAAAv/6"
"AAAAL/+gAAAC//oAAAAv/6AAAAL/+gAAAC//oAAAACnO/chAAD7/////QAr/wgE3xADf+gAAAAAM//2oUgAAf/////sQAH7////6AAAEac//8AAAAACv/wCZ"
"UhA9/8AK/////+QAFZzv7JIAAM//EAAADP/xAAAAz/8QAAv/////8L//////AAz/8QAAAM//EAAADP/xAAAAz/8QAAAM//EAAADP/xAAAAz/8QAAAK//YAAA"
"Bf///6AABs7/+gAE//kAAP/8AAT/+QAA//wABP/5AAD//AAE//kAAP/8AAT/+QAA//wABP/4AAD//AAE//kAAf/8AAT/+QAC//wAA//7AAf//AAB//9RXv/8"
"AACP///3//wAAAbP60D//AB//1AAAf/8Af/7AABv/2AK//EAC//hAE//cAL/+QAA3/wAf/9AAAj/8gz/0AAAL/+D//cAAAC//Y//EAAABf///6AAAAAO///0"
"AAAAAI///QAAAAAC//9wAAAf/6AAj/4ABP/2DP/QAM//IAj/8gj/8gH//2AM/9AF//YE//+gH/+gAf/5CP6v0E//YADP/Qz7b/KP/yAAj/8v9z/2z/0AAE//"
"n/QO+v/5AAAO///wCv//9QAAC///sAb///EAAAf//4AD///AAAAD//9AAO//gAAu/9EADP/0Bf/6AH//gACf/1P//AAAHP/t/+IAAALv//9AAAAAb//5AAAA"
"AJ///AAAAAX///+AAAAu/9v/9AAAz/8x7/4QCP/3AE//sF//sAAJ//eP/1AAAf/7L/+wAAb/9gr/8gAL//EE//cAH/+gAN/9AG//QABv/0DP/gAAHv+i//kA"
"AAn/+P/zAAAC////0AAAAL///3AAAABf//8gAAAADf/7AAAAAAj/9gAAAAAJ/+EAAAAAT/+QAAAAz//9EAAAAM/9kQAAAAv/////+wC//////7AAAAA+//sA"
"AAAt//9AAAAd//9QAAAL//9gAAAK//+AAAAJ//+gAAAH//+wAAAA///BAAAAD//////7AP//////sAAAAAW+/+AAAAAAX///4AAAAADP/1EAAAAAAN/9AAAA"
"AAAA7/sAAAAAAADv+wAAAAAAAO/7AAAAAAAB//oAAAAAACv/9gAAAABP//6AAAAAAE///6EAAAAAADv/9wAAAAAAAv/6AAAAAAAA7/sAAAAAAADv+wAAAAAA"
"AO/7AAAAAAAA3/0AAAAAAAC//1EAAAAAAF///+AAAAAABb7/4AAAP/QAAD/0AAA/9AAAP/QAAD/0AAA/9AAAP/QAAD/0AAA/9AAAP/QAAD/0AAA/9AAAP/QA"
"AD/0AAA/9AAAP/QAAD/0AAA/9AAAP/QAAD/0AAA/9AAAP/QAAE//2iAAAAAAT///4QAAAAAAGf/3AAAAAAAD//gAAAAAAAH/+QAAAAAAAf/5AAAAAAAB//kA"
"AAAAAAD//AAAAAAAAL//cQAAAAAAK///4AAAAAA8///gAAAAAM//ggAAAAAA//wAAAAAAAH/+QAAAAAAAf/5AAAAAAAB//kAAAAAAAP/+AAAAAAAGf/2AAAA"
"AE///+EAAAAAT//aIAAAAAAAAAAAAAAAAAAFvv63QQJ9IACf////////IACv////////EACtUQJZ3vyCAABQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAO/+AAAA7/4AAADv/gAAAO/+AAAAAAAAAAAAAAAAAH/3AAAAn/kAAAC/+wAAAM/9AAAA7/4AAADv/gAAAO/+AAAA7/4AAADv/g"
"AAAO/+AAAAbf1QAAB///9QAA7kFO0AAfsAC/EADuQU7QAAf///UAAAbP1QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAC//yAAv/8gAL//IAC//yAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAz/8gAAAADP/yAAAAAM//IAAAAAz/8gAAAAAAAAAAAAAAAAAAAAAAz/8gAA"
"AAHv/wAAAACf/7AAAAB//+IAAAB///UAAAAv//YAAAAG//oAAAAAf/9wAAAAA//8ISW1AAn/////UAAFvv7JUAAAAAAAj/UAAAAAAABP9QAAAAAAAB31AAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAv//8wAAAAAAj///gAAAAAAN///9AAAAAAT////0AAAAAJ//f/+gAAAAHv/Q3/4QAAAG//gI//YAAAC//zAv/7AAAC//0A"
"DP/yAAB//3AAf/+AAA3///////0AA/////////QAn/8gAAAv/5AO/9AAAADf/hX/+gAAAAn/9b//YAAAAF//sAAAAAb/gAAAAAAC74AAAAAAAM9wAAAAAAAA"
"AAAAAAAAAAAAAAAAD///////MAD///////MAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAD//////8AAD//////8AAD//yAAAAAAD//y"
"AAAAAAD//yAAAAAAD//yAAAAAAD//yAAAAAAD///////YAD///////YAAAHvwQAK/BAAb8EAAAAAAAAAAAAA//8gAP//IAD//yAA//8gAP//IAD//yAA//8g"
"AP//IAD//yAA//8gAP//IAD//yAA//8gAP//IAD//yAA//8gAAACzqMvgAAAAAAK////UAAAAAANsWzpAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP//0AAAj/9g"
"AP//9wAAj/9gAP///hAAj/9gAP///4AAj/9gAP///+EAj/9gAP/+z/gAj/9gAP/+T/8gj/9gAP/+C/+Qj/9gAP/+A//yj/9gAP/+AK/6j/9gAP/+AC//v/9g"
"AP/+AAn///9gAP/+AAL///9gAP/+AACP//9gAP/+AAAe//9gAP/+AAAH//9gAAAAAAv+MAAAAAAAAAb+MAAAAAAAAALuMAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAABJ3v7IIAAAAALP/////5AAAALv/4IDv/+wAADP/3AAAM//cABP/+AAAAT//gAJ//oAAAAO//QAz/9wAAAAz/9wDf/2AAAACv/4AN//YAAAAL//gAz/"
"9wAAAAz/9wCf/6AAAADv/0AE//4AAABP/+AADP/3AAAM//cAAC7/+CA7//sAAAAs//////kAAAAABJ3v7IIAAAAAAAAAP/sAAAAAAAAAz7AAAAAAAAAI+gAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT/"
"/QAA//8gAAT//QAA//8gAAT//QAA7/8wAAX//AAA3/9AAAb/+wAAn/+AAAr/9wAAL//mEX//4QAABe/////9MAAAACe+/+txAAAAAAf/E/9QAAAAAAf/E/9Q"
"AAAAAAf/E/9QAAAAAAAAAAAAAAAAAAAAAAAAAAAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA//8gAAT/"
"/QAA//8gAAT//QAA//8gAAT//QAA//8gAAT//QAA7/8wAAX//AAA3/9AAAb/+wAAn/+AAAr/9wAAL//mEX//4QAABe/////9MAAAACe+/+txAAAAAAAAb/cA"
"AAAAAD/3AAAAAAAd+AAAAAAACvgAAAAAAAAAAAAAAAAAAAAAAAAAJ73/63EAAA//////0gAAxjECf/+gAAAAAADP/gAAGM7////xAD7//////yAL//gQDP/y"
"AP/+AADf/yAP/+AAT//yAM//cU3//yAE////vP/yAAO+/XDP/yAAAAAALvwQAAAAABz8EAAAAAAJ/BAAAAAABvwQAAAAAAAAAAAAAAAAAAAAAAAAAXvv62AA"
"AAPf////wgAC7/5BTv/AAJ//UABv/1AN//EAAv/6AP///////8AP///////9AN/+AAAAAAAJ//UAAAAAAC7/5hEkfEAAPf/////0AAAWvv7bcwAAAB39IAAK"
"/SAABv0gAAP+IAAAAAAAAAAAAAAC//oAAC//oAAC//oAAC//oAAC//oAAC//oAAC//oAAC//oAAC//oAAC//oAAC//oAAC//oAAAAAnoAKsAAAAAT/+h2gAA"
"AACPKP/2AAAAAJ0AfrEAAAAAAAAAAAAAAAAAAAAAAAAC//oH3+swAAL/+7////MAAv//wxn/+gAC//8gAf/9AAL//AAA7/4AAv/7AADv/gAC//oAAO/+AAL/"
"+gAA7/4AAv/6AADv/gAC//oAAO/+AAL/+gAA7/4AAv/6AADv/gAAAAAALvsQAAAAABz7EAAAAAAJ/BAAAAAABvwQAAAAAAAAAAAAAAAAAAAAAAAAAXvv7IIA"
"AAPv////5QAC7/5APf/zAJ//cABf/7AN//IAAP//AP//AAAN//IP//AAAN//IN//IAAP//AJ//cABf/7AC7/5APf/zAAPv////5QAAAXvv7IIAAAAAAADP4w"
"AAAAAACf4wAAAAAABf4wAAAAAAAu4wAAAAAAAAAAAAAAAAAAAAAAAAAE//kAAP/8AAT/+QAA//wABP/5AAD//AAE//kAAP/8AAT/+QAA//wABP/4AAD//AAE"
"//kAAf/8AAT/+QAC//wAA//7AAf//AAB//9RXv/8AACP///3//wAAAbP60D//AAAAJ/gX/MAAAAAn+Bf8wAAAACf4F/zAAAAAAAAAAAAAAAAAAAAAAAABP/5"
"AAD//AAE//kAAP/8AAT/+QAA//wABP/5AAD//AAE//kAAP/8AAT/+AAA//wABP/5AAH//AAE//kAAv/8AAP/+wAH//wAAf//UV7//AAAj///9//8AAAGz+tA"
"//wAAAH//9AAAAAf//0AAAAB///QAAAAH//9AAAAAf//0AAAAB///QAAAAH//9AAAAAf//wAAAAA7/+wAAAADP/5AAAAAK//cAAAAAn/9QAAAAB//zAAAAAA"
"AAAAAAAAAAAAAAAAH//9AAAAAf//0AAAAB///QAAAAH//9AAAAAf//0AAABf/gBf/gAABf/gBf/gAABf/gBf/gAABf/gBf/gAABf/gBf/gAABf/gBf/gAABf"
"/gBf/gAABf/gBf/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAL/1AB/+AAAAAAAADv8QBf+gAAAAAAAE/8AAn/cAAAAAAACP+AAN/zAAAAAAAAz/QAL/4AAAAAj///////////gAAI////////"
"///4AACP//////////+AAAAADP9AAv/gAAAAAAAB//EAX/oAAAAAAABP/AAJ/3AAAAAAAAf/gADf8wAAAAH///////////8AAB////////////AAAf//////"
"/////wAAAABv+QAL/0AAAAAAAAr/YAH/8AAAAAAAAO/yAE/7AAAAAAAAP/0ACP9wAAAAAAAH/5AAz/MAAAAAAAAAAF/QAAAAAAAAAAX9AAAAAAAAAABf0AAA"
"AAAAAGrf////9QAAAt///////1AAAd////////UAAH//5W/RNIxQAAv/+QX9AAAAAADP/7Bf0AAAAAAL//+6/QAAAAAAf/////63IAAAAe///////5EAAAPf"
"//////+gAAAAWu//////MAAAAABv6+//9wAAAAAF/QLv/4AAAAAAX9AM//cAC6cyBf0W//9AAM////////+wAAz///////+xAADP/////slAAAAAAAAF/QAA"
"AAAAAAAAX9AAAAAAAAAABf0AAAAAAAAAAF/QAAAAAAAFvv2jAAAAAG/5AAAAAJ////9QAAAC7+EAAAAG//UY//IAAAr/UAAAAAz/kADv+AAAX/sAAAAAD/9g"
"AL/7AAHv4gAAAAAf/1AAr/wACf9gAAAAAA//YAC/+wBP/AAAAAAADP+QAO/4AN/yAAAAAAAG//UY//II/4AAAAAAAACf////UD/9ADnf62AAAAW+/aMAz/MF"
"////+gAAAAAAAAf/kB7/kU7/cAAAAAAALv0Qf/4ACf/QAAAAAAC/9QC/+wAG//EAAAAABf+gAL/6AAX/8gAAAAAe/hAAr/sABv/xAAAAAJ/2AAB//gAJ/9AA"
"AAAE/7AAAB7/kU7/YAAAAB3/IAAABf////oAAAAAj/cAAAAAOd/rYAAAAAAEre7bhAAAAAAAAAG//////3AAAAAAAAr//////3AAAAAAAB///kEVv3AAAAAA"
"AE//+gAABWAAAAAAAC///QAAAAAAAAAAAAz//4AAAAAAAAAAAAb///YAAAAAAAAAAJ////9gAAD//0AACv/////1AAL//xAAb//6b///UAX//gAA3//QB///"
"9Av/+QAC//+AAI///4//9AAE//9wAAr/////wAAD//+gAAC/////MAAB7//0AAAc///3AAAAj//+cgJ+///9EAAAHP//////////wQAAAZ///////d///BAA"
"AAKM7+24QC3//7AAX/4AAAX/4AAAX/4AAAX/4AAAX/4AAAX/4AAAX/4AAAX/4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAADP/1AAAABv/9AAAAAN//YAAAAG//4AAAAA3/+QAAAAT//0AAAACf/+AAAAAN//oAAAAB//9wAAAAX//0AAAABv//MAAAAI//8gAAAA"
"n//xAAAACP//IAAAAG//8wAAAAX//0AAAAAv//cAAAAA3/+gAAAACf/+AAAAAE//8wAAAADf/5AAAAAG//4AAAAADf/1AAAAAG//0AAAAADP/1AAAI//kAAA"
"AAHv/zAAAAAI//oAAAAAL//zAAAAAM//oAAAAAb//xAAAAAv//YAAAAA3/+gAAAACv/+AAAAAH//8gAAAAb//0AAAABf//UAAAAE//9gAAAAX//1AAAABv//"
"MAAAAH//8gAAAAr//QAAAADf/6AAAAAv//YAAAAG//8QAAAAz/+gAAAAL//zAAAACf/7AAAAAe//MAAAAI//kAAAAAAAAM9wAAAAAAAM9wAAAAlwAM9wAqQD"
"/9UM9xj/wBjv/O++/9UAAp////5wAAAAX//+IAAAAp////5wABjv++++/9UD/9UM9xj/wAlwAM9wAqQAAAAM9wAAAAAAAM9wAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA3/UAAAAAAAAAAAAN/1AAAAAAAAAAAADf9QAAAAAAAAAAAA3/UAAAAAAAAAAAAN/1"
"AAAAAAAAAAAADf9QAAAAAAAAAAAA3/UAAAAAAAD///////////gAAA///////////4AAAP//////////+AAAAAAAAN/1AAAAAAAAAAAADf9QAAAAAAAAAAAA"
"3/UAAAAAAAAAAAAN/1AAAAAAAAAAAADf9QAAAAAAAAAAAA3/UAAAAAAAAAAAAN/1AAAAAAAAL//8AAAC///AAAAv//wAAAL//8AAAE//9wAACP/8AAAAz/4g"
"AAAv/2AAAAb/sAAAAAf/////IAf/////IAf/////IAf/////IAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAv//wAAAL//8AAAC///AAA"
"Av//wAAAL//8AAAAAAAO/xAAAAT/sAAAAJ/3AAAADv8gAAAD/8AAAACP+AAAAA3/MAAAAv/QAAAAf/gAAAAM/0AAAAH/4AAAAG/5AAAAC/9QAAAB/+EAAABf"
"+gAAAAr/YAAAAO/xAAAAT/sAAAAJ/2AAAADv8gAAAD/8AAAACP9wAAAA3/MAAAAAAAABe9/tkwAAAAAF7/////oQAAAF///////8AAAC7///////+AAAn//9"
"QSn///IAHv//QAAM//9wBP//4AAAf//7AH//+wAABP//4An//6AAAD///xCf//kAAAL///IJ//+QAAAv//8gn//6AAAD///xB///sAAAT//+AE///gAAB///"
"sAHv//QAAM//9wAJ///UAp///yAALv///////4AAAF///////8EAAABe/////6EAAAAAF73+2TAAAAABR77//+AAAAAA3/////4AAAAADf/////gAAAAAN//"
"///+AAAAAAy4Uv//4AAAAAAAAB///gAAAAAAAAH//+AAAAAAAAAf//4AAAAAAAAB///gAAAAAAAAH//+AAAAAAAAAf//4AAAAAAAAB///gAAAAAAAAH//+AA"
"AAAAAAAf//4AAAAAAAAB///gAAAAAAAAH//+AAAAAAv////////4AAC/////////gAAL////////+AAAv////////4AAFHrO/+yTAAAAC///////+xAAAL//"
"//////wAAAv////////3AACrdCETr///sAAAAAAAAL///QAAAAAAAAb//8AAAAAAAACf//gAAAAAAAA///8gAAAAAABO//9gAAAAAABv//9gAAAAAACP//9Q"
"AAAAAAGv//4wAAAAAAHP//0gAAAAAALf//sQAAAAAATv//kAAAAAAADP////////8QAM/////////xAAz/////////EADP////////8QAANqzf/slQAAAAT/"
"//////0wAABP///////+IAAE////////+AAATHQhE4///7AAAAAAAACf//sAAAAAAAAK//+AAAAAAAE4///hAAAACf/////TAAAAAJ////+hAAAAAAn/////"
"5gAAAACf//////YAAAAAABJt///gAAAAAAAAL///MAAAAAAAAv//8wAtlTEBJt///xAC/////////7AAL////////+IAAv///////7IAAAJqze/tuDAAAAAA"
"AAAd///0AAAAAAAJ////QAAAAAAF////9AAAAAAB7////0AAAAAAv/2///QAAAAAb/9K//9AAAAALv+Ar//0AAAADP/ACv//QAAACP/iAK//9AAAA//1AAr/"
"/0AAAd/5AACv//QAAJ/9EAAK//9AAAv//////////zC///////////ML//////////8wv//////////zAAAAAACv//QAAAAAAAAK//9AAAAAAAAAr//0AAAA"
"AAAACv//QAAAD////////xAAAP////////EAAA////////8QAAD////////xAAAP//MAAAAAAAAA//8wAAAAAAAAD//87+2lAAAAAP///////CAAAA//////"
"//4gAAD////////7AAANhTESjv//8gAAAAAAAD///2AAAAAAAADP//cAAAAAAAAM//9wAAAAAAAD///2AAunQhEo7///EADf////////kAAN////////wQAA"
"3///////oQAAAUi83/64IAAAAAAABa3v3JUQAAAAXf/////6AAAAf///////oAAAT///////+gAAHv//xSATWZAABv//oAAAAAAAAL//8nzu2TAAAA///t//"
"//+QAAL/////////kAA//////////0AE////chXv//oAP///oAAG///QAv//9wAAL//+AA7//3AAAv//4ACv//oAAG///AAE///3EV7//3AAC////////+EA"
"AC3///////QAAAAs/////+QAAAAABa3v22EAAAL/////////9AAv/////////0AC//////////QAL/////////4QAAAAAAAI//+AAAAAAAAB7//hAAAAAAAA"
"f//5AAAAAAAADv//IAAAAAAABv//oAAAAAAAAN//8wAAAAAAAF//+wAAAAAAAAz//0AAAAAAAAX//8AAAAAAAADP//UAAAAAAABP//0AAAAAAAAL//9gAAAA"
"AAAD///QAAAAAAAAr//3AAAAAAAAL//+EAAAAAAACf//gAAAAAAAAAWs7+24IAAAAD3//////4AAAB7///////9wAAj////////+EADP//wxF///8wAM//9A"
"AAz//0AAr//0AADP//IABP//wxF///sAAAj///////0gAAAEv////+cQAAACnv/////FAAAD7///////+QAA3//5IBXv//QAP//8AAAF//+gBP//wAAAX//7"
"AD///5IBXf//oADv////////9gAG/////////AAABu//////+xAAAAFq3v/sgwAAAAADnO/rcQAAAAAa/////+UAAAAc///////2AAAJ////////8wAB///5"
"IU3//6AAX//8AAA///8QB///kAAA///1AI//+QAAD///gAf//8AAA///+QA///+SFN///6AAz/////////oAA/////////+AAATv////z//2AAABfO/aOf//"
"MAAAAAAABP//wAADxzIBOf//9QAAP///////+gAAA////////BAAAD//////+QAAAAA3ve/bcgAAAAAN//8QAADf//EAAA3//xAAAN//8QAADf//EAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADf//EAAA3//xAAAN//8QAADf//EAAA3//xAAAA3//xAAAN//8QAADf//EAAA3//xAAAN//8QAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAN//8QAADf//EAAA3//xAAAN//8QAAD//7AAAE//4gAACP/2AAAAz/oAAAAf/hAAAAAAAAAAAAAAAASnAAAAAAAAAAADjf+AAA"
"AAAAAAAnz///gAAAAAAAFb/////EAAAAAASu////xyAAAAADjf///9gwAAAAAAz////oMAAAAAAAAP//6UAAAAAAAAAAD//+kwAAAAAAAAAAz////YMAAAAA"
"AAAAOO////2CAAAAAAAAAErv///8cgAAAAAAAAFb/////EAAAAAAAAACfP//+AAAAAAAAAAAA47/gAAAAAAAAAAAAASnAAAAAAAAAAAAAAAAAAAP////////"
"//+AAAD///////////gAAA///////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP//////////+AAAD///////////gAAA//////"
"/////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMcQAAAAAAAAAAAAD/+1EAAAAAAAAAAA///+lAAAAAAAAAAJ7/"
"///YMAAAAAAAAAWu////xxAAAAAAAAAVv////7UQAAAAAAAAFr////5QAAAAAAAAACfP//gAAAAAAAAAAWv//4AAAAAAAAFr////5QAAAAABWv////tRAAAA"
"AFrv///8cQAAAAAJ7////YMAAAAAAAD///6UAAAAAAAAAA//tRAAAAAAAAAAAMcQAAAAAAAAAAAAAAAAAAAAAAAAAAAB////7aYAAAH//////9IAAf//////"
"/AAB2EIRXv//QAAAAAAJ//9gAAAAAAv//1AAAAAAf//+EAAAAAj///YAAAAAj///cAAAAAX///YAAAAADf//cAAAAAAv//0AAAAAAD//+gAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAE//+gAAAAAAT//6AAAAAABP//oAAAAAAE//+gAAAAAAT//6AAAAAAAAAAFqzv7JQAAAAAAAAAABj//////9YAAAAAAAAE7////////7EAAA"
"AAAG//+2MQI43//RAAAAAE//swAAAAAG7/wAAAAC7/kAAAAAAAAt/3AAAAn/kAAY39YP/ALv4QAAL/0QAt///3/8AG/2AAB/9AAL////7/wADvoAAM/QAE//"
"kin//AAK/QAA/5AAj/wAAM/8AAn/AAH/cAC/9wAAf/wACf8AAv9gAL/2AABf/AAL/QAB/4AAv/cAAH/8AB/6AAD/kACP/AAAz/wAn/YAAM/gAE//kin//Dr/"
"0AAAj/QAC////+////4wAAA//AAC3///f///0wAAAAr/gAAY39YP/aUAAAAAAv/4AAAAAAEAAAAAAAAAX/+yAAAAAAXBAAAAAAAH//+mIQJI3/sAAAAAAABe"
"////////5AAAAAAAAAKf//////kQAAAAAAAAAAJr3v22EAAAAAAAAAAH////IAAAAAAAAA3///+AAAAAAAAAT////+AAAAAAAACf////9AAAAAAAAe//3//6"
"AAAAAAAG//98//8QAAAAAAv//xb//2AAAAAAL//7Af//wAAAAACP//UAr//zAAAAAN//4ABP//gAAAAE//+QAA7//gAAAAr//zAACP//UAAAHv////////+g"
"AABv//////////EAAM//////////9wAC///////////8AAj//5AAAAAN//8wDv//QAAAAAj//5BP//4AAAAABP//4K//+QAAAAAA7//1AG/////+24QAAAAG"
"////////+xAAAG/////////7AAAG//////////MAAG///AABj///cAAG///AAADP//gAAG///AAADP//YAAG///AABf///IAAG/////////4AAAG////////"
"9gAAAG/////////mAAAG//////////YAAG///AABO///4QAG///AAAAf//8wAG///AAAAf//9QAG///AABO///9AAG//////////8QAG//////////cAAG//"
"///////4AAAG//////7bcgAAAAAAAnve/slRAAAAACv//////+cAAABe////////wAAAX/////////wAAC////xiASa/wAAK///5AAAAADkAAf//+wAAAAAA"
"AABf//9AAAAAAAAAB///8AAAAAAAAACf//0AAAAAAAAACf//0AAAAAAAAAB///8AAAAAAAAABf//9AAAAAAAAAAf//+wAAAAAAAAAK///5AAAAADkAAC////"
"xiASa/wAAAX/////////wAAABu////////wAAAACv//////+cAAAAAAnve/tpRAAAG/////tynIAAAAABv////////swAAAAb/////////9wAAAG////////"
"//+AAABv//wAEmz///9AAAb//8AAAAf///wAAG///AAAAAn///MABv//wAAAAB///3AAb//8AAAAAM//+gAG///AAAAACv//sABv//wAAAAAr//7AAb//8AA"
"AAAM//+gAG///AAAAAH///gABv//wAAAAJ///zAAb//8AAAAf///wAAG///AASbP///0AABv//////////gAAAb/////////9wAAAG////////+zAAAABv//"
"//7cpyAAAAAAb////////8AABv////////wAAG/////////AAAb////////8AABv//wAAAAAAAAG///AAAAAAAAAb//8AAAAAAAABv//wAAAAAAAAG//////"
"//9AAAb////////0AABv////////QAAG////////9AAAb//8AAAAAAAABv//wAAAAAAAAG///AAAAAAAAAb//8AAAAAAAABv////////8QAG/////////xAA"
"b/////////EABv////////8QAG/////////AAAb////////8AABv////////wAAG/////////AAAb//8AAAAAAAABv//wAAAAAAAAG///AAAAAAAAAb//8AA"
"AAAAAABv////////QAAG////////9AAAb////////0AABv////////QAAG///AAAAAAAAAb//8AAAAAAAABv//wAAAAAAAAG///AAAAAAAAAb//8AAAAAAAA"
"Bv//wAAAAAAAAG///AAAAAAAAAb//8AAAAAAAAAAAAJ63v7slRAAAAAAKv///////6EAAABe/////////zAAAF//////////8wAAL////XMQE3z/MAAK///6"
"EAAAAAKiAAH///wAAAAAAAAAAF///0AAAAAAAAAAB///8AAAAAAAAAAAn//9AAAE/////gAJ///QAABP////4AB///8AAAT////+AAX///QAAE/////gAB//"
"/7AAAAAf//4AAK///5AAAAH//+AAAv///8YhAU///gAABf//////////4AAABu/////////+AAAAAr///////+kwAAAAACe97+24UQAAAG///AAAAAb//9AA"
"Bv//wAAAAG///QAAb//8AAAABv//0AAG///AAAAAb//9AABv//wAAAAG///QAAb//8AAAABv//0AAG///AAAAAb//9AABv//wAAAAG///QAAb///////////"
"0AAG///////////9AABv///////////QAAb///////////0AAG///AAAAAb//9AABv//wAAAAG///QAAb//8AAAABv//0AAG///AAAAAb//9AABv//wAAAAG"
"///QAAb//8AAAABv//0AAG///AAAAAb//9AABv//wAAAAG///QAAb//8AABv//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv"
"//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wA"
"AABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAABv//wAAAB///wAAACf//sAAAHf//kAATv///UA"
"n////9AAn////0AAn///5AAAn+2mEAAAAG///AAAAD7//9IABv//wAAAPv//0gAAb//8AABO///RAAAG///AAE7//8EAAABv//wAT///wQAAAAb//8Bf///B"
"AAAAAG///F///7EAAAAABv//7///sAAAAAAAb/////+gAAAAAAAG/////+EAAAAAAABv/////7EAAAAAAAb//////7EAAAAAAG///b///8EAAAAABv//wb//"
"/8EAAAAAb//8AK///8EAAAAG///AAK///8EAAABv//wAAK///9EAAAb//8AAAJ///9IAAG///AAAAJ///9IABv//wAAAAI///9IAb//8AAAAAAAAb//8AAAA"
"AAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAA"
"AAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb//8AAAAAAAAb/////////EAb/////////EAb/////////EAb/////////EAb///9wAAAACf///0AABv"
"///+AAAAAf////QAAG////9QAAAI////9AAAb////8AAAA7////0AABv////9AAAb/////QAAG///f/6AADP/9//9AAAb//53/8gBP/8v//0AABv//h//4AL"
"//W///QAAG//+B7/4S//0L//9AAAb//4Cf/3n/9wv//0AABv//gC//3v/hC///QAAG//+AC////5AL//9AAAb//4AE////IAv//0AABv//gADf//oAC///QA"
"AG//+AAG//9AAL//9AAAb//4AADv/AAAv//0AABv//gAAAAAAAC///QAAG//+AAAAAAAAL//9AAAb//4AAAAAAAAv//0AABv//gAAAAAAAC///QAAG///7AA"
"AAL//9AABv///0AAAC///QAAb////AAAAv//0AAG////9QAAL//9AABv////0AAC///QAAb/////YAAv//0AAG///f/+EAL//9AABv//jP/4AC///QAAb//4"
"T//hAv//0AAG//+Ar/+QL//9AABv//gD//8i///QAAb//4AJ//ov//0AAG//+AAu//X//9AABv//gACP/9///QAAb//4AAHv////0AAG//+AAAf////9AABv"
"//gAAA3////QAAb//4AAAG////0AAG//+AAAAM///9AABv//gAAABP///QAAAAAFnO/tuDAAAAAAAAXf//////swAAAAAJ/////////2AAAACP//////////"
"UAAAT///+DEUr///4QAAv///QAAAB///+AAB///5AAAAAM///QAF///zAAAAAG///yAH///gAAAAAC///0AJ///QAAAAAB///1AJ///QAAAAAB///1AH///g"
"AAAAAC///0AF///zAAAAAG///yAB///5AAAAAM///QAAv///QAAAB///+AAAT///+DATr///4QAACP//////////UAAAAJ/////////2AAAAAAXf//////ww"
"AAAAAAAFnO/tuDAAAAAAb//////slAAAAAb////////8IAAAb/////////4gAAb/////////+wAAb//8AAFe///xAAb//8AAAF///0AAb//8AAAB///1AAb/"
"/8AAAF///0AAb//8AAFe///xAAb/////////+wAAb/////////4gAAb////////8IAAAb//////slAAAAAb//8AAAAAAAAAAb//8AAAAAAAAAAb//8AAAAAA"
"AAAAb//8AAAAAAAAAAb//8AAAAAAAAAAb//8AAAAAAAAAAb//8AAAAAAAAAAAAAEnO/tyEAAAAAAAAXf//////xAAAAAAI/////////3AAAACP//////////"
"UAAAP///+DEUr///4QAAv///QAAAB///+AAB///5AAAAAM///QAF///zAAAAAG///yAH///gAAAAAC///0AJ///QAAAAAB///1AJ///QAAAAAB///1AH///g"
"AAAAAC///0AF///zAAAAAG///yAC///4AAAAAM///QAAv///QAAAB///9wAAT///+DATr///0QAACP//////////QAAAAJ/////////kAAAAAAXf//////og"
"AAAAAAAEjN///+IAAAAAAAAAAAA+//wQAAAAAAAAAAAF//+wAAAAAAAAAAAAf//4AAAAAAAAAAAACf//YAAAb/////7bgwAAAABv////////kAAAAG//////"
"///4AAAAb/////////8QAABv//wAE7///0AAAG///AAAH///YAAAb//8AAAO//9AAABv//wAAB///yAAAG///AATv//6AAAAb////////9IAAABv///////o"
"EAAAAG///////+gAAAAAb////////6AAAABv//wAOv//9gAAAG///AAAr//+EAAAb//8AAAe//+AAABv//wAAAj///IAAG///AAAAe//+gAAb//8AAAAb///"
"MABv//wAAAAN//+wAAAEnO/+ynQAAAACz///////wAAAHf///////8AAAH/////////AAADP//tBAUjfwAAA7//gAAAABZAAAO//0AAAAAAAAADP//kgAAAA"
"AAAAb////ahRAAAAAAr//////8UAAAAAbf//////oAAAAAA3vf////gAAAAAAAAW3//+AAAAAAAAAC///xAAphAAAAAf//8QAM/qYxAUz//+AADP////////"
"+QAAz////////+IAAH7///////0wAAAAN6zv/slQAADf///////////t///////////+3///////////7f///////////gAAAB///zAAAAAAAAH///MAAAAA"
"AAAf//8wAAAAAAAB///zAAAAAAAAH///MAAAAAAAAf//8wAAAAAAAB///zAAAAAAAAH///MAAAAAAAAf//8wAAAAAAAB///zAAAAAAAAH///MAAAAAAAAf//"
"8wAAAAAAAB///zAAAAAAAAH///MAAAAAAAAf//8wAAAAAAAB///zAAAAAG///AAAAB///zAABv//wAAAAf//8wAAb//8AAAAH///MAAG///AAAAB///zAABv"
"//wAAAAf//8wAAb//8AAAAH///MAAG///AAAAB///zAABv//wAAAAf//8wAAb//8AAAAH///MAAG///AAAAB///zAABv//wAAAAf//8wAAb//9AAAAH///IA"
"AF///QAAAC///yAABP//8QAABP//8AAAH///YAAAr//8AAAAz//+YQKP//+AAAAF/////////+EAAAAJ////////9QAAAAAH///////kAAAAAAABe97+2mAA"
"AACv//kAAAAAAO//9U///gAAAAAF///gDv//UAAAAAr//5AI//+wAAAAH///MAL///EAAABv//wAAM//9wAAAM//9wAAb//8AAAC///xAAAe//8wAAf//6AA"
"AAr//4AADf//UAAABP//0AA///4AAAAA3//0AJ//+AAAAACP//oA7//zAAAAAC///hX//8AAAAAAC///av//YAAAAAAG///P//8QAAAAAAHv////+gAAAAAA"
"AJ/////0AAAAAAAAT////+AAAAAAAAAN////gAAAAAAAAAf///8gAAAAH///AAAAP///IAAAL//9AM//9AAAB///9QAABf//oAn//3AAAK///5AAAJ//9gBf"
"//sAAA7///wAAA3//zAB///gAAP////xAAH//+AADf//MABv/6//UABf//oAAJ//9wAK//P/+AAJ//9wAAX//6AA7/wO/8AAz//zAAAv//4AL/+Ar/8QH//+"
"AAAA3//zBv/0B//0Bf//sAAACf//YJ//ED//gI//9wAAAG//+g3/wADv+wz//0AAAAL//+L/+QAL//H///AAAAAN//+P/1AAf/+P//wAAAAAr//+//EAA//+"
"//+AAAAABv////0AAA7////0AAAAAC////+QAAC/////EAAAAADv///1AAAH////wAAAAAAK////IAAAT///+AAAAAAAf///0AAAAP///1AAAAz//6AAAAAu"
"//9gA///9QAAAM//+wAAf//+IAAH///hAAAL//+wAD///1AAAALv//cB3//5AAAAAG///yn//9EAAAAACv//3///QAAAAAAB7/////gAAAAAAABP////wAAA"
"AAAAAAn///8wAAAAAAAAHf///3AAAAAAAACf////8gAAAAAABP/////8AAAAAAAd//+e//+AAAAAAK///AT///MAAAAF///zAJ///RAAAC7//3AAHf//kAAA"
"v//8AAAD///0AAb//+IAAACP//4QLv//YAAAAAz//6Ad///AAAAACP//8wT///cAAAA///+AAJ///iAAAM///QAAHf//sAAI///zAAAE///2AD///4AAAACf"
"//4gz//8AAAAAB3//7f///MAAAAABP//////gAAAAAAAn/////wAAAAAAAAd////8wAAAAAAAAT///9wAAAAAAAAAJ///QAAAAAAAAAAj//8AAAAAAAAAACP"
"//wAAAAAAAAAAI///AAAAAAAAAAAj//8AAAAAAAAAACP//wAAAAAAAAAAI///AAAAAAAAAAAj//8AAAAAAAAAACP//wAAAAABv//////////sAb/////////"
"/7AG//////////+wBv//////////YAAAAAAABP//+AAAAAAAAC7//6AAAAAAAAHf//wQAAAAAAAL///SAAAAAAAAn//+MAAAAAAAB///9QAAAAAAAF///3AA"
"AAAAAAPv//kAAAAAAAAt//+wAAAAAAABz//9EAAAAAAACv//4gAAAAAAAI///0AAAAAAAAb///////////EL///////////xC///////////8Qv/////////"
"//EAn////9AACf////0AAJ/////QAAn//xAAAACf//EAAAAJ//8QAAAAn//xAAAACf//EAAAAJ//8QAAAAn//xAAAACf//EAAAAJ//8QAAAAn//xAAAACf//"
"EAAAAJ//8QAAAAn//xAAAACf//EAAAAJ//8QAAAAn//xAAAACf//EAAAAJ//8QAAAAn//xAAAACf////0AAJ/////QAAn////9AA3/MAAAAI/3AAAAA//AAA"
"AADv8gAAAAn/YAAAAE/7AAAAAO/xAAAACv9gAAAAX/oAAAAB/+EAAAAL/1AAAABv+QAAAAL/4AAAAAz/QAAAAH/4AAAAAv/QAAAADf8wAAAAj/gAAAAD/8AA"
"AAAO/yAAAACf9wAAAAT/sAAAAA7/EAH/////YAAf////9gAB/////2AAAABP//YAAAAE//9gAAAAT//2AAAABP//YAAAAE//9gAAAAT//2AAAABP//YAAAAE"
"//9gAAAAT//2AAAABP//YAAAAE//9gAAAAT//2AAAABP//YAAAAE//9gAAAAT//2AAAABP//YAAAAE//9gAAAAT//2AAAABP//YAAf////9gAB/////2AAH/"
"////YAAAAAAABv/8EAAAAAAAAAAF///7AAAAAAAAAAT////6AAAAAAAAA+//3//4AAAAAAAC3/+RTv/3AAAAAAHf/2AALP/2AAAAAc/9MAAACf/0AAAAv/sQ"
"AAAABe/jAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD/////////"
"//////////////////8E7/gAAAAAAE7/UAAAAAAE7+IAAAAAAE78EAAAAAAD75AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAN63v/slAAAAAf/"
"//////sQAAB////////7AAAGtjIQFd//9AAAAAAAAAX//4AAABat7/////oAAE7///////+gAC/////////6AAj//9QQBP//oAC///QAAG//+gAL//9AAAz/"
"/6AAn//8MTv///oAA//////5//+gAAb////4T//6AAADrv6kBP//oAAAr//0AAAAAAAAAK//9AAAAAAAAACv//QAAAAAAAAAr//0AAAAAAAAAK//9AAAAAAA"
"AACv//QAAAAAAAAAr//0BK79kgAAAK//9H////9QAACv//n/////9AAAr///swO///0AAK///QAADf//QACv//cAAAj//4AAr//1AAAF//+wAK//9AAABP//"
"sACv//UAAAX//7AAr//3AAAI//+AAK///QAADf//QACv//+zAr///QAAr//5//////QAAK//9H////9QAACv//QErv2SAAAAAAKL7+2mEAAAGv/////7AAAd"
"//////+wAAv//+cgI3kABP//8wAAAAAAj//6AAAAAAAL//9gAAAAAADP//UAAAAAAAv//2AAAAAAAI//+gAAAAAABP//8wAAAAAAC///5yATiQAAHf//////"
"sAAAGv/////7AAAAA4vv7aYQAAAAAAAAAE//+gAAAAAAAABP//oAAAAAAAAAT//6AAAAAAAAAE//+gAAAAAAAABP//oAAAAAAAAAT//6AAAAKd/qQE//+gAA"
"Be////dP//oAAD//////n//6AADP//swK///+gAE///hAADf//oACP//kAAAf//6AAr//2AAAF//+gAL//9QAABP//oACv//YAAAX//6AAj//5AAAH//+gAE"
"///hAADf//oAAM//+zAr///6AAA//////5//+gAABe////dP//oAAAAp3+tAT//6AAAAA5zv7JMAAAAAG//////6EAAALf///////BAAC///sxKv//kABP//"
"wAAAz//xAI//9gAAB///YAv/////////+ADP/////////5AL//////////oAj//1AAAAAAAABP//sAAAAAAAAAv//7QQEkesAAAt////////4AAAK///////"
"/gAAAAOM7+3LhRAAAAAXzv//YAAd////9gAJ/////2AA3//1AAAAD//9AAAAAP//0AAAf///////F///////8X///////xAA///QAAAAD//9AAAAAP//0AAA"
"AA///QAAAAD//9AAAAAP//0AAAAA///QAAAAD//9AAAAAP//0AAAAA///QAAAAD//9AAAAAP//0AAAAAACnf6kBP//oAAATv///3T//6AAA//////5//+gAA"
"z//8MCv///oABP//4QAB7//6AAj//5AAAI//+gAK//9wAABf//oAC///UAAAT//6AAr//2AAAF//+gAI//+AAACP//oABP//4QAA7//6AADP//swK///+gAA"
"P/////+f//oAAATv///3T//6AAAAKd/rQF//+QAAAAAAAACf//YAAAAAAAAC7//yAAALlSECbv//kAAADf///////BAAAA3//////5EAAAACas7+23IAAAAA"
"r//0AAAAAAAAAK//9AAAAAAAAACv//QAAAAAAAAAr//0AAAAAAAAAK//9AAAAAAAAACv//QAAAAAAAAAr//0A639owAAAK//9G////9gAACv//n/////8gAA"
"r///swTv//cAAK///hAAb//6AACv//gAAE//+wAAr//1AAA///sAAK//9AAAP//7AACv//QAAD//+wAAr//0AAA///sAAK//9AAAP//7AACv//QAAD//+wAA"
"r//0AAA///sAAK//9AAAP//7AACv//QAAD//+wAAr//0AACv//QAAK//9AAAr//0AAAAAAAAAAAAAAAAr//0AACv//QAAK//9AAAr//0AACv//QAAK//9AAA"
"r//0AACv//QAAK//9AAAr//0AACv//QAAK//9AAAr//0AACv//QAAK//9AAACv//QAAAr//0AAAK//9AAACv//QAAAAAAAAAAAAAAAAACv//QAAAr//0AAAK"
"//9AAACv//QAAAr//0AAAK//9AAACv//QAAAr//0AAAK//9AAACv//QAAAr//0AAAK//9AAACv//QAAAr//0AAAK//9AAACv//MAAAz//yAAFv//0ADv///2"
"AA7///oAAO/+tQAAAACv//QAAAAAAAAAr//0AAAAAAAAAK//9AAAAAAAAACv//QAAAAAAAAAr//0AAAAAAAAAK//9AAAAAAAAACv//QAAJ///SAAr//0AAr/"
"/9IAAK//9ACv//wQAACv//QK//+xAAAAr//0v//6AAAAAK///f//kAAAAACv////+AAAAAAAr/////oAAAAAAK//////oAAAAACv//bf//oAAAAAr//0Lv//"
"oAAAAK//9APv//oAAACv//QAPv//oAAAr//0AATv//oAAK//9AAAT///oACv//QAAK//9AAAr//0AACv//QAAK//9AAAr//0AACv//QAAK//9AAAr//0AACv"
"//QAAK//9AAAr//0AACv//QAAK//9AAAr//0AACv//QAAK//9AAAr//0AACv//QAAK//9AAAr//0AACv//QFvutAACjf61AAAAr//0j///9wTv///4AAAK//"
"+f////9u/////0AACv//+iGP///4Ea//+gAAr//9AAD///sAAv//0AAK//9wAA3//1AAD//+AACv//UAAM//8wAA7//wAAr//0AADP//IAAO//8AAK//9AAA"
"z//yAADv//AACv//QAAM//8gAA7//wAAr//0AADP//IAAO//8AAK//9AAAz//yAADv//AACv//QAAM//8gAA7//wAAr//0AADP//IAAO//8AAK//9AAAz//y"
"AADv//AAAK//9AOt/aMAAACv//Rv////YAAAr//5//////IAAK///7ME7//3AACv//4QAG//+gAAr//4AABP//sAAK//9QAAP//7AACv//QAAD//+wAAr//0"
"AAA///sAAK//9AAAP//7AACv//QAAD//+wAAr//0AAA///sAAK//9AAAP//7AACv//QAAD//+wAAr//0AAA///sAAAAEnO/tpQAAAAAr//////1AAAAt////"
"////QAAL///DAp///hAE///hAAC///cAj//4AAAF///AC///UAAAL//+AM//9QAAAf//8Av//1AAAC///gCP//gAAAX//8AE///hAAC///cADP//wwKf//4Q"
"AC7///////9AAAAr//////1AAAAABJzv7aUAAAAAr//0BK79kgAAAK//9H////9QAACv//n/////9AAAr///swO///0AAK///QAADf//QACv//cAAAj//4AA"
"r//1AAAF//+wAK//9AAABP//sACv//UAAAX//7AAr//3AAAI//+AAK///QAADf//QACv//+zAr///QAAr//5//////QAAK//9H////9QAACv//QErv2SAAAA"
"r//0AAAAAAAAAK//9AAAAAAAAACv//QAAAAAAAAAr//0AAAAAAAAAK//9AAAAAAAAACv//QAAAAAAAAAACnf6kBP//oAAAXv///3T//6AAA//////5//+gAA"
"3//7MCv///oABP//4QAA3//6AAj//5AAAH//+gAK//9gAABf//oAC///UAAAT//6AAr//2AAAF//+gAI//+QAAB///oABP//4QAA3//6AADP//swK///+gAA"
"P/////+f//oAAAXv///3T//6AAAAKd/rQE//+gAAAAAAAABP//oAAAAAAAAAT//6AAAAAAAAAE//+gAAAAAAAABP//oAAAAAAAAAT//6AAAAAAAAAE//+gAA"
"r//0BL77AK//9I//+wCv//n///sAr//////7AK///9URWACv//4gAAAAr//5AAAAAK//9QAAAACv//QAAAAAr//0AAAAAK//9AAAAACv//QAAAAAr//0AAAA"
"AK//9AAAAACv//QAAAAAAnvv/cpzAAAF///////1AALv//////9QAG//9RATWMUACP/9AAAAAAAAf//9lkIAAAAD//////6TAAAH///////2AAADnv/////h"
"AAAAAUaO//9AAAAAAABv//UATIUyATz//zAF////////wABf///////CAAA2rN7+2lAAAAA///sAAAAD//+wAAAAP//7AAAAA///sAAAAD//+wAACf//////"
"+5///////7n///////sAP//7AAAAA///sAAAAD//+wAAAAP//7AAAAA///sAAAAD//+wAAAAP//7AAAAA///sAAAAB///0AAAADP////9QAE/////1AAA63/"
"//UAz//yAABf//kAAM//8gAAX//5AADP//IAAF//+QAAz//xAABf//kAAM//8QAAX//5AADP//EAAF//+QAAz//xAABf//kAAM//8QAAX//5AADP//EAAG//"
"+QAAz//yAACf//kAAL//9QAB7//5AACP//0wPP//+QAAL/////+f//kAAAb////1X//5AAAASu/ZMF//+QBv//cAAABP//oe//0AAACf//QJ//9AAAHv/9AD"
"//+QAAX//3AAz//gAAv//xAAb//1AB//+QAAHv/7AH//8wAACf//EM//wAAAA///c///YAAAAM//yP/+EAAAAG///v/5AAAAAA7////zAAAAAAn////AAAAA"
"AAL///9gAAAAAAC///4QAAAN//0AAE//8gAA7/+wCf//IAB///UABP//cAX//2AAv//5AAf//zAB//+QAO///QAL//4AAM//0AT///8gDv/6AACP//IH/73/"
"YE//9gAAT//1C/95/5B///IAAA//+Q7/Nf/Qv//QAAAL//0//gL/8v//kAAAB///n/sA3/n//1AAAAP////3AJ////8QAAAA7///8wBf///8AAAAAK///+AA"
"L///+AAAAABv//+wAA3///QAAAAAL///cAAJ///gAAAd//9AAAP//9ED///RAB3//0AAb//6AJ//9wAACv//Vf//sAAAAd//7v/9EAAAAD/////zAAAAAAb/"
"//9wAAAAAAHv//8QAAAAAAr///+wAAAAAG/////4AAAAA///zP//QAAAHf/+Iu//4QAAr//2AF//+wAH//+gAAr//4A///0QAAHf//R///cAAABf//ge//0A"
"AACv//MJ//9AAAHv/8AC//+gAAX//2AAr//xAAr//hAAT//3AB//+QAADP/9AG//8wAABv//QL//0AAAAO//of//cAAAAI//+P//EAAAAB/////6AAAAAAr/"
"///0AAAAAAP////QAAAAAADP//+AAAAAAABf//8gAAAAAAAO//sAAAAAAAAv//UAAAAAAAPP/9AAAAAAP////1AAAAAAP///+QAAAAAAP//bQAAAAAAG////"
"////4Ab////////gBv///////+AAAAAAPv//wAAAAALv//0gAAAALf//0gAAAALf//4gAAAAHf//4wAAAAHP//5AAAAAHP//9AAAAAC///9QAAAACf//9gAA"
"AAAL////////4Av////////gC////////+AAAAAAAozv/3AAAAAAAD7///9wAAAAAADP////cAAAAAAB///lEAAAAAAAA///kAAAAAAAAAT//3AAAAAAAAAE"
"//9gAAAAAAAABP//YAAAAAAAAAT//2AAAAAAAAAF//9gAAAAAAAACv//QAAAAAAAAn///hAAAAAACP////UAAAAAAAj///5QAAAAAAAI////+AAAAAAAAAFv"
"//8gAAAAAAAACP//UAAAAAAAAAX//2AAAAAAAAAE//9gAAAAAAAABP//YAAAAAAAAAT//2AAAAAAAAAD//+QAAAAAAAAAv//5BAAAAAAAADP////cAAAAAAA"
"Pv///3AAAAAAAAKM7/9wAAAH/6AAAAf/oAAAB/+gAAAH/6AAAAf/oAAAB/+gAAAH/6AAAAf/oAAAB/+gAAAH/6AAAAf/oAAAB/+gAAAH/6AAAAf/oAAAB/+g"
"AAAH/6AAAAf/oAAAB/+gAAAH/6AAAAf/oAAAB/+gAAAH/6AAAAf/oAAAB/+gAAAH/6AAAAf/oAAAB/+gAAAH/6AAAAj//sgQAAAAAAAI////4gAAAAAACP//"
"//oAAAAAAAABb///EAAAAAAAAAr//yAAAAAAAAAI//8wAAAAAAAAB///MAAAAAAAAAf//zAAAAAAAAAH//8wAAAAAAAAB///QAAAAAAAAAX//5AAAAAAAAAC"
"///3EAAAAAAAAG////9wAAAAAAAG////cAAAAAAAn////3AAAAAAA///5hAAAAAAAAb//3AAAAAAAAAH//9AAAAAAAAAB///MAAAAAAAAAf//zAAAAAAAAAH"
"//8wAAAAAAAACv//IAAAAAAAAV7//xAAAAAACP////sAAAAAAAj////iAAAAAAAI//7IEAAAAAAAAAAAAAAAAAAAEAAAAGvuyDAAAACHAAAE3////8chJt+A"
"AAD///////////cAAA/4MRSe////+RAAAMIAAAAWvf2TAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAf//0AAAAB///QAAAAH//9AAAAAf//0AAAAB///QAAAAAAAAAAAAAAAAAAAAAAf/8wAAAACf/1AAAAAK//cAAAAAz/+QAAAADv/7"
"AAAAAf//wAAAAB///QAAAAH//9AAAAAf//0AAAAB///QAAAAH//9AAAAAf//0AAAAB///QAAAABL7rQAAAAG////UAAAL/ohr+EAAH/QAA32AACPsAAK+AAA"
"f9AADfYAAC/5EZ/hAAAH////YAAAAEvutAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAC///AAAAv//wAAAL//8AAAC///AAAAv//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"X//5AAAAAABf//kAAAAAAF//+QAAAAAAX//5AAAAAABf//kAAAAAAAAAAAAAAAAAAAAAAAAAAABf//kAAAAAAH//+AAAAAAB3//1AAAAAAv//9EAAAAAn///"
"QAAAAAn///YAAAAAb///cAAAAADf//gAAAAAAP//4QAAAAAA///gAAAAAADf//kgI3tgAG///////2AACP//////YAAAOc7///9gAAAAAAA//5AAAAAAAAAA"
"AM/5AAAAAAAAAAAI/5AAAAAAAAAAAD/6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB////yAAAAAAAAAN////gAAAAAAAAE/////gAAAAAAAAn///"
"//QAAAAAAAHv/9//+gAAAAAABv//fP//EAAAAAAL//8W//9gAAAAAC//+wH//8AAAAAAj//1AK//8wAAAADf/+AAT//4AAAABP//kAAO//4AAAAK//8wAAj/"
"/1AAAB7/////////oAAAb//////////xAADP//////////cAAv///////////AAI//+QAAAADf//MA7//0AAAAAI//+QT//+AAAAAAT//+Cv//kAAAAAAO//"
"9QAAAAAD//gAAAAAAAAAz/kAAAAAAAAAj/kAAAAAAAAAP/kAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABv////////wAAG/////////AAAb////////8AABv//"
"//////wAAG///AAAAAAAAAb//8AAAAAAAABv//wAAAAAAAAG///AAAAAAAAAb////////0AABv////////QAAG////////9AAAb////////0AABv//wAAAAA"
"AAAG///AAAAAAAAAb//8AAAAAAAABv//wAAAAAAAAG/////////xAAb/////////EABv////////8QAG/////////xAAAAz/0QAAf/0gAAL/0gAADP0gAAAA"
"AAAAAAAAAAAAb//8AABv//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv//wAAG///AAAb//8AABv"
"//wAAG///AAAb//8AABv//wAAAAABN6BAO4AAAAAAAAB7//TT8AAAAAAAABvoZ//9wAAAAAAAAj2AF3pAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAG//"
"/7AAAAL//9AABv///0AAAC///QAAb////AAAAv//0AAG////9QAAL//9AABv////0AAC///QAAb/////YAAv//0AAG///f/+EAL//9AABv//jP/4AC///QAA"
"b//4T//hAv//0AAG//+Ar/+QL//9AABv//gD//8i///QAAb//4AJ//ov//0AAG//+AAu//X//9AABv//gACP/9///QAAb//4AAHv////0AAG//+AAAf////9"
"AABv//gAAA3////QAAb//4AAAG////0AAG//+AAAAM///9AABv//gAAABP///QAAAAAAAALv+QAAAAAAAAAAAAv/oAAAAAAAAAAAAH/6AAAAAAAAAAAAAu+w"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFnO/tuDAAAAAAAAXf//////swAAAAAJ/////////2AAAACP//////////UAAAT///+DEUr///4QAA"
"v///QAAAB///+AAB///5AAAAAM///QAF///zAAAAAG///yAH///gAAAAAC///0AJ///QAAAAAB///1AJ///QAAAAAB///1AH///gAAAAAC///0AF///zAAAA"
"AG///yAB///5AAAAAM///QAAv///QAAAB///+AAAT///+DATr///4QAACP//////////UAAAAJ/////////2AAAAAAXf//////wwAAAAAAAFnO/tuDAAAAAA"
"AAAAAAn/4wAAAAAAAAAABP/jAAAAAAAAAAAB7+MAAAAAAAAAAACv4wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAb//8AAAAH///MAAG///AAAAB///z"
"AABv//wAAAAf//8wAAb//8AAAAH///MAAG///AAAAB///zAABv//wAAAAf//8wAAb//8AAAAH///MAAG///AAAAB///zAABv//wAAAAf//8wAAb//8AAAAH/"
"//MAAG///AAAAB///zAABv//0AAAAf//8gAAX//9AAAAL///IAAE///xAAAE///wAAAf//9gAACv//wAAADP//5hAo///4AAAAX/////////4QAAAAn/////"
"///1AAAAAAf//////+QAAAAAAAF73v7aYAAAAAAAAA7/QI/6AAAAAAAAAO/0CP+gAAAAAAAADv9Aj/oAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAABv//wAAAAf//8wAAb//8AAAAH///MAAG///AAAAB///zAABv//wAAAAf//8wAAb//8AAAAH///MAAG///AAAAB///zAABv//wAAAAf//8wAAb/"
"/8AAAAH///MAAG///AAAAB///zAABv//wAAAAf//8wAAb//8AAAAH///MAAG///QAAAB///yAABf//0AAAAv//8gAAT///EAAAT///AAAB///2AAAK///AAA"
"AM///mECj///gAAABf/////////hAAAACf////////UAAAAAB///////5AAAAAAAAXve/tpgAAAAAAAAAAAe/7AAAAAAAAAL/7AAAAAAAAAI/7AAAAAAAAAF"
"/7AAAAAAAAAC76AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA3re/+yUAAAAB///////+xAAAH////////sAAAa2MhAV3//0AAAAAAAABf//gAAAFq3v////+g"
"AATv///////6AAL/////////oACP//1BAE//+gAL//9AAAb//6AAv//0AADP//oACf//wxO///+gAD//////n//6AABv////hP//oAAAOu/qQE//+gAAAAAA"
"AAn/4wAAAAAAAAX/4wAAAAAAAALv4wAAAAAAAAHf4wAAAAAAAACv4wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA5zv7JMAAAAAG//////6EAAALf///////B"
"AAC///sxKv//kABP//wAAAz//xAI//9gAAB///YAv/////////+ADP/////////5AL//////////oAj//1AAAAAAAABP//sAAAAAAAAAv//7QQEkesAAAt//"
"//////4AAAK////////gAAAAOM7+3LhRAAAAAG//UAAAP/9QAAAd/1AAAAv/UAAACP9QAAAAAAAAAAAAAAAAAAr//0AAAK//9AAACv//QAAAr//0AAAK//9A"
"AACv//QAAAr//0AAAK//9AAACv//QAAAr//0AAAK//9AAACv//QAAAr//0AAAK//9AAACv//QAAAAAA85wAM4QAAAAAAz/9wDvAAAAAAA/0r9k/AAAAAAAX4"
"Ac//cAAAAAAG5wAb+gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK//9AOt/aMAAACv//Rv////YAAAr//5//////IAAK///7ME7//3AACv//4QAG//+gAAr//4"
"AABP//sAAK//9QAAP//7AACv//QAAD//+wAAr//0AAA///sAAK//9AAAP//7AACv//QAAD//+wAAr//0AAA///sAAK//9AAAP//7AACv//QAAD//+wAAr//0"
"AAA///sAAAAAAAAJ/+MAAAAAAAAG/+MAAAAAAAAD7+MAAAAAAAAB3+MAAAAAAAAAr+MAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAASc7+2lAAAAACv//////U"
"AAAC3///////9AAAv//8MCn//+EAT//+EAAL//9wCP//gAAAX//8AL//9QAAAv//4Az//1AAAB///wC///UAAAL//+AI//+AAABf//wAT//+EAAL//9wAM//"
"/DAp///hAALv///////0AAACv//////UAAAAAEnO/tpQAAAAAAAAAAT/+AAAAAAAAAAe/4AAAAAAAAAAv/gAAAAAAAAACP+AAAAAAAAAAF/3AAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAM//8gAAX//5AADP//IAAF//+QAAz//yAABf//kAAM//8QAAX//5AADP//EAAF//+QAAz//xAABf//kAAM//8QAAX//5AADP//EA"
"AF//+QAAz//xAABv//kAAM//8gAAn//5AAC///UAAe//+QAAj//9MDz///kAAC//////n//5AAAG////9V//+QAAAErv2TBf//kAAAAG/8AP/zAAAAAABv/A"
"D/8wAAAAAAb/wA//MAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADP//IAAF//+QAAz//yAABf//kAAM//8gAAX//5AADP//EA"
"AF//+QAAz//xAABf//kAAM//8QAAX//5AADP//EAAF//+QAAz//xAABf//kAAM//8QAAb//5AADP//IAAJ//+QAAv//1AAHv//kAAI///TA8///5AAAv////"
"/5//+QAABv////Vf//kAAABK79kwX//5AAAAT///sAAAAABP//+wAAAAAE///7AAAAAAT///sAAAAABP//+wAAAAAE///7AAAAAAT///sAAAAABP//+wAAAA"
"AE///7AAAAAAP///sAAAAAAv//+gAAAAAB///4AAAAAADv//YAAAAAAM//9QAAAAAAr//zAAAAAACf//EAAAAAAH//4AAAAAAAAAAAAAAAAAAAAAAAAAAABP"
"//+wAAAAAE///7AAAAAAT///sAAAAABP//+wAAAAAE///7AAAAAAT///sAAAAAz/8wB//3AAAAz/8wB//3AAAAz/8wB//3AAAAz/8wB//3AAAAz/8wB//3AA"
"AAz/8wB//3AAAAz/8wB//3AAAAz/8wB//3AAAAz/8wB//3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAL/+AACf/xAAAAAAAAAA7/sAAN/8AAAAAAAAAAT/9wAC//gAAAAAAAAACP/zAAb/9AAAAAAAAAAM/+AACv/gAAAAAAAAAB//oAAO/7AAAAAADP////"
"/////////zAAAM//////////////MAAAz/////////////8wAADP/////////////zAAAAAAP/+AAC//kAAAAAAAAAB//0AAX/9QAAAAAAAAAK//EACf/yAA"
"AAAAAAAA7/wAAM/+AAAAAAAAAAL/+QAB//oAAAAAAK//////////////QAAAr/////////////9AAACv/////////////0AAAK//////////////QAAAAAA/"
"/4AAL/+AAAAAAAAAAH//QABv/0AAAAAAAAAAv/4AAK//EAAAAAAAAADv+wAA3/sAAAAAAAAABP/3AAP/9wAAAAAAAAAI//MABv/zAAAAAAAAAAAAAH/zAAAA"
"AAAAAAAAAH/zAAAAAAAAAAAAAH/zAAAAAAAAAAAAAH/zAAAAAAAAAAAWrO/+uEAAAAAAABn///////6SAAAAAc/////////9AAAACf/////////9AAAAH///"
"1I/0JZ79AAAAT///IH/zAABaAAAAX///AH/zAAAAAAAAT///UH/zAAAAAAAAH///+r/zAAAAAAAACv//////yVEAAAAAAt////////6BAAAAABr////////9"
"EAAAAAAnvv//////kAAAAAAAAI/73///8QAAAAAAAH/zB///9AAAAAAAAH/zAP//9QAASjAAAH/zAf//9AAAX/2FIH/0O///8QAAX///////////oAAAX///"
"///////9EAAABb////////+hAAAAAAFpzv/+ynIAAAAAAAAAAI/zAAAAAAAAAAAAAH/zAAAAAAAAAAAAAH/zAAAAAAAAAAAAAH/zAAAAAAAAAAAAAH/zAAAA"
"AAAAAErf7HEAAAAAAG//UAAAAAAK/////jAAAAAB7/oAAAAAAJ//////4gAAAAn/4gAAAAAD//9hPf/5AAAAT/9wAAAAAAn/+wAE//8AAADP/AAAAAAADP/2"
"AADv/zAAB//zAAAAAAAN//QAAN//UAAu/5AAAAAAAA3/9AAA3/9QAL/+EAAAAAAADP/2AADv/zAF//UAAAAAAAAI//sABP//AB3/sAAAAAAAAAP//2E9//kA"
"n/8gAAAAAAAAAJ//////4gP/9wAXzv6lAAAACv////4wDP/QA9////+xAAAASt/scQBv/0Ae//////oAAAAAAAAAAe/6AJ//0wb//0AAAAAAAAAK/+EA7/9Q"
"AK//oAAAAAAAAE//YAP//wAAX//QAAAAAAAB3/wABP/+AABP/+AAAAAAAAj/8wAE//4AAE//4AAAAAAAL/+AAAP//wAAX//QAAAAAAC//RAAAO//UACv/5AA"
"AAAABv/0AAAAn//TBv//QAAAAAAe/6AAAAAe//////oAAAAAAJ/+IAAAAAPf////sQAAAAAE//cAAAAAABfO/qUAAAAAAAAEne/tuFIAAAAAAAAAAALP////"
"//8AAAAAAAAAAC7///////8AAAAAAAAAAL////////8AAAAAAAAAAf///3ECWv8AAAAAAAAAA///+wAAACsAAAAAAAAAA////AAAAAAAAAAAAAAAAO///1AA"
"AAAAAAAAAAAAAH///+MAAAAAAAAAAAAAAE////4gAAAAAAAAAAAACP/////SAAAC///wAAAAn//////9EAAD///QAAAI///97///wQAG//+wAAAv///RPv//"
"/BAL//9wAACP//9ABP///7Ev//8wAADP//4AAF////u///0AAADv//wAAAb///////UAAADv//4AAAB//////8AAAADP//9QAAAJ/////iAAAACP///iAAAA"
"z///+AAAAAAv///+cgFb/////0AAAAAH/////////////+MAAAAAj/////////////4gAAAABN///////5Tv///RAAAAAASc7/7JUQBP///7AAAM//MAAAz/"
"8wAADP/zAAAM//MAAAz/8wAADP/zAAAM//MAAAz/8wAADP/zAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABv//gAAAAAAe//4QAAAAAI//+AAAAAAC///yAAAAAAj//7AAAAAAHv//UAAAAABv//4AAAAAAM//+gAA"
"AAAB///2AAAAAAX///IAAAAACf//4AAAAAAM///AAAAAAA7//7AAAAAAD///kAAAAAAf//+QAAAAAB///5AAAAAAD///kAAAAAAO//+gAAAAAAz//8AAAAAA"
"Cf//4AAAAAAG///yAAAAAAL///YAAAAAAM//+gAAAAAAb//+AAAAAAAe//9QAAAAAAn//6AAAAAAAv//8gAAAAAAj//4AAAAAAAe//4QAAAAAAb//4AAAB7/"
"/hAAAAAACP//gAAAAAAB7//yAAAAAACf//kAAAAAAD///yAAAAAADP//gAAAAAAH///gAAAAAAL///UAAAAAAN//+QAAAAAAr//+AAAAAAB///8gAAAAAE//"
"/1AAAAAAP///cAAAAAAf//+AAAAAAB///5AAAAAAH///kAAAAAAf//+AAAAAAD///3AAAAAAT///UAAAAAB///8gAAAAAK///gAAAAAA3//5AAAAAAL///UA"
"AAAAB///4AAAAAAM//+AAAAAAD///yAAAAAAn//5AAAAAAHv//IAAAAACP//gAAAAAAe//4QAAAAAAAACP9QAAAAAAAACP9QAAAAAAAACP9QAAAABbMACP9Q"
"AEwgDf+iCP9QTP+gGv//mf+L//6AACr//////oEAAAAp///+gQAAAAAq////kQAAACr//////oEAGv//mf97//6ADf+iCP9QS/+gBbMACP9QAEwgAAAACP9Q"
"AAAAAAAACP9QAAAAAAAACP9QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAv/8wAAAAAAAAAAAAAAC//zAAAAAAAAAAAAAAAL//MAAAAAAAAAAAAAAAv/8wAAAAAAAAAAAAAAC//zAAAAAAAAAAAAAAAL//"
"MAAAAAAAAAAAAAAAv/8wAAAAAAAAAAAAAAC//zAAAAAAAAAAAAAAAL//MAAAAAAAAAb/////////////0AAABv/////////////QAAAG/////////////9AA"
"AAb/////////////0AAAAAAAAAC//zAAAAAAAAAAAAAAAL//MAAAAAAAAAAAAAAAv/8wAAAAAAAAAAAAAAC//zAAAAAAAAAAAAAAAL//MAAAAAAAAAAAAAAA"
"v/8wAAAAAAAAAAAAAAC//zAAAAAAAAAAAAAAAL//MAAAAAAAAAAAAAAAv/8wAAAAAAAACP//9wAAAI///3AAAAj///cAAACP//9wAAAI///3AAAAr//+IAAA"
"Dv//YAAAA///sAAAAI//4gAAAAz/9QAAAAH/+gAAAAAC//////9AAv//////QAL//////0AC//////9AAv//////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAj///cAAACP//9wAAAI///3AAAAj///cAAACP//9wAAAI///3AAAAAAAG//QAAAAAv/4AAAAAH/"
"+gAAAABf/1AAAAAK//EAAAAA7/sAAAAAT/9gAAAACf/xAAAAAO/7AAAAAD//cAAAAAj/8gAAAADf/AAAAAA//4AAAAAH//MAAAAAz/0AAAAAL/+QAAAABv/0"
"AAAAAL/+AAAAAB//oAAAAAX/9QAAAACv/xAAAAAO/7AAAAAE//YAAAAAn/8QAAAADv+wAAAAA//3AAAAAI//IAAAAA3/wAAAAAAAAAACe9/tphAAAAAAAAGf"
"/////+YAAAAAAC3///////+QAAAAAN/////////4AAAACP///UEX////MAAAH///8gAAf///sAAAf///oAAAH///8gAAz///YAAAC///9gAA7///QAAACf//"
"+QAC////IAAAB////AAE////EAAABv///gAF////EAAABv///wAF////AAAABf///wAF////EAAABv///wAE////EAAABv///gAD////IAAAB////AAA7///"
"QAAACf//+QAAz///YAAADP//9gAAf///oAAAH///8gAAH///8wAAj///sAAACP///UEX////MAAAAN/////////4AAAAAC3///////+QAAAAAAGf/////+YA"
"AAAAAAACe9/tphAAAAAAACR6z///+gAAAAAAA///////+gAAAAAAA///////+gAAAAAAA///////+gAAAAAAA///////+gAAAAAAA9uGNv//+gAAAAAAAAAA"
"Bv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAA"
"AAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAAAABv//+gAAAAAAAP//////////9QAAAP//"
"////////9QAAAP//////////9QAAAP//////////9QAAAP//////////9QAAAles3v/sphAAAAAAT////////+cAAAAAT/////////+gAAAAT//////////4"
"AAAAT/2EIBS/////EAAASjAAAAAK////UAAAAAAAAAAB////cAAAAAAAAAAA7///gAAAAAAAAAAA////YAAAAAAAAAAF////EAAAAAAAAAAu///5AAAAAAAA"
"AALf///RAAAAAAAAAC3///0gAAAAAAAAA+///9IAAAAAAAAATv///CAAAAAAAAAG////sQAAAAAAAAB////6AAAAAAAAAAj///+AAAAAAAAAAK////cAAAAA"
"AAAAG////2AAAAAAAAAAX///////////sAAAX///////////sAAAX///////////sAAAX///////////sAAAX///////////sAAACv/////spiAAAAAACv//"
"//////kQAAAACv/////////BAAAACv/////////5AAAACbdDECS/////EAAAAAAAAAAK////QAAAAAAAAAAC////UAAAAAAAAAAB////UAAAAAAAAAAC////"
"IAAAAAAAAAAJ///7AAAAAAAAABS////iAAAAAAB///////sgAAAAAAB//////5EAAAAAAAB///////5wAAAAAAB////////5AAAAAAAAABN+////UAAAAAAA"
"AAAB3///sAAAAAAAAAAAj///4AAAAAAAAAAAj///4AAAlgAAAAAB3///wAAAv+lSEBN+////cAAAv//////////9EAAAv//////////TAAAAv////////+kQ"
"AAAAFHrN7/7blRAAAAAAAAAAAA3///+AAAAAAAAAAI////+AAAAAAAAAA/////+AAAAAAAAADP////+AAAAAAAAAf/////+AAAAAAAAC7//f//+AAAAAAAAL"
"//x///+AAAAAAABv//J///+AAAAAAALv/3B///+AAAAAAAr//AB///+AAAAAAF//8wB///+AAAAAAe//cAB///+AAAAACv/8AAB///+AAAAAT//zAAB///+A"
"AAAB3/+AAAB///+AAAAH//wAAAB///+AAAAH/////////////xAH/////////////xAH/////////////xAH/////////////xAH/////////////xAAAAAA"
"AAB///+AAAAAAAAAAAB///+AAAAAAAAAAAB///+AAAAAAAAAAAB///+AAAAABv/////////3AAAABv/////////3AAAABv/////////3AAAABv/////////3"
"AAAABv/////////3AAAABv//sAAAAAAAAAAABv//sAAAAAAAAAAABv//sAAAAAAAAAAABv//3O/ttyAAAAAABv////////kQAAAABv/////////RAAAABv//"
"///////8AAAABshTIBOP////YAAAAAAAAAAE////wAAAAAAAAAAAj///8QAAAAAAAAAAP///8wAAAAAAAAAAL///9AAAAAAAAAAAP///8wAAAAAAAAAAj///"
"8QAAWTAAAAAE////sAAAb/yEIBOP////UAAAb//////////6AAAAb/////////+wAAAAb////////+YAAAAAAli83v/slQAAAAAAAAAAFZzf////MAAAAAAG"
"7///////MAAAAAG/////////MAAAAAz/////////MAAAAJ///+hBATWMMAAABP///SAAAAAAAAAACv//8wAAAAAAAAAAL///oAAAAAAAAAAAX///Yozv7IIA"
"AAAAn///v/////+AAAAAv//////////6AAAAz///////////gAAA3////4EDv///4QAA3///+QAAHv//9gAAz///8wAACf//+gAAv///8AAABv///AAAj///"
"8AAABf///AAAX///8AAABv//+wAAHv//8wAACf//+AAACv//+QAAHv//9AAAAv///4EDv///wAAAAH/////////+MAAAAAj////////kAAAAAABu//////wg"
"AAAAAAABat7+yEAAAAAAv///////////4AAAv///////////4AAAv///////////4AAAv///////////4AAAv///////////gAAAAAAAAAAB7///IAAAAAAA"
"AAAH///6AAAAAAAAAAAO///zAAAAAAAAAABv//+wAAAAAAAAAADf//9QAAAAAAAAAAX///0AAAAAAAAAAAv///YAAAAAAAAAAD///+AAAAAAAAAAAK///3AA"
"AAAAAAAAAv///hAAAAAAAAAACf//+QAAAAAAAAAAHv//8gAAAAAAAAAAj///oAAAAAAAAAAB7///QAAAAAAAAAAG///8AAAAAAAAAAAN///1AAAAAAAAAABf"
"///QAAAAAAAAAADP//9gAAAAAAAAAAT///4QAAAAAAAAAAv///gAAAAAAAAAAAAnre/+ylEAAAAAABr///////5wAAAAAt/////////5AAAACv//////////"
"UAAAL////EEW7///sAAAT///4QAAb///4AAAX///sAAAL///8AAAT///sAAAL///0AAAHv//4QAAb///kAAAB////EEW7//+IAAAAI/////////jAAAAAAOv"
"/////+cQAAAAABff//////tAAAAAAt/////////5AAAAHf//+jEV3///gAAAf///oAAALv//8gAAz///QAAACv//9gAA3///IAAACP//+AAA3///QAAACv//"
"9wAAv///oAAALv//9QAAf///+jEV3///8QAAHv//////////kAAABO/////////8EAAAADv///////+BAAAAAAA4ve/+ymEAAAAAAAAWre/cgwAAAAAAAAbv"
"/////7IAAAAAAK////////4wAAAACP/////////hAAAAP///9xA8///6AAAAr///gAAB7///MAAA7///IAAAn///kAAC////AAAAb///4AAD///+AAAAX///"
"8gAD////AAAAb///9QAB////IAAAn///9gAA3///gAAB7///9wAAf///9xA8////9wAAHf//////////9gAAA+//////////9QAAACz/////3f//8wAAAABJ"
"3v62HP//4AAAAAAAAAAAH///oAAAAAAAAAAAn///QAAAAAAAAAAG///8AAAACLdCECW////zAAAACf////////9gAAAACf////////UAAAAACf//////+zAA"
"AAAACf///+23MAAAAAAAA////AAAAAP///wAAAAD///8AAAAA////AAAAAP///wAAAAD///8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAP///wAAAAD///8AAAAA////AAAAAP///wAAAAD///8AAAAA////AAAAAP///wAAAAD///8AAAAA////AAAAAP///wAAAAD///8"
"AAAAA////AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD///8AAAAA////AAAAAP///wAAAAD///8AAAAA///"
"/AAAAAX///YAAAAJ//+wAAAADv/+IAAAAD//9gAAAAB//6AAAAAAv/4QAAAAAAAAAAAAAAAAAAAosAAAAAAAAAAAAAABfP/QAAAAAAAAAAAAFb///9AAAAAA"
"AAAAAErv////0AAAAAAAAAOe/////9kwAAAAAAAo3/////6UAAAAAAACfP/////pQAAAAAAAA7/////+lAAAAAAAAAAG////6UAAAAAAAAAAAAb///kQAAAA"
"AAAAAAAABv///+lAAAAAAAAAAAADv/////6UAAAAAAAAAAACfP/////pQAAAAAAAAAAAKN/////+lAAAAAAAAAAAA57/////2DAAAAAAAAAAAFrv////0AAA"
"AAAAAAAAABa////QAAAAAAAAAAAAAAF8/9AAAAAAAAAAAAAAAAAosAAAAAAAAAAAAAAAAAAAAAAG/////////////9AAAAb/////////////0AAABv//////"
"///////QAAAG/////////////9AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABv/////////////Q"
"AAAG/////////////9AAAAb/////////////0AAABv/////////////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABaUAAAAAAAAAAAAAAAAG/+lAAAAAAAAAAAAAAAb///2DAAAAAAAAAAAABv/////HIAAAAAAAAAABa//////7YQAA"
"AAAAAAAAFr//////pRAAAAAAAAAAAWz/////6UAAAAAAAAAAACfP/////oAAAAAAAAAAAAJ8////0AAAAAAAAAAAAABN///QAAAAAAAAAAACbP///9AAAAAA"
"AAAAFr/////+gAAAAAAAAWv/////6UAAAAAAABa//////7UQAAAAAAFr//////xhAAAAAAAABv/////XIAAAAAAAAAAG///9gwAAAAAAAAAAAAb/6UAAAAAA"
"AAAAAAAABaUAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABR6ze/spQAAAACv///////UAAAAr////////0AAAK/////////QAACv6EECn///9AAAhgAAAAv/"
"//cAAAAAAAAI///3AAAAAAAAC///9gAAAAAAAE////IAAAAAAAPv//+gAAAAAAA+///+EAAAAAAD7///4wAAAAAAHf///jAAAAAAAJ///+MAAAAAAADv//9A"
"AAAAAAAC///9AAAAAAAAA////AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA////AAAAAAAAAP///wAAAAAAAAD///8AAAAAAAAA////AAAAAAAAAP///wA"
"AAAAAAAD///8AAAAAAAAAAAAADi97+2nIAAAAAAAAAAAAABd///////7QAAAAAAAAAAATP/////////6EAAAAAAAAAb//+lSEBNr///TAAAAAAAAj//nEAAA"
"AAAr//4gAAAAAAb//CAAAAAAAABv/9EAAAAAP/+xAAAAAAAAAAX/+QAAAAC//RAAAAAAAAAAAG//MAAABP/zAAAErv2Bb/8QC/+QAAAL/5AAAI////1//xAE"
"//AAAC//MAAH/////+//EADv9AAAX/0AAC//9xF///8QAL/3AACP+QAAj/+AAAf//xAAn/gAAK/3AADP/xAAAf//EACP+QAAv/YAAO/+AAAA3/8QAJ/4AAC/"
"9gAA//wAAADP/xAAv/YAAK/3AADv/gAAAN//EAHv8gAAn/kAAM//EAAB//8QB//QAABv/QAAj/+AAAj//xA+/2AAAC//MAAv//cRb///N+/7AAAADP+gAAj/"
"////7////8EAAAAG//MAAJ////1////oAAAAAADf/RAABK79gW/9phAAAAAAAE//sAAAAAAAAAAAAAAAAAAACP/8EAAAAAAAAaQAAAAAAAAAn//nAAAAAABd"
"/RAAAAAAAAAH///pUhAkjf//cAAAAAAAAABN//////////kQAAAAAAAAAABt///////5MAAAAAAAAAAAAABIvv/clRAAAAAAAAAAAAAN////8gAAAAAAAAAA"
"A/////+AAAAAAAAAAACf/////QAAAAAAAAAADv/////0AAAAAAAAAAX//////5AAAAAAAAAAr//////+EAAAAAAAAB///+r///UAAAAAAAAG///6X///sAAA"
"AAAAAM///1Dv//8QAAAAAAAv///gCv//9wAAAAAACP//+QBf///AAAAAAADf//9AAO///zAAAAAAT///4AAJ///4AAAAAAn///kAAE///+AAAAAA7///QAAA"
"7///QAAAAF///+AAAAn///oAAAAL////////////4QAAAf////////////9gAAB/////////////+wAADP/////////////yAAP//////////////3AAj///"
"4QAAAAAK///9AA7///kAAAAAAE////ME////MAAAAAAA3///kK///8AAAAAAAAf///4AAA3//////+2oMAAAAAAN//////////wwAAAADf//////////4wAA"
"AA3///////////wAAAAN///4AAFN////MAAADf//+AAAA////2AAAA3///gAAADv//9wAAAN///4AAAA7///YAAADf//+AAAA////zAAAA3///gAAU3///wA"
"AAAN///////////iAAAADf/////////7EAAAAA3//////////6EAAAAN///////////9IAAADf//+AABKP///6AAAA3///gAAABv///yAAAN///4AAAAD///"
"9gAADf//+AAAAA7///gAAA3///gAAAAP///3AAAN///4AAAAb///9QAADf//+AAAKP////EAAA3///////////+gAAAN///////////8EAAADf//////////"
"kQAAAA3///////7KYQAAAAAAAAACac3v7JYQAAAAAAA6////////kgAAAACP/////////8AAAAC///////////wAAACv///////////AAAB/////6EEBJZ78"
"AAAe////wQAAAAAFkAAH////wQAAAAAAAAAAv///8wAAAAAAAAAAH////AAAAAAAAAAAAv///4AAAAAAAAAAAD////YAAAAAAAAAAAT///9QAAAAAAAAAAA/"
"///2AAAAAAAAAAAC////gAAAAAAAAAAAH////AAAAAAAAAAAAL////MAAAAAAAAAAAf////BAAAAAAAAAAAe////wQAAAAAFkAAAf////+hBASWe/AAAAK//"
"/////////8AAAAG///////////wAAAAAj//////////AAAAAADr///////+SAAAAAAACac3v7JYQAAAADf/////ty4UgAAAAAAAN//////////tAAAAAAA3/"
"//////////oQAAAADf///////////8EAAAAN/////////////AAAAA3///gAElnv////kAAADf//+AAAABr////yAAAN///4AAAAAK////kAAA3///gAAAAA"
"Hv///QAADf//+AAAAAAJ////IAAN///4AAAAAAX///9AAA3///gAAAAAA////2AADf//+AAAAAAC////YAAN///4AAAAAAP///9gAA3///gAAAAABf///0AA"
"Df//+AAAAAAJ////IAAN///4AAAAAB7///0AAA3///gAAAAAv///+QAADf//+AAAABv////yAAAN///4ABJZ7////5AAAA3////////////8AAAADf//////"
"/////8EAAAAN///////////6EAAAAA3/////////+0AAAAAADf/////ty4UQAAAAAAAN//////////9gAADf//////////YAAA3//////////2AAAN//////"
"////9gAADf//////////YAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAAAAAN//////////sAAADf/////////7AAAA3///"
"//////+wAAAN//////////sAAADf/////////7AAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf"
"//+AAAAAAAAAAA3//////////7AAAN//////////+wAADf//////////sAAA3//////////7AAAN//////////+wAAAN//////////9gAADf//////////YA"
"AA3//////////2AAAN//////////9gAADf//////////YAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAAAAAN//////////"
"sAAADf/////////7AAAA3/////////+wAAAN//////////sAAADf/////////7AAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAA"
"AAAAAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAAAAAN///4AAAAAAAAAAAAAAAB"
"Wc3v7cliAAAAAAAAAp/////////GEAAAAAB///////////9wAAAAC////////////3AAAACv////////////cAAABv////+lIQEljf9wAAAe////wgAAAAAA"
"OXAAAG////0QAAAAAAAAAAAAv///8wAAAAAAAAAAAAD////AAAAAAAAAAAAAAv///4AAAAAAAAAAAAAD////YAAACP/////2AAT///9QAAAI//////YAA///"
"/2AAAAj/////9gAC////cAAACP/////2AAH///+wAAAAAAr///YAAL////MAAAAACv//9gAAf////BAAAAAK///2AAAe////sgAAAAr///YAAAf////+lCAB"
"TP//9gAAAK/////////////2AAAAG/////////////YAAAAAj///////////1AAAAAADr////////7UAAAAAAAACac3v7bhRAAAAAA3///gAAAAAH///9QAA"
"Df//+AAAAAAf///1AAAN///4AAAAAB////UAAA3///gAAAAAH///9QAADf//+AAAAAAf///1AAAN///4AAAAAB////UAAA3///gAAAAAH///9QAADf//+AAA"
"AAAf///1AAAN///4AAAAAB////UAAA3/////////////9QAADf/////////////1AAAN//////////////UAAA3/////////////9QAADf/////////////1"
"AAAN///4AAAAAB////UAAA3///gAAAAAH///9QAADf//+AAAAAAf///1AAAN///4AAAAAB////UAAA3///gAAAAAH///9QAADf//+AAAAAAf///1AAAN///4"
"AAAAAB////UAAA3///gAAAAAH///9QAADf//+AAAAAAf///1AAAN///4AAAAAB////UAAA3///gAAAAAH///9QAADf//+AAAAN///4AAAA3///gAAADf//+A"
"AAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///"
"gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN//"
"/4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN//"
"/4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAN///4AAAAAO///3AAAAAv///2AAAACv///zAAADr////gAA7/////+AAA7/////0QAA7////+"
"MAAA7///+hAAAA7+23IAAAAAAA3///gAAAABv///+QAADf//+AAAABv///+QAAAN///4AAABv///+QAAAA3///gAABv///+QAAAADf//+AABz///+QAAAAAN"
"///4ABz///+QAAAAAA3///gBz///+QAAAAAADf//+Bz///+QAAAAAAAN///5z///+QAAAAAAAA3///////+QAAAAAAAADf//////+QAAAAAAAAAN//////+Q"
"AAAAAAAAAA3//////8EAAAAAAAAADf///////BAAAAAAAAAN////////wQAAAAAAAA3///vv///8EAAAAAAADf//+D7////BAAAAAAAN///4A+////wQAAAA"
"AA3///gAPv///8EAAAAADf//+AAD7////BAAAAAN///4AAA+////wQAAAA3///gAAAPv///8EAAADf//+AAAAD7////BAAAN///4AAAAA+////wQAA3///gA"
"AAAAPv///8EADf//+AAAAAAAAAAN///4AAAAAAAAAA3///gAAAAAAAAADf//+AAAAAAAAAAN///4AAAAAAAAAA3///gAAAAAAAAADf//+AAAAAAAAAAN///4"
"AAAAAAAAAA3///gAAAAAAAAADf//+AAAAAAAAAAN///4AAAAAAAAAA3///gAAAAAAAAADf//+AAAAAAAAAAN///4AAAAAAAAAA3///gAAAAAAAAADf//+AAA"
"AAAAAAAN///4AAAAAAAAAA3///gAAAAAAAAADf//+AAAAAAAAAAN///4AAAAAAAAAA3//////////7AADf//////////sAAN//////////+wAA3/////////"
"/7AADf//////////sAAN////9wAAAAAAr////7AAAA3////9AAAAAAH/////sAAADf////9QAAAAB/////+wAAAN/////7AAAAAO/////7AAAA3/////8wAA"
"AF//////sAAADf/////5AAAAz/////+wAAAN//////4QAAP//////7AAAA3///r//3AACv//r///sAAADf//9O//0AAf//1f//+wAAAN///zn//1AH//91//"
"/7AAAA3///M///sA3//hX///sAAADf//8wv//yX//5Bf//+wAAAN///zBf//nP//IF///7AAAA3///MA3/////sAX///sAAADf//8wB/////9ABf//+wAAAN"
"///zAB7////QAF///7AAAA3///MACf///3AAX///sAAADf//8wAD///+EABf//+wAAAN///zAAC///kAAF///7AAAA3///MAAF//8gAAX///sAAADf//8wAA"
"AAAAAABf//+wAAAN///zAAAAAAAAAF///7AAAA3///MAAAAAAAAAX///sAAADf//8wAAAAAAAABf//+wAAAN///zAAAAAAAAAF///7AAAA3///+AAAAAC///"
"9QAADf///+EAAAAL///1AAAN////+QAAAAv///UAAA3/////IAAAC///9QAADf////+QAAAL///1AAAN//////IAAAv///UAAA3/////+gAAC///9QAADf//"
"////MAAL///1AAAN///6//+wAAv///UAAA3///Pv//QAC///9QAADf//82///AAL///1AAAN///zDf//UAv///UAAA3///MG///AC///9QAADf//8wDf//UL"
"///1AAAN///zAF///Qv///UAAA3///MADP//a///9QAADf//8wAE///r///1AAAN///zAAC///////UAAA3///MAAD//////9QAADf//8wAACv/////1AAAN"
"///zAAAD//////UAAA3///MAAACv////9QAADf//8wAAAC/////1AAAN///zAAAACf////UAAA3///MAAAAB7///9QAAAAAABIve/ttzAAAAAAAAAABt////"
"///8UAAAAAAAAb//////////oQAAAAAC7///////////0QAAAAHP////////////sAAAAJ////+kEBW/////cAAAL////2AAAAB////+EAAI////gAAAAACv"
"///2AADP///hAAAAAAL///+gAB////oAAAAAAAz///4AAv///3AAAAAAAI////AAT///9QAAAAAAB////yAE////UAAAAAAAb///8gBP///1AAAAAAAH////"
"IAL///9wAAAAAACP///wAB////oAAAAAAAz///4AAM///+EAAAAAAv///6AACP///4AAAAAAr///9gAAL////2AAAAB////+EAAAn////6QQFb////9wAAAB"
"z////////////7AAAAAC7///////////0QAAAAABz/////////+hAAAAAAAAbf///////FAAAAAAAAAABIve/ttzAAAAAAAADf//////7bhAAAAAAN//////"
"////1AAAAA3///////////YAAADf///////////0AAAN////////////wAAA3///gAATn////yAADf//+AAAAH////YAAN///4AAAAL///9wAA3///gAAAAv"
"///3AADf//+AAAAH////YAAN///4AAE5////8gAA3////////////AAADf///////////0AAAN///////////2AAAA3//////////UAAAADf//////7shAAA"
"AAAN///4AAAAAAAAAAAA3///gAAAAAAAAAAADf//+AAAAAAAAAAAAN///4AAAAAAAAAAAA3///gAAAAAAAAAAADf//+AAAAAAAAAAAAN///4AAAAAAAAAAAA"
"3///gAAAAAAAAAAADf//+AAAAAAAAAAAAAAAAASL3v7bdAAAAAAAAAAAbf///////WAAAAAAAAG//////////7EAAAAAAu///////////9IAAAABz///////"
"/////8AAAACf////pBAVv////3AAAC////9gAAAAf////hAACP///4AAAAAAr///9gAAz///4QAAAAAC////oAAf///6AAAAAAAM///+AAL///9wAAAAAACP"
"///xAE////UAAAAAAAf///8gBP///1AAAAAAAG////MAT///9QAAAAAAB////yAC////cAAAAAAAj///8QAf///6AAAAAAAM///9AADP///hAAAAAAL///+g"
"AAj///+AAAAAAK////UAAC////9QAAAAf////QAAAJ////+kEBW/////UAAAAd////////////+QAAAAAu///////////7AAAAAAAs//////////gAAAAAAA"
"AG3///////swAAAAAAAAAASL3v///8AAAAAAAAAAAAAAAH///5AAAAAAAAAAAAAAAK///2AAAAAAAAAAAAAAAc///0AAAAAAAAAAAAAAAu///iAAAAAAAAAA"
"AAAABP///BAAAA3//////+23MAAAAAAN//////////sgAAAADf//////////4gAAAA3///////////oAAAAN////////////EAAADf//+AABXf///0AAAA3/"
"//gAAAT///9QAAAN///4AAAB////QAAADf//+AAABP///xAAAA3///gAAV3///oAAAAN///////////RAAAADf/////////6EAAAAA3////////+QAAAAAAN"
"//////////YAAAAADf//////////UAAAAA3///gAKf///+EAAAAN///4AAB////4AAAADf//+AAADP///hAAAA3///gAAAX///9wAAAN///4AAAA3///4QAA"
"Df//+AAAAG////YAAA3///gAAAAN///9AAAN///4AAAAB////1AADf//+AAAAAHv///AAA3///gAAAAAj///9AAAABet7/7bhiAAAAAAGP////////1AAAAB"
"v/////////9gAAAJ//////////9gAAAf//////////9gAABv///4MQEljf9gAACP//9wAAAAADlQAACP//9AAAAAAAAAAAB///+gAAAAAAAAAAA////9lSAA"
"AAAAAAAL///////JUAAAAAAB3////////oEAAAAAGf////////0wAAAAABe+///////hAAAAAAAANY3////4AAAAAAAAAABN///8AAAAAAAAAAAF///+AABY"
"EAAAAAAD////AABf5xAAAAAH///9AABf//pjEBSf///7AABf///////////2AABf///////////QAABf//////////4wAAAWv////////7IAAAAAAUit7/7b"
"cgAAAM//////////////8M//////////////8M//////////////8M//////////////8M//////////////8AAAAACf///AAAAAAAAAAACf///AAAAAAAAA"
"AACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///A"
"AAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAA"
"AACf///AAAAAAAAAAACf///AAAAAAAAAAACf///AAAAAAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AA"
"AA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gA"
"AAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAM///4AAAAAO///2AAAAv///oAAAAB////"
"UAAACf///gAAAAX///8wAAAF////YAAADP///gAAAAHv///4IBS////6AAAAAJ////////////MAAAAAHf//////////gAAAAAAD3/////////oAAAAAAAAa"
"///////9YAAAAAAAAAAnre/tyVAAAAAAr///wAAAAAAAB////gT///8gAAAAAADP//+QDv//9wAAAAAAP///8wCP///QAAAAAAj///0AA////zAAAAAA3///"
"cAAM///4AAAAAE////IAAH///9AAAAAJ///7AAAB////QAAAAO///2AAAAv///kAAABP///hAAAAX///4AAACv//+gAAAADv//9QAAHv//9AAAAACf//+gAA"
"X///4AAAAABP///xAAv///gAAAAAAN///2AB////MAAAAAAI///7AG///8AAAAAAAC////IM///3AAAAAAAAz///cv///xAAAAAAAAb///x///+wAAAAAAAA"
"H////v//9QAAAAAAAACv//////4QAAAAAAAABf//////kAAAAAAAAAAO//////QAAAAAAAAAAJ/////9AAAAAAAAAAAD/////4AAAAAAAAAAAA3////yAAAA"
"AAAN///0AAAAB////gAAAAC///9QCv//9wAAAAr///8wAAAA////EAb///sAAAAO////YAAAA////QAC///+AAAAL////6AAAAf///kAAO///zAAAG/////Q"
"AAAL///2AACv//9wAACf////8gAADv//8gAAf///oAAA3/+///UAAD///+AAAD///+AAAf//bv/5AABv//+gAAAO///yAAX//yr//AAAr///cAAAC///9gAI"
"//4H//8QAN///zAAAAj///kADP/6A///QAL///4AAAAE///9AB//9wDv/4AF///7AAAAAf///xBP//MAv/+wCf//+AAAAADP//9Qf//gAH//4Az///QAAAAA"
"n///gL//sABP//Mf///xAAAAAF///8Dv/4AAH//3T///wAAAAAAf///z//9AAAz/+o///5AAAAAADf//+v//EAAI//7P//9QAAAAAAn//////AAABf//////"
"IAAAAAAG//////kAAAH//////QAAAAAAAv/////1AAAA3/////oAAAAAAADv////8QAAAJ/////2AAAAAAAAr////9AAAABv////8wAAAAAAAH////+QAAAA"
"L////+AAAAAAAAA/////YAAAAA7///+wAAAACv///hAAAAAAz///0AHv//+gAAAACP///zAAX///9QAAAD////gAAAr///4QAADP///AAAAB7///oAAI////"
"MAAAAF////UAP///9wAAAAAJ///+IN///8AAAAAAAd///7j///8gAAAAAABP///////3AAAAAAAACf//////wAAAAAAAAAHf/////iAAAAAAAAAAT/////YA"
"AAAAAAAAAB7////yAAAAAAAAAACf/////AAAAAAAAAAE//////9wAAAAAAAAHf//////8gAAAAAAAJ///+3///wAAAAAAAX///9j////cAAAAAAe///7AI//"
"//MAAAAAr///4QAM///8AAAABf///1AAA////4AAAB7///oAAACP///zAACv///hAAAADP///AAF////UAAAAAP///+AHv//+gAAAAAAf///8x7///4QAAAA"
"AG////kF////kAAAAAHv///hAL////QAAAAK////UAAu///9AAAAT///+gAABv///4AAAd///+EAAAC////yAAj///9QAAAALv//+wA////7AAAAAAf///9g"
"z///4gAAAAAAz///6P///2AAAAAAAC////////sAAAAAAAAH///////iAAAAAAAAAM//////cAAAAAAAAAA//////AAAAAAAAAAACP////IAAAAAAAAAAADv"
"//+QAAAAAAAAAAAA3///gAAAAAAAAAAAAN///4AAAAAAAAAAAADf//+AAAAAAAAAAAAA3///gAAAAAAAAAAAAN///4AAAAAAAAAAAADf//+AAAAAAAAAAAAA"
"3///gAAAAAAAAAAAAN///4AAAAAAAAAAAADf//+AAAAAAAAAAAAA3///gAAAAAAB/////////////7AAH/////////////sAAf////////////+wAB//////"
"///////7AAH/////////////QAAAAAAAAAAJ////YAAAAAAAAAAG////kAAAAAAAAAAE////sAAAAAAAAAAC7///0QAAAAAAAAABz///4gAAAAAAAAAAv///"
"9AAAAAAAAAAAj///9wAAAAAAAAAAX///+gAAAAAAAAAAP////AAAAAAAAAAALv///RAAAAAAAAAAHP///jAAAAAAAAAACv///1AAAAAAAAAAB////4AAAAAA"
"AAAABf///6AAAAAAAAAAA+///8EAAAAAAAAAAd/////////////yAH//////////////IAf/////////////8gB//////////////yAH//////////////IA"
"AB//////9AAAH//////0AAAf//////QAAB//////9AAAH///gAAAAAAf//+AAAAAAB///4AAAAAAH///gAAAAAAf//+AAAAAAB///4AAAAAAH///gAAAAAAf"
"//+AAAAAAB///4AAAAAAH///gAAAAAAf//+AAAAAAB///4AAAAAAH///gAAAAAAf//+AAAAAAB///4AAAAAAH///gAAAAAAf//+AAAAAAB///4AAAAAAH///"
"gAAAAAAf//+AAAAAAB///4AAAAAAH///gAAAAAAf//////QAAB//////9AAAH//////0AAAf//////QA3/wAAAAACP/yAAAAAD//cAAAAADv+wAAAAAJ//EA"
"AAAAT/9gAAAAAO/7AAAAAAr/8QAAAABf/1AAAAAB//oAAAAAC//gAAAAAG//QAAAAAL/+QAAAAAM/9AAAAAAf/8wAAAAA//4AAAAAA3/wAAAAACP/yAAAAAD"
"//cAAAAADv+wAAAAAJ//EAAAAAT/9gAAAAAO/7AAAAAAr/8QAAAABf/1AAAAAB//oAAAAAC//gAAAAAG//QAr/////+QAACv/////5AAAK//////kAAAr///"
"//+QAAAAAA///5AAAAAAD///kAAAAAAP//+QAAAAAA///5AAAAAAD///kAAAAAAP//+QAAAAAA///5AAAAAAD///kAAAAAAP//+QAAAAAA///5AAAAAAD///"
"kAAAAAAP//+QAAAAAA///5AAAAAAD///kAAAAAAP//+QAAAAAA///5AAAAAAD///kAAAAAAP//+QAAAAAA///5AAAAAAD///kAAAAAAP//+QAAAAAA///5AA"
"AK//////kAAAr/////+QAACv/////5AAAK//////kAAAAAAAAAX//7AAAAAAAAAAAAAAT///+wAAAAAAAAAAAAT/////oAAAAAAAAAAATv/////6AAAAAAAA"
"AAPv//pe//+gAAAAAAAAPv/+YAK///kAAAAAAAPv/8IAAAf//5AAAAAAPv/4AAAAAD3/+QAAAALv/UAAAAAAAZ//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA//////////////////////////////////"
"Ad//oAAAAAAAAc//YAAAAAAAAc//MAAAAAAAAc/9EAAAAAAAAc/7AAAAAAAAAc/4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAUes3v7slQAAAAAA7////////lAAAAAO/////////3AAAADv////"
"/////zAAAA77YxACbf//+gAAAKMAAAAAHv//4AAAAAAAAAAAv///IAAAAFm97//////zAAAF3/////////9AAAX///////////QAAe///////////0AAX///"
"+DEAC///9AAH///5AAAA3///QAB///+QAABv///0AAb///9hE5////9AAB7///////////QAAH///////L///0AAAI/////6G///9AAAADnf7aQAv///QAAA"
"L///wAAAAAAAAAAAL///wAAAAAAAAAAAL///wAAAAAAAAAAAL///wAAAAAAAAAAAL///wAAAAAAAAAAAL///wAAAAAAAAAAAL///wAAAAAAAAAAAL///wAOd"
"7sggAAAAL///wJ/////mAAAAL///yv//////YAAAL///////////8wAAL////7MBbv//+wAAL////AAABf///yAAL///9AAAAM///3AAL///8AAAAI///6AA"
"L///0AAAAG///7AAL///wAAAAF///8AAL///0AAAAG///7AAL///8AAAAI///6AAL///9AAAAM///3AAL////AAABf///yAAL////7MBbv//+wAAL///////"
"////8wAAL///y///////YAAAL///wJ/////mAAAAL///wASd7sggAAAAAAAEjN79yVEAAAAF3//////9AAAAn////////QAACf////////0AAE////5yATjt"
"AADP///iAAAAGQAC////UAAAAAAABf///gAAAAAAAAf///sAAAAAAAAI///6AAAAAAAAB///+wAAAAAAAAX///4AAAAAAAAC////UAAAAAAAAM///+IAAAAZ"
"AABP///+cgE47QAACf////////0AAACf///////9AAAABd///////QAAAAAEjN79yWIAAAAAAAAAAAj///cAAAAAAAAAAAj///cAAAAAAAAAAAj///cAAAAA"
"AAAAAAj///cAAAAAAAAAAAj///cAAAAAAAAAAAj///cAAAAAAAAAAAj///cAAAAAa+/bUAj///cAAAA9/////Cj///cAAALv/////9n///cAAAz/////////"
"//cAAG////ogKP////cAAM///6AAAH////cAAv///yAAAA7///cABf///QAAAAr///cABv//+wAAAAj///cAB///+wAAAAj///cABv//+wAAAAj///cABf//"
"/QAAAAr///cAAv///yAAAA7///cAAM///6AAAH////cAAG////ogKP////cAAAz///////////cAAALv/////9n///cAAAA9/////Cj///cAAAAAa+/bYAj/"
"//cAAAAABZzv7aYQAAAAAABt//////5wAAAAAK////////+wAAAAn/////////+QAABP///oISbv//9AAAz///QAAAP///wAAv///AAAAAz///EAX///////"
"/////0AH////////////9QCP////////////YAf////////////2AF///5AAAAAAAAAAAv///QAAAAAAAAAADP//+AAAAAAChwAAT///+0EBJYz/gAAAn///"
"///////4AAAAr/////////+AAAAAbf////////gAAAAABZze/ty4UwAAAAAASd7///EAAAr/////8QAAn//////xAAH///////EABP///jAAAAAF///5AAAA"
"AAb///gAAABf////////kF////////+QX////////5Bf////////kAAG///4AAAAAAb///gAAAAABv//+AAAAAAG///4AAAAAAb///gAAAAABv//+AAAAAAG"
"///4AAAAAAb///gAAAAABv//+AAAAAAG///4AAAAAAb///gAAAAABv//+AAAAAAG///4AAAAAAb///gAAAAABv//+AAAAAAAAGvv22AI///3AAAALP////wo"
"///3AAAC7//////Z///3AAAM///////////3AABv///6MCj////3AADP//+wAACP///3AAH///8wAAAe///3AAX///0AAAAL///3AAb///sAAAAI///3AAf/"
"//oAAAAI///3AAb///sAAAAI///3AAX///0AAAAL///3AAH///8gAAAe///3AADP//+gAACP///3AABv///5ICj////3AAAM///////////3AAAC7//////Z"
"///3AAAALP////wo///3AAAAAGvv22AJ///2AAAAAAAAAAAO///zAAADkQAAAACP///gAAAD/5UgAlv///9wAAAD//////////wAAAAD/////////8EAAAAD"
"////////5wAAAAAAJpze/tuVAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAA"
"AAAAAAAv///AAAAAAAAAAAAv///AA43u2SAAAAAv///Aj////+UAAAAv///K//////8gAAAv//////////+gAAAv///////////xAAAv////swKf///0AAAv"
"///8AAAM///3AAAv///0AAAI///4AAAv///gAAAH///4AAAv///QAAAH///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG"
"///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAv///AAAAv///AAAAv///AAAAv"
"///AAAAAAAAAAAAAAAAAAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv"
"///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAAAAAAAAAAAAAAAAAA"
"AC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AA"
"AAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAA///+wAAAAb///kAAAFO///1AAL/////4AAC/////1AAAv////cAAAL//tkgAA"
"AAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///A"
"AAAc///9IAAv///AAAHP///SAAAv///AABz///0gAAAv///AAb///8EAAAAv///AG////BAAAAAv///Av///sQAAAAAv///L///7EAAAAAAv//////+wAAAA"
"AAAv//////sAAAAAAAAv//////5AAAAAAAAv///////jAAAAAAAv///c///+MAAAAAAv///Bz///4gAAAAAv///ALf///SAAAAAv///AAu///9IAAAAv///A"
"AD7///0QAAAv///AAAT////BAAAv///AAABf///8EAAv///AAAAG////sQAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///A"
"AAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///AAAAv///A"
"AAAv///AAAAv///AAAAv///AAAA////ABK39owAABr79kwAAAAP///wa////9wAs////9wAAAD///8v/////9i7/////9QAAA///////////7P//////0AAA"
"P///////////////////QAAD////+SFO////+SFe///3AAA////6AACP///6AAB///+gAAP///8wAAX///8wAAT///oAAD///+AAAE///+AAAD///7AAA///"
"/AAAA////AAAA///+wAAP///wAAAP///wAAAT///sAAD///8AAAD///8AAAE///7AAA////AAAA////AAABP//+wAAP///wAAAP///wAAAT///sAAD///8AA"
"AD///8AAAE///7AAA////AAAA////AAABP//+wAAP///wAAAP///wAAAT///sAAD///8AAAD///8AAAE///7AAA////AAAA////AAABP//+wAAAv///AA43u"
"2SAAAAAv///Aj////+UAAAAv///K//////8gAAAv//////////+gAAAv///////////xAAAv////swKf///0AAAv///8AAAM///3AAAv///0AAAI///4AAAv"
"///gAAAH///4AAAv///QAAAH///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG"
"///4AAAv///AAAAG///4AAAv///AAAAG///4AAAv///AAAAG///4AAAAABac7+23IAAAAAAAfv//////oQAAAAC/////////0wAAAK//////////4gAAX///"
"+jAX7///oAAM///6AAAF////MAL///8gAAAM///3AF///9AAAAB///+wB///+wAAAAX///wAj///oAAAAF///9AH///7AAAABf///ABf///QAAAAf///sAL/"
"//8gAAAM///3AAz///oAAAX///8wAF////owFu///6AAAK//////////4gAAAL/////////jAAAAAH7//////6EAAAAAABad7+23IAAAAAAv///AA53uyCAA"
"AAAv///An////+YAAAAv///K//////9gAAAv///////////zAAAv////swFu///7AAAv///8AAAF////IAAv///0AAAAz///cAAv///wAAAAj///oAAv///Q"
"AAAAb///sAAv///AAAAAX///wAAv///QAAAAb///sAAv///wAAAAj///oAAv///0AAAAz///cAAv///8AAAF////IAAv////swFu///7AAAv///////////z"
"AAAv///L//////9gAAAv///An////+YAAAAv///ABJ3uyCAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAv///A"
"AAAAAAAAAAAv///AAAAAAAAAAAAv///AAAAAAAAAAAAAAGvv22AI///3AAAAPf////wo///3AAAC7//////Z///3AAAM///////////3AABv///6ICj////3"
"AADP//+gAAB////3AAL///8gAAAO///3AAX///0AAAAK///3AAb///sAAAAI///3AAf///sAAAAI///3AAb///sAAAAI///3AAX///0AAAAK///3AAH///8g"
"AAAO///3AADP//+gAAB////3AABv///6ICj////3AAAM///////////3AAAC7//////Z///3AAAAPf////wo///3AAAAAGvv22AI///3AAAAAAAAAAAI///3"
"AAAAAAAAAAAI///3AAAAAAAAAAAI///3AAAAAAAAAAAI///3AAAAAAAAAAAI///3AAAAAAAAAAAI///3AAAAAAAAAAAI///3AAAv///AAYzvoAL///wE7//6"
"AC///8P///+gAv///N////oAL////////6AC/////mICaAAv///+IAAAAAL///9gAAAAAC////EAAAAAAv///QAAAAAAL///wAAAAAAC///8AAAAAAAv///A"
"AAAAAAL///wAAAAAAC///8AAAAAAAv///AAAAAAAL///wAAAAAAC///8AAAAAAAv///AAAAAAAAAFqzv7cuWMAAABu////////YAAF/////////2AADf////"
"////9gAC///7MQFHz/YAA///8QAAAAKVAAL///QAAAAAAAAA7///uGQgAAAAAH///////qUAAAAI////////0wAAACjP//////0AAAAAACRp7///UAAAAAAA"
"AD///4AAtAAAAAAv//+QAO/ZUhAUz///cADv/////////zAA7/////////kAAO////////+AAAAUes3v/tphAAAACf//9QAAAAAJ///1AAAAAAn///UAAAAA"
"Cf//9QAAAAAJ///1AAAAj/////////eP////////94/////////3j/////////cACf//9QAAAAAJ///1AAAAAAn///UAAAAACf//9QAAAAAJ///1AAAAAAn/"
"//UAAAAACf//9QAAAAAJ///1AAAAAAn///UAAAAACP//9wAAAAAH///9MAAAAAP//////+AAAM//////4AAAPv/////gAAABfO///+AAX///oAAACf//9QAA"
"X///oAAACf//9QAAX///oAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAA"
"Cf//9QAAX///kAAACv//9QAAX///oAAAC///9QAAX///sAAAH///9QAAT///4QAAn///9QAAH////CAp////9QAADf//////////9QAAB///////////9QAA"
"Ad//////yv//9QAAAD3////6Gf//9QAAAAF879pACf//9QBP//+QAAAAB///9w3//+EAAAAM///yCP//9QAAAD///7AC///6AAAAj///UAC///8QAADf//4A"
"AG///2AAA///+AAAHv//sAAJ///yAAAJ///yAA7//8AAAAP///cAT///YAAAAN///ACv//4QAAAAf///Ie//+QAAAAAf//+F///0AAAAAAr//9r//9AAAAAA"
"Bf//////cAAAAAAA7/////8QAAAAAACP////+gAAAAAAAC/////1AAAAAAAADP///+AAAAAAAAAG////gAAAAAr///EAAA3//1AAAK///yBv//9QAAL///gA"
"AA7//9AC///4AABv///AAAL///kADf//wAAJ////EABv//9QAK///xAA3///9AAK///xAAb///QAH////4AA3//8AAAv//+ABf/7//sAL///gAAA3//7AJ//"
"Xv/wBv//9AAACf//8Az/8a//QJ///xAAAF///zH//Qf/9w3//8AAAAH///dP/5A//7H///gAAAAN//+4//YA7/5f//9AAAAAn//+z/8gC//8///wAAAABf//"
"///QAH/////7AAAAAB/////6AAT/////cAAAAADP////YAAP////8wAAAAAI////8wAAv////gAAAAAAT////gAACP///7AAAAAAAf///6AAAE////cAAAAM"
"///3AAAAj///sALv//8wAAT///4QAF///8AAHf//9AAACf//+ACf//+AAAAB3///NP///AAAAAA////O///iAAAAAAf//////1AAAAAAAL/////6AAAAAAAA"
"Hv///9EAAAAAAAAK////kAAAAAAAAF/////0AAAAAAAC7/////4QAAAAAAz//////7AAAAAAj///m///9wAAAAT///0R7///MAAAHf//8wBf///RAACv//+A"
"AAn///kABv///AAAAd///1Au///zAAAAT///4m///4AAAAAI///1Dv//4AAAAA3//+AI///1AAAAP///kAL///sAAACP//8wAK///yAAAN///AAAT///cAAD"
"///2AAAM///QAAj///EAAAb///QADf//oAAAAe//+gA///9AAAAAj///EI///QAAAAAv//9g3//4AAAAAAv//8P///IAAAAABP//+///sAAAAAAA3/////9Q"
"AAAAAAB//////hAAAAAAAB7////5AAAAAAAACf////MAAAAAAAAD////wAAAAAAAAAC///9wAAAAAAAAAG///xAAAAAAAAAAr//6AAAAAAAAACj///QAAAAA"
"AAn/////sAAAAAAACf////4gAAAAAAAJ////5AAAAAAAAAn//sggAAAAAAAB//////////8gAf//////////IAH//////////yAB//////////8gAAAAAAA+"
"///9EAAAAAAC7///4gAAAAAAHf///jAAAAAAAc////QAAAAAABz///9QAAAAAAC////2AAAAAAAK////gAAAAAAAn///+QAAAAAAB////6AAAAAAAG////sA"
"AAAAAAT////BAAAAAAAH//////////8gB///////////IAf//////////yAH//////////8gAAAAAAAAWt7//gAAAAAAAAAc/////gAAAAAAAACv/////gAA"
"AAAAAAL//////gAAAAAAAAb///1RAAAAAAAAAAj///UAAAAAAAAAAAn///IAAAAAAAAAAAn///EAAAAAAAAAAAn///EAAAAAAAAAAAn///EAAAAAAAAAAAr/"
"//EAAAAAAAAAAAz///AAAAAAAAAAAC///9AAAAAAAAAAFd///6AAAAAAAAC//////iAAAAAAAAC/////ogAAAAAAAAC/////1QAAAAAAAAC//////0AAAAAA"
"AAAAFd///7AAAAAAAAAAAC///+AAAAAAAAAAAAz///EAAAAAAAAAAAr///EAAAAAAAAAAAn///EAAAAAAAAAAAn///EAAAAAAAAAAAn///IAAAAAAAAAAAj/"
"//UAAAAAAAAAAAf///1BAAAAAAAAAAP//////gAAAAAAAAC//////gAAAAAAAAAc/////gAAAAAAAAAAWt7//gAAAACv/xAAAACv/xAAAACv/xAAAACv/xAA"
"AACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAA"
"AACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAAAACv/xAA"
"AAC//+22EAAAAAAAAAC/////0wAAAAAAAAC//////QAAAAAAAAC//////1AAAAAAAAAAFM///5AAAAAAAAAAAC///7AAAAAAAAAAAA7//8AAAAAAAAAAAA3/"
"/8AAAAAAAAAAAA3//8AAAAAAAAAAAA3//8AAAAAAAAAAAA3//9AAAAAAAAAAAAz//+AAAAAAAAAAAAr///UAAAAAAAAAAAf///5iAAAAAAAAAAHf/////gAA"
"AAAAAAAY7////gAAAAAAAAA8/////gAAAAAAAALv/////gAAAAAAAAj///5iAAAAAAAAAAv///UAAAAAAAAAAA3//+AAAAAAAAAAAA3//9AAAAAAAAAAAA3/"
"/8AAAAAAAAAAAA3//8AAAAAAAAAAAA7//8AAAAAAAAAAAC///7AAAAAAAAAAE7///6AAAAAAAAC//////2AAAAAAAAC//////RAAAAAAAAC/////0wAAAAAA"
"AAC///63EAAAAAAAAAAAAAAAAAAAAAAAIAAAAABa3uyVEAAAAAfQAAAATf/////qYgE339AAAAX/////////////0AAABv/////////////QAAAG/7UgFI3/"
"////+RAAAAbUAAAAADe9/sggAAAAAxAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABP//+wAAAAAE///7AAAAAAT///sAAAAABP//+wAAAAAE///7AAAAAAT///sAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAB//+AAAAAAAJ//8QAAAAAAr//zAAAAAADP//UAAAAAAO//9gAAAAAB///4AAAAAAL///oAAAAAA///+wAAAAAE///7AAAAAA"
"T///sAAAAABP//+wAAAAAE///7AAAAAAT///sAAAAABP//+wAAAAAE///7AAAAAAT///sAAAAABP//+wAAAAAAKd/ZIAAAAABf///+QAAAAD/////+IAAACv"
"+zE7/5AAAA79EAAd/gAAAP+gAACv8AAADv0QAB3+AAAAr/sxO/+QAAAD/////+IAAAAF////5QAAAAADrv2SAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAACP//9wAAAI///3AAAAj///cAAACP//9wAAAI///3AAAAj///cAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAADv//8QAAAAAAAA7///EAAAAAAAAO///xAAAAAAAADv//8QAAAAAAAA7///EAAAAAAAAO///xAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAO///xAAAAAAAAD///8AAAAAAAAF///+AAAAAAAAHf//+QAAAAAAAc///+IAAAAAAAv///9gAAAAAACv///4AAAAAAAH////kAAAAAAAH///+gAA"
"AAAAAG///9EAAAAAAACf//9wAAAAAAAAn///YAAAAAAAAI///5AAAAF3AABf///4ICWe+AAAHv////////gAAAX////////4AAAATf//////+AAAAAFa3v7c"
"p0AAAAAAAAAADP/6EAAAAAAAAAAAAAr/+AAAAAAAAAAAAAAH//UAAAAAAAAAAAAABP/kAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA3/"
"///yAAAAAAAAAAAD/////4AAAAAAAAAAAJ/////9AAAAAAAAAAAO//////QAAAAAAAAABf//////kAAAAAAAAACv//////4QAAAAAAAAH///6v//9QAAAAAA"
"AAb///pf//+wAAAAAAAAz///UO///xAAAAAAAC///+AK///3AAAAAAAI///5AF///8AAAAAAAN///0AA7///MAAAAABP///gAAn///gAAAAACf//+QAAT///"
"4AAAAADv//9AAADv//9AAAAAX///4AAACf//+gAAAAv////////////hAAAB/////////////2AAAH/////////////7AAAM//////////////IAA///////"
"////////cACP///hAAAAAAr///0ADv//+QAAAAAAT///8wT///8wAAAAAADf//+Qr///wAAAAAAAB////gAAAAAAAALv/3AAAAAAAAAAAd/+UAAAAAAAAAAA"
"v/0wAAAAAAAAAACP/BAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADf//////////YAAA3//////////2AAAN//////////9gAADf//////////YAAA3/"
"/////////2AAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf/////////7AAAA3/////////+wAAAN//////////sAAA"
"Df/////////7AAAA3/////////+wAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAAAAAN///4AAAAAAAAAADf//+AAAAAAAAAAA3///gAAAAAAA"
"AAAN//////////+wAADf//////////sAAA3//////////7AAAN//////////+wAADf//////////sAAAAACv/8EAAAB//6AAAABf/3AAAAA+/1AAAAAAAAAA"
"AAAAAAAAAAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//"
"+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAN///4AAAA3///gAAADf//+AAAAAAAAAfugQAO"
"9gAAAAAAAAAAX//8EB/0AAAAAAAAAADP///Cf/EAAAAAAAAAAP+Rbv//kAAAAAAAAAAC/zACnuoQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"Df///4AAAAAL///1AAAN////4QAAAAv///UAAA3////5AAAAC///9QAADf////8gAAAL///1AAAN/////5AAAAv///UAAA3/////8gAAC///9QAADf/////6"
"AAAL///1AAAN//////8wAAv///UAAA3///r//7AAC///9QAADf//8+//9AAL///1AAAN///zb//8AAv///UAAA3///MN//9QC///9QAADf//8wb//8AL///1"
"AAAN///zAN//9Qv///UAAA3///MAX//9C///9QAADf//8wAM//9r///1AAAN///zAAT//+v///UAAA3///MAAL//////9QAADf//8wAAP//////1AAAN///z"
"AAAK//////UAAA3///MAAAP/////9QAADf//8wAAAK/////1AAAN///zAAAAL/////UAAA3///MAAAAJ////9QAADf//8wAAAAHv///1AAAAAAAAAACP/9IA"
"AAAAAAAAAAAAAF//sQAAAAAAAAAAAAAAPv+QAAAAAAAAAAAAAAAd/3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAEi97+23MAAAAA"
"AAAAAG3///////xQAAAAAAABv/////////+hAAAAAALv///////////RAAAAAc////////////+wAAAAn////6QQFb////9wAAAv////YAAAAH////4QAAj/"
"//+AAAAAAK////YAAM///+EAAAAAAv///6AAH///+gAAAAAADP///gAC////cAAAAAAAj///8ABP///1AAAAAAAH////IAT///9QAAAAAABv///yAE////UA"
"AAAAAAf///8gAv///3AAAAAAAI////AAH///+gAAAAAADP///gAAz///4QAAAAAC////oAAI////gAAAAACv///2AAAv////YAAAAH////4QAACf////pBAV"
"v////3AAAAHP////////////sAAAAALv///////////RAAAAAAHP/////////6EAAAAAAABt///////8UAAAAAAAAAAEi97+23MAAAAAAAAAAAAAAAP//2AA"
"AAAAAAAAAAAAHf/kAAAAAAAAAAAAAADP/SAAAAAAAAAAAAAACv+xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAN///4AAAAAO///3AAAA3/"
"//gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA"
"7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAA"
"Df//+AAAAADv//9wAAAM///4AAAAAO///2AAAAv///oAAAAB////UAAACf///gAAAAX///8wAAAF////YAAADP///gAAAAHv///4IBS////6AAAAAJ//////"
"//////MAAAAAHf//////////gAAAAAAD3/////////oAAAAAAAAa///////9YAAAAAAAAAAnre/tyVAAAAAAAAAAAG//cA3/8QAAAAAAAAAAb/9wDf/xAAAA"
"AAAAAABv/3AN//EAAAAAAAAAAG//cA3/8QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4"
"AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO//"
"/3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAA3///gAAAAA7///cAAADf//+AAAAADv//9wAAAN///4AAAAAO///3AAAAz/"
"//gAAAAA7///YAAAC///+gAAAAH///9QAAAJ///+AAAABf///zAAAAX///9gAAAM///+AAAAAe////ggFL////oAAAAAn///////////8wAAAAAd////////"
"//+AAAAAAAPf////////+gAAAAAAABr///////1gAAAAAAAAACet7+3JUAAAAAAAAAAAAAAI//0gAAAAAAAAAAX//SAAAAAAAAAAAu/9IAAAAAAAAAAB3/0g"
"AAAAAAAAAACv/RAAAAAAAAAAAH/8EAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABR6ze/uyVAAAAAADv///////+UAAAAA7/////////cAAAAO//////"
"////MAAADvtjEAJt///6AAAAowAAAAAe///gAAAAAAAAAAC///8gAAAAWb3v//////MAAAXf/////////0AABf//////////9AAB7///////////QABf///4"
"MQAL///0AAf///kAAADf//9AAH///5AAAG////QABv///2ETn////0AAHv//////////9AAAf//////8v///QAAAj/////ob///0AAAAOd/tpAC///9AAAAA"
"AAAAAALv/4AAAAAAAAAAAM//gAAAAAAAAAAAn/9wAAAAAAAAAABv/3AAAAAAAAAAAD//cAAAAAAAAAAAHf9wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABZzv7aYQAAAAAABt//////5wAAAAAK////////+wAAAAn/////////+QAABP///oISbv//9AAAz///QAAAP///wAAv///AAAAAz///EAX///////////"
"/0AH////////////9QCP////////////YAf////////////2AF///5AAAAAAAAAAAv///QAAAAAAAAAADP//+AAAAAAChwAAT///+0EBJYz/gAAAn///////"
"///4AAAAr/////////+AAAAAbf////////gAAAAABZze/ty4UwAAAAAAAd//oAAAAAv/+QAAAAB//5AAAAAE//kAAAAALv+AAAAAAM/4AAAAAAAAAAAAAAAA"
"AAAAAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAA"
"L///wAAAAC///8AAAAAv///AAAAAL///wAAAAC///8AAAAAv///AAAAAL///wAAAAAAAAI7pIAH/QAAAAAAACP//9xb/MAAAAAAADv/////+AAAAAAAAL/cX"
"7//4AAAAAAAAT/EAKu6QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC///8ADje7ZIAAAAC///8CP////5QAAAC///8r//////yAA"
"AC///////////6AAAC////////////EAAC////+zAp////QAAC////wAAAz///cAAC////QAAAj///gAAC///+AAAAf///gAAC///9AAAAf///gAAC///8AA"
"AAb///gAAC///8AAAAb///gAAC///8AAAAb///gAAC///8AAAAb///gAAC///8AAAAb///gAAC///8AAAAb///gAAC///8AAAAb///gAAC///8AAAAb///gA"
"AC///8AAAAb///gAAAAAAAAAAu//cAAAAAAAAAABz/9wAAAAAAAAAACv/3AAAAAAAAAAAG//YAAAAAAAAAAAP/9gAAAAAAAAAAAd/2AAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAWnO/ttyAAAAAAAH7//////6EAAAAAv////////9MAAACv/////////+IAAF////owF+///6AADP//+gAABf///zAC////IAAA"
"DP//9wBf///QAAAAf///sAf///sAAAAF///8AI///6AAAABf///QB///+wAAAAX///wAX///0AAAAH///7AC////IAAADP//9wAM///6AAAF////MABf///6"
"MBbv//+gAACv/////////+IAAAC/////////4wAAAAB+//////+hAAAAAAAWne/ttyAAAAAAAAAAAAAAr//RAAAAAAAAAAAG//wQAAAAAAAAAAA//8EAAAAA"
"AAAAAAHf/BAAAAAAAAAAAAv/wQAAAAAAAAAAAI/8EAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAX///oAAACf//9QAAX///oAAACf//9QAAX///oAAA"
"Cf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACv//9QAA"
"X///oAAAC///9QAAX///sAAAH///9QAAT///4QAAn///9QAAH////CAp////9QAADf//////////9QAAB///////////9QAAAd//////yv//9QAAAD3////6"
"Gf//9QAAAAF879pACf//9QAAAAA//6AK//QAAAAAAAA//6AK//QAAAAAAAA//6AK//QAAAAAAAA//6AK//QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAX///oAAACf//9QAAX///oAAACf//9QAAX///oAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAA"
"Cf//9QAAX///kAAACf//9QAAX///kAAACf//9QAAX///kAAACv//9QAAX///oAAAC///9QAAX///sAAAH///9QAAT///4QAAn///9QAAH////CAp////9QAA"
"Df//////////9QAAB///////////9QAAAd//////yv//9QAAAD3////6Gf//9QAAAAF879pACf//9QAAAACP////gAAAAAAACP////gAAAAAAACP////gAAA"
"AAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP//"
"//gAAAAAAACP////gAAAAAAACP////gAAAAAAABv////YAAAAAAABP////QAAAAAAAA/////IAAAAAAAAf////EAAAAAAAAO///+AAAAAAAAAM///8AAAAAA"
"AAAL///6AAAAAAAAAJ///5AAAAAAAAAH///3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACP////gAAAAAAACP////gAAAAAAACP////"
"gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAABJzv7JQAAAAAAAAABP//sAAAAAAAAALP/////7IAAA"
"AAAAAN//8gAAAAAAAAPv///////iAAAAAAAH//+AAAAAAAAAHv////////0QAAAAAC7//RAAAAAAAACP//+yA8///3AAAAAAr//1AAAAAAAAAO///QAAHv//"
"0AAAAAT//7AAAAAAAAAE///2AAAI///yAAAADP//IAAAAAAAAAb///MAAAX///QAAAB///gAAAAAAAAAB///8QAAA///9gAAAe//0QAAAAAAAAAH///yAAAD"
"///1AAAK//9QAAAAAAAAAAb///MAAAX///QAAE//+wAAAAAAAAAAA///9gAACP//8gAAz//yAAAAAAAAAAAA7//9AAAe///QAAf//4AAAAAAAAAAAACP//+y"
"A8///3AAHv/9EAAAAAAAAAAAAB3////////8EACv//UAAAAAAAAAAAAAA+///////+IABP//sAAAAAAAAAAAAAAALP/////7IAAM//8gAAAAAAAAAAAAAAAA"
"Sd7+yUAAAH//+AAAA4zv7ZUAAAAAAAAAAAAAAAAB7//RAAGv/////9MAAAAAAAAAAAAAAAr//1AALf///////1AAAAAAAAAAAAAAT//7AADP////////4gAA"
"AAAAAAAAAADP//IABv///UAq///6AAAAAAAAAAAAB///gAAM///iAADP//8QAAAAAAAAAAAe//0QAB///6AAAG///1AAAAAAAAAAAK//9QAAT///YAAAL///"
"gAAAAAAAAAAE//+wAABf//9QAAAf//+QAAAAAAAAAAz//yAAAF///1AAAB///5AAAAAAAAAAb//4AAAAT///YAAAL///gAAAAAAAAAHv/9EAAAAf//+QAABf"
"//9QAAAAAAAACf//UAAAAAz//+IAAM///xAAAAAAAAA///sAAAAABv///DAq///6AAAAAAAAAM//8gAAAAAAz////////+IAAAAAAAAG//+AAAAAAAAt////"
"///+QAAAAAAAAB7//RAAAAAAAAGv/////8MAAAAAAAAAn//1AAAAAAAAAAOM7+2VAAAAAAAAAACf///yAAAAAAAAP///+QAAAAAAAAz///8gAAAAAAAF////"
"kAAAAAAAAN////MAAAAAAABf///7AAAAAAAADP///1AAAAAAAAT////hAAAAAAAAr///+gAAAAAAAB7///9QAAAAAAAG////8QAAAAAAAK////sAAAAAAAAO"
"////gAAAAAAAA/////UAAAAAAABv////IAAAAAAACf///+AAAAAAAAC////9AAAAAAAADf///7AAAAAAAAD////6AAAAAAAAD////5AAAAAAAAH////5AAAA"
"AAAAD////5AAAAAAAAD////6AAAAAAAADf///7AAAAAAAAC////9AAAAAAAACf///+AAAAAAAABv////IAAAAAAAA/////UAAAAAAAAO////gAAAAAAAAK//"
"//sAAAAAAAAG////8QAAAAAAAB////9QAAAAAAAAr///+QAAAAAAAAT////gAAAAAAAADP///1AAAAAAAABf///7AAAAAAAAAN////MAAAAAAAAF////kAAA"
"AAAAAAz///8QAAAAAAAAP///+QAAAAAAAACf///yAAAAAe///6AAAAAAAAAI////QAAAAAAAAB7///wAAAAAAAAAn///9QAAAAAAAAL////QAAAAAAAAC///"
"/2AAAAAAAABf///8AAAAAAAAAO////QAAAAAAAAJ////oAAAAAAAAE////8QAAAAAAAA7///9gAAAAAAAAv///+gAAAAAAAAf////gAAAAAAAAT////zAAAA"
"AAAAH////3AAAAAAAADv///6AAAAAAAADP///8AAAAAAAAC////+AAAAAAAACv////AAAAAAAACf////AAAAAAAACf////EAAAAAAACf////AAAAAAAACv//"
"//AAAAAAAAC////+AAAAAAAADP///8AAAAAAAADv///6AAAAAAAAL////3AAAAAAAAT////0AAAAAAAAf////gAAAAAAAAv///+wAAAAAAAA7///9gAAAAAA"
"AF////8QAAAAAAAJ////oAAAAAAAAO////QAAAAAAABf///8AAAAAAAAC////2AAAAAAAAL////QAAAAAAAAn///9QAAAAAAAB7///wAAAAAAAAI////QAAA"
"AAAAAe///6AAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAA"
"AAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+"
"AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAL//////////////////6AAAAAAL/"
"/////////////////6AAAAAAL//////////////////6AAAAAAL//////////////////6AAAAAAL//////////////////6AAAAAAAAAAAAAAb//+AAAAAA"
"AAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAA"
"b//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAA"
"AAAAAAAAAAb//+AAAAAAAAAAAAAAAAAAAAAAb//+AAAAAAAAAAAAAABf////wAAAAAX////8AAAAAF/////AAAAABf////wAAAAAX////8AAAAAF/////AAA"
"AABf////sAAAAAj////0AAAAAM////kAAAAAH////RAAAAAF////QAAAAACf//+QAAAAAA3//9EAAAAAAv//9AAAAAAAb//5AAAAAAAAj////////5AACP//"
"//////kAAI////////+QAAj////////5AACP////////kAAI////////+QAAj////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAF/////AAAAABf////wAAAAAX////8AAAAAF////"
"/AAAAABf////wAAAAAX////8AAAAAF/////AAAAABf////wAAAAAX////8AAAAAAAAAABf//oAAAAAAAr//1AAAAAAAO//8QAAAAAAT//7AAAAAAAJ//9gAA"
"AAAADf//EAAAAAAD///AAAAAAACP//cAAAAAAA3//yAAAAAAAv//0AAAAAAAf//4AAAAAAAL//8wAAAAAAH//+AAAAAAAG//+QAAAAAACv//QAAAAAAB7//g"
"AAAAAABf//oAAAAAAAn//1AAAAAAAO//8QAAAAAAT//7AAAAAAAI//9gAAAAAADf//IAAAAAAD///AAAAAAAB///cAAAAAAAz//zAAAAAAAv//0AAAAAAAb/"
"/4AAAAAAAL//9AAAAAAAH//+AAAAAAAF//+QAAAAAACv//UAAAAAAA7//gAAAAAABP//oAAAAAAAn//2AAAAAAAO//8QAAAAAAP//7AAAAAAAI//9wAAAAAA"
"Df//IAAAAAAAAAAAAAAVnO/+yVEAAAAAAAAAAAAY7//////+gQAAAAAAAAAD3/////////0wAAAAAAAATv//////////5AAAAAAAA+////////////4wAAAA"
"AAz/////////////wAAAAABv////+0EUv/////YAAAAA7////7AAAAv////+AAAABf////8gAAAC/////1AAAAr////7AAAAAL////+gAAAP////9wAAAAB/"
"////8AAAP/////QAAAAAT/////MAAG/////xAAAAAC/////2AACP////8AAAAAAP////+AAAn////+AAAAAADv////oAAK/////QAAAAAA3////6AAC/////"
"0AAAAAAN////+wAAz////9AAAAAADf////wAAL/////QAAAAAA3////7AACv////0AAAAAAO////+gAAn////+AAAAAADv////oAAI/////wAAAAAA/////4"
"AABv////8gAAAAAv////9gAAP/////QAAAAAT/////MAAA/////3AAAAAH/////wAAAK////+wAAAAC/////sAAABf////8gAAAC/////1AAAADv////sAAA"
"C/////4AAAAAb/////xBFM/////3AAAAAAz/////////////wAAAAAAD7////////////jAAAAAAAE////////////QAAAAAAAAD3/////////0wAAAAAAAA"
"ABjv//////6BAAAAAAAAAAAAFZzv/slRAAAAAAAAAAAAAlnf////8wAAAAAAAAABWd////////MAAAAAAAAADP/////////zAAAAAAAAAAz/////////8wAA"
"AAAAAAAM//////////MAAAAAAAAADP/////////zAAAAAAAAAAz//qYv////8wAAAAAAAAALpiAAD/////MAAAAAAAAAAAAAAA/////zAAAAAAAAAAAAAAAP"
"////8wAAAAAAAAAAAAAAD/////MAAAAAAAAAAAAAAA/////zAAAAAAAAAAAAAAAP////8wAAAAAAAAAAAAAAD/////MAAAAAAAAAAAAAAA/////zAAAAAAAA"
"AAAAAAAP////8wAAAAAAAAAAAAAAD/////MAAAAAAAAAAAAAAA/////zAAAAAAAAAAAAAAAP////8wAAAAAAAAAAAAAAD/////MAAAAAAAAAAAAAAA/////z"
"AAAAAAAAAAAAAAAP////8wAAAAAAAAAAAAAAD/////MAAAAAAAAAAAAAAA/////zAAAAAAAAAAAAAAAP////8wAAAAAAAAAAAAAAD/////MAAAAAAAAAAAAA"
"AA/////zAAAAAAAAAAAAAAAP////8wAAAAAAAAAJ///////////////QAAAACf//////////////0AAAAAn//////////////9AAAAAJ///////////////Q"
"AAAACf//////////////0AAAAAn//////////////9AAAAAAAUeb3v/tuEAAAAAAAAAAOM/////////9cAAAAAAABP////////////0wAAAAAAT/////////"
"////4wAAAAAE//////////////4gAAAABP//////////////oAAAAAT//9lSECXP//////EAAAAE/6QAAAAACP/////2AAAABJIAAAAAAACv////+QAAAAAA"
"AAAAAAAAP/////sAAAAAAAAAAAAAAA/////7AAAAAAAAAAAAAAAO////+wAAAAAAAAAAAAAAH/////gAAAAAAAAAAAAAAG/////0AAAAAAAAAAAAAADP////"
"0AAAAAAAAAAAAAAI/////2AAAAAAAAAAAAAAb/////wAAAAAAAAAAAAABv/////iAAAAAAAAAAAAAG/////+MAAAAAAAAAAAAAf/////5AAAAAAAAAAAAAB/"
"/////kAAAAAAAAAAAAAI/////+MAAAAAAAAAAAAAn/////4wAAAAAAAAAAAACf/////SAAAAAAAAAAAAAK/////9IAAAAAAAAAAAAAr/////wQAAAAAAAAAA"
"AAG//////BAAAAAAAAAAAAAb/////8EAAAAAAAAAAAABz/////sQAAAAAAAAAAAABf///////////////wAAAAX///////////////8AAAAF////////////"
"////AAAABf///////////////wAAAAX///////////////8AAAAF////////////////AAAAAAAAN6ze/u25YQAAAAAAAAAVrv////////+0AAAAAAAAf///"
"/////////6EAAAAAAH/////////////8AAAAAAB//////////////4AAAAAAf//////////////gAAAAAH/9ljEAJJ//////9AAAAAB5MAAAAAAD7/////cA"
"AAAAAAAAAAAAAG/////4AAAAAAAAAAAAAAAv////+AAAAAAAAAAAAAAAL/////UAAAAAAAAAAAAAAG/////yAAAAAAAAAAAAAAPv////oAAAAAAAAAAAASWf"
"/////RAAAAAAAAA//////////8IAAAAAAAAAP////////8UAAAAAAAAAAD////////2CAAAAAAAAAAA//////////5EAAAAAAAAAP//////////8EAAAAAAA"
"AD///////////8AAAAAAAAAAAAElnv/////2AAAAAAAAAAAAAAGv/////AAAAAAAAAAAAAAADP////8QAAAAAAAAAAAAAAf/////QAAAAAAAAAAAAAAF////"
"/1AAAAAAAAAAAAAAB/////9AAAAAAAAAAAAAAAz/////IAAADHIAAAAAAAGv/////gAAAA7/2WQhASSO//////kAAAAO///////////////zAAAADv//////"
"////////cAAAAA7/////////////+AAAAAAO/////////////lAAAAAADv///////////HEAAAAAAAE1irze7+7bliAAAAAAAAAAAAAAAAAM//////IAAAAA"
"AAAAAAAAf//////yAAAAAAAAAAAAA///////8gAAAAAAAAAAAAz///////IAAAAAAAAAAAB////////yAAAAAAAAAAAC////////8gAAAAAAAAAAC///////"
"//IAAAAAAAAAAH///9/////yAAAAAAAAAALv//9P////8gAAAAAAAAAL///5H/////IAAAAAAAAAb///0R/////yAAAAAAAAAu///0Af////8gAAAAAAAAv/"
"//kAH/////IAAAAAAABv///hAB/////yAAAAAAAB7///UAAf////8gAAAAAACv//+gAAH/////IAAAAAAF///+EAAB/////yAAAAAAHv//9gAAAf////8gAA"
"AAAK///7AAAAH/////IAAAAAX///4gAAAB/////yAAAAAN///2AAAAAf////8gAAAADv//wAAAAAH/////IAAAAA7/////////////////0AAO//////////"
"///////9AADv/////////////////QAA7/////////////////0AAO/////////////////9AADv/////////////////QAAAAAAAAAAAB/////yAAAAAAAA"
"AAAAAAAf////8gAAAAAAAAAAAAAAH/////IAAAAAAAAAAAAAAB/////yAAAAAAAAAAAAAAAf////8gAAAAAAAAAAAAAAH/////IAAAAAAC//////////////"
"YAAAAAAv/////////////2AAAAAAL/////////////9gAAAAAC//////////////YAAAAAAv/////////////2AAAAAAL/////////////9gAAAAAC////wA"
"AAAAAAAAAAAAAAAv///8AAAAAAAAAAAAAAAAL////AAAAAAAAAAAAAAAAC////wAAAAAAAAAAAAAAAAv///8AAAAAAAAAAAAAAAAL////Zzv7cpiAAAAAAAA"
"AC///////////7QAAAAAAAAv////////////kAAAAAAAL/////////////sAAAAAAC//////////////oAAAAAAv//////////////QAAAAAL/+3UhATff//"
"///8AAAAACxhAAAAAAGv/////zAAAAAAAAAAAAAAC/////9wAAAAAAAAAAAAAAP/////kAAAAAAAAAAAAAAA7////7AAAAAAAAAAAAAAAN/////AAAAAAAAA"
"AAAAAADv////sAAAAAAAAAAAAAAE/////5AAAAaBAAAAAAAAC/////9gAAAH/pMAAAAAAa//////IAAAB///2VIQE33/////+wAAAAf///////////////MA"
"AAAH//////////////9wAAAAB//////////////4AAAAAAf////////////+UAAAAAAAWe/////////9gQAAAAAAAAACaazu/t2nQAAAAAAAAAAAAAAABYve"
"/tuVEAAAAAAAAAAAGO////////tQAAAAAAAABu//////////9QAAAAAAAJ////////////UAAAAAAAr////////////1AAAAAACP////////////9QAAAAAD"
"//////1zEBJZ3/UAAAAADP////9gAAAAAAOlAAAAAF/////1AAAAAAAAAAAAAAC/////gAAAAAAAAAAAAAAC/////hAAAAAAAAAAAAAABv////oAAAAAAAAA"
"AAAAAAn////2AXve/chAAAAAAAAM////9I///////VAAAAAADv////7////////6EAAAAB///////////////7AAAAAf///////////////5AAAAL///////"
"/////////zAAAC///////nIBXP////+gAAAf//////MAAAHf////8QAAD/////+QAAAAX/////QAAA7/////UAAAAA/////2AAAM/////yAAAAAN////9wAA"
"Cf////8gAAAADP////cAAAb/////IAAAAA3////2AAAC/////1AAAAAP////9AAAAL////+QAAAAX/////EAAABf////8wAAAd////+wAAAADf////5yAVz/"
"////UAAAAAT//////////////AAAAAAAn////////////+IAAAAAAAr///////////4wAAAAAAAAj//////////CAAAAAAAAAAO////////WAAAAAAAAAAAA"
"A3ve/tuEAAAAAAAADv///////////////1AAAA7///////////////9QAAAO////////////////UAAADv///////////////1AAAA7///////////////9Q"
"AAAO////////////////IAAAAAAAAAAAAAAe////+gAAAAAAAAAAAAAAb/////MAAAAAAAAAAAAAAN////+wAAAAAAAAAAAAAAX/////QAAAAAAAAAAAAAAL"
"/////QAAAAAAAAAAAAAAP/////YAAAAAAAAAAAAAAK/////gAAAAAAAAAAAAAAL/////cAAAAAAAAAAAAAAI/////hAAAAAAAAAAAAAAHv////kAAAAAAAAA"
"AAAAAG/////yAAAAAAAAAAAAAADf////oAAAAAAAAAAAAAAE/////0AAAAAAAAAAAAAAC/////wAAAAAAAAAAAAAAD/////1AAAAAAAAAAAAAACf////0AAA"
"AAAAAAAAAAAB/////3AAAAAAAAAAAAAACP////4QAAAAAAAAAAAAAA7////4AAAAAAAAAAAAAABv////8gAAAAAAAAAAAAAA3////6AAAAAAAAAAAAAABP//"
"//8wAAAAAAAAAAAAAAv////7AAAAAAAAAAAAAAA/////9QAAAAAAAAAAAAAAn////9AAAAAAAAAAAAAAAf////9gAAAAAAAAAAAAAAf////+EAAAAAAAAAAA"
"AAAO////+AAAAAAAAAAAAAAAAAJpve/+25YgAAAAAAAAAAS/////////+0AAAAAAAACv///////////5AAAAAAAL/////////////7AAAAAAf///////////"
"///2AAAAAN///////////////QAAAAP/////+TETn/////8wAAAF/////1AAAAX/////UAAAB/////0AAAAA7////2AAAAb////7AAAAAM////9QAAAD////"
"/QAAAADv////IAAAAN////9QAAAG/////AAAAABf////+TETn/////QAAAAACP////////////9wAAAAAABe///////////lAAAAAAAAAW3////////GAAAA"
"AAAAAAS/////////+0AAAAAAAAG////////////6EAAAAAAd/////////////9EAAAAAv////+gxE37////7AAAABf////4wAAAD7////0AAAAv////3AAAA"
"AI////+gAAAO////8gAAAAA/////4AAAL/////AAAAAAH/////EAAD/////wAAAAAB/////yAAAv////8gAAAAA/////8QAAD/////cAAAAAj/////AAAAz/"
"///+MAAAA+/////AAAAI/////+cwAn7/////gAAAAv///////////////yAAAACP//////////////gAAAAACv////////////+gAAAAAACf///////////5"
"AAAAAAAAA6/////////6MAAAAAAAAAABab3v/tuWEAAAAAAAAAAAAEjN7+2nIAAAAAAAAAAAAX7///////owAAAAAAAAAD3/////////9wAAAAAAAAX/////"
"//////+QAAAAAAA+////////////9wAAAAAA3/////////////8gAAAABv/////EECf/////wAAAAA3////8AAAAT/////QAAAAv////9AAAAAr////6AAAA"
"b////+AAAAAG/////xAAAI/////AAAAAA/////9AAACf////sAAAAAP/////cAAAn////8AAAAAD/////6AAAI/////gAAAABv/////QAABv////8wAAAAr/"
"////4AAAL/////wAAABP//////AAAAz/////xBAn7//////wAAAF////////////////8QAAAL////////////////AAAAAc///////////////gAAAAAb//"
"///////f////0AAAAAAG3//////nX////7AAAAAAAAWc7+2mEH////+AAAAAAAAAAAAAAAC/////QAAAAAAAAAAAAAAC/////xAAAAAAAAAAAAAACf////oA"
"AAAAAAAAAAAAAG/////0AAAAAFkwAAAAAAf/////sAAAAABv/YUhATff/////yAAAAAAb/////////////YAAAAAAG////////////+QAAAAAABv////////"
"///4AAAAAAAAb//////////+UAAAAAAAAAbP///////+gQAAAAAAAAAAAmnO7+24QAAAAAAAAAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QA"
"AAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QAAAAADf////QA"
"AAAADf////QAAAAAAAAAAAAAAAAAAAAAAAOZAAAAAAAAAAAAAAAAAAAAAAJ9/6AAAAAAAAAAAAAAAAAAAAFs///6AAAAAAAAAAAAAAAAAAFb/////6AAAAAA"
"AAAAAAAAAABJ7//////6AAAAAAAAAAAAAAA43////////nAAAAAAAAAAAAAnz////////6UQAAAAAAAAAAAWv////////7YQAAAAAAAAAAAFr////////7YQ"
"AAAAAAAAAAADnv///////8YQAAAAAAAAAAAAHf///////8cgAAAAAAAAAAAAAAL//////8cgAAAAAAAAAAAAAAAAL////9ggAAAAAAAAAAAAAAAAAAL////8"
"cgAAAAAAAAAAAAAAAAAAL//////8cgAAAAAAAAAAAAAAAAHf///////8YQAAAAAAAAAAAAAAADnv///////7YQAAAAAAAAAAAAAAAFr////////7YQAAAAAA"
"AAAAAAAAAWv////////6UQAAAAAAAAAAAAAAAnz////////6UQAAAAAAAAAAAAAAA43////////nAAAAAAAAAAAAAAAABJ7//////6AAAAAAAAAAAAAAAAAA"
"Fb/////6AAAAAAAAAAAAAAAAAAAAFs///6AAAAAAAAAAAAAAAAAAAAAAKN/6AAAAAAAAAAAAAAAAAAAAAAAAOZAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAs"
"YQAAAAAAAAAAAAAAAAAAAAAAAv/6UAAAAAAAAAAAAAAAAAAAAAAv///pQAAAAAAAAAAAAAAAAAAAAv/////YMAAAAAAAAAAAAAAAAAAv///////HIAAAAAAA"
"AAAAAAAAAc////////+2EAAAAAAAAAAAAAAAJ9////////6kAAAAAAAAAAAAAAAAON////////6TAAAAAAAAAAAAAAAAON////////2CAAAAAAAAAAAAAAAA"
"Se////////xhAAAAAAAAAAAAAAAASe////////gAAAAAAAAAAAAAAAAASu//////oAAAAAAAAAAAAAAAAAAAWu////oAAAAAAAAAAAAAAAAAAASe////oAAA"
"AAAAAAAAAAAAAASe//////oAAAAAAAAAAAAAAASe////////gAAAAAAAAAAAAAON////////xhAAAAAAAAAAAAON////////2CAAAAAAAAAAAAON////////"
"6TAAAAAAAAAAAAJ8////////6lAAAAAAAAAAAAAc////////+2EAAAAAAAAAAAAAAv///////HIAAAAAAAAAAAAAAAAv/////YMAAAAAAAAAAAAAAAAAAv//"
"/pQAAAAAAAAAAAAAAAAAAAAv/7UAAAAAAAAAAAAAAAAAAAAAAsYQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAVm97+3JUQAAAAAAAn"
"z////////oEAAAAADP//////////0gAAAADP///////////iAAAADP///////////6AAAADP////////////IAAADP/8hCAm3/////YAAADPpAAAAAHf////"
"kAAACUAAAAAACP////oAAAAAAAAAAAB/////oAAAAAAAAAAACf////gAAAAAAAAAAALv////QAAAAAAAAAAAv////+AAAAAAAAAAAL/////3AAAAAAAAAAG/"
"////+wAAAAAAAAABz/////wQAAAAAAAAAc/////8EAAAAAAAAACv////+xAAAAAAAAAAX/////sAAAAAAAAAAAz////8EAAAAAAAAAAB/////0AAAAAAAAAA"
"AC/////wAAAAAAAAAAAD/////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD/////gAAAAAAAAAAAD/////gAAAA"
"AAAAAAAD/////gAAAAAAAAAAAD/////gAAAAAAAAAAAD/////gAAAAAAAAAAAD/////gAAAAAAAAAAAD/////gAAAAAAAAAAAD/////gAAAAAAAAAAAAAACP"
"//////IAAAAAAAAAAAAAAADf//////gAAAAAAAAAAAAAAAT///////0AAAAAAAAAAAAAAAr///////8wAAAAAAAAAAAAAB7///////+QAAAAAAAAAAAAAG//"
"///////gAAAAAAAAAAAAAL/////////1AAAAAAAAAAAAAv/////////6AAAAAAAAAAAAB/////z/////EAAAAAAAAAAADP////W/////YAAAAAAAAAAAP///"
"//Fv////wAAAAAAAAAAAj////6Af////8gAAAAAAAAAA7////1AL////+AAAAAAAAAAE/////xAG/////QAAAAAAAAAK////+gAB/////0AAAAAAAAAe////"
"9QAAv////5AAAAAAAABv////8QAAb////+EAAAAAAAC/////sAAAL/////UAAAAAAAL/////UAAADP////sAAAAAAAf/////EAAAB/////8QAAAAAA3////7"
"AAAAAv////9wAAAAAD/////2AAAAAM/////AAAAAAJ/////////////////zAAAAAO/////////////////4AAAABf/////////////////9AAAACv//////"
"////////////QAAAH///////////////////oAAAb///////////////////4QAAz////9AAAAAAAABP////9QAC/////4AAAAAAAAAN////+wAI/////yAA"
"AAAAAAAI/////yAN/////AAAAAAAAAAD/////3BP////9wAAAAAAAAAA3////8Cf////8gAAAAAAAAAAf/////MAAM/////////u25YQAAAAAAAADP//////"
"///////EAAAAAAAAz//////////////6EAAAAAAM///////////////7AAAAAADP///////////////2AAAAAAz////////////////QAAAAAM/////QAAAk"
"z/////8wAAAADP////0AAAAAv/////UAAAAAz////9AAAAAF/////2AAAAAM/////QAAAAA/////9gAAAADP////0AAAAAX/////QAAAAAz////9AAAAAL//"
"///xAAAAAM/////QAAAUv/////kAAAAADP///////////////RAAAAAAz//////////////9IAAAAAAM//////////////kAAAAAAADP//////////////sg"
"AAAAAAz///////////////5AAAAAAM////////////////4gAAAADP////0AAAAm3/////sAAAAAz////9AAAAABv/////MAAAAM/////QAAAAAD/////4AA"
"AADP////0AAAAAAO////+gAAAAz////9AAAAAADf////wAAAAM/////QAAAAAA7////8AAAADP////0AAAAAA/////+wAAAAz////9AAAAABv/////kAAAAM"
"/////QAAACbf/////1AAAADP////////////////4QAAAAz////////////////2AAAAAM////////////////oAAAAADP//////////////+QAAAAAAz///"
"//////////+jAAAAAAAM/////////+7bhRAAAAAAAAAAAAAAAEis7v7clzAAAAAAAAAAAAOe/////////pMAAAAAAAACr////////////6AAAAAAAG7/////"
"////////wAAAAAAI///////////////AAAAAAI///////////////8AAAAAG///////pUhATad//wAAAAC7/////+iAAAAAABb/AAAAAr/////9wAAAAAAAA"
"BJAAAAL/////+QAAAAAAAAAAAAAACP/////RAAAAAAAAAAAAAAAN/////2AAAAAAAAAAAAAAAC/////+EAAAAAAAAAAAAAAAX/////sAAAAAAAAAAAAAAACP"
"////+AAAAAAAAAAAAAAAAJ/////1AAAAAAAAAAAAAAAAr/////QAAAAAAAAAAAAAAACv////9AAAAAAAAAAAAAAAAK/////0AAAAAAAAAAAAAAAAn/////UA"
"AAAAAAAAAAAAAACP////9wAAAAAAAAAAAAAAAF/////7AAAAAAAAAAAAAAAAL/////4QAAAAAAAAAAAAAAAN/////2AAAAAAAAAAAAAAAAj/////0QAAAAAA"
"AAAAAAAAAv/////5AAAAAAAAAAAAAAAAr/////9wAAAAAAAABJAAAAAu//////ogAAAAAAS/wAAAAAb//////+lSEBNZ3//AAAAAAI///////////////8AA"
"AAAACP//////////////wAAAAAAAbv/////////////AAAAAAAACv////////////6AAAAAAAAADrv////////6TAAAAAAAAAAAASKzv/tynMAAAAAAAz///"
"///+7cuoYwAAAAAAAAAAAM/////////////pQAAAAAAAAADP//////////////swAAAAAAAAz///////////////+AAAAAAAAM////////////////+hAAAA"
"AADP////////////////+wAAAAAAz////9AAEjav//////+AAAAAAM/////QAAAAAp//////9AAAAADP////0AAAAAAF//////0AAAAAz////9AAAAAAAG//"
"////UAAAAM/////QAAAAAAAK/////7AAAADP////0AAAAAAAA//////xAAAAz////9AAAAAAAADP////9QAAAM/////QAAAAAAAAj/////gAAADP////0AAA"
"AAAAAF/////5AAAAz////9AAAAAAAABP////+wAAAM/////QAAAAAAAAP/////sAAADP////0AAAAAAAAD/////7AAAAz////9AAAAAAAABP////+wAAAM//"
"///QAAAAAAAAX/////kAAADP////0AAAAAAAAI/////3AAAAz////9AAAAAAAADP////9AAAAM/////QAAAAAAAD//////EAAADP////0AAAAAAACv////+w"
"AAAAz////9AAAAAAAG//////UAAAAM/////QAAAAAAb//////QAAAADP////0AAAAAKf//////QAAAAAz////9AAEjav//////+AAAAAAM//////////////"
"///7AAAAAADP////////////////oQAAAAAAz///////////////+AAAAAAAAM//////////////+zAAAAAAAADP////////////6TAAAAAAAAAAz//////+"
"7cuoYwAAAAAAAAAAAM//////////////+AAAAAz//////////////4AAAADP//////////////gAAAAM//////////////+AAAAAz//////////////4AAAA"
"DP//////////////gAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAA"
"AAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz/////////////+gAAAADP/////////////6AAAAAM//////////////oAAAAAz///////////"
"//+gAAAADP/////////////6AAAAAM//////////////oAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AA"
"AAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz///"
"////////////EAAADP//////////////8QAAAM///////////////xAAAAz///////////////EAAADP//////////////8QAAAM///////////////xAAAA"
"z//////////////4AAAADP//////////////gAAAAM//////////////+AAAAAz//////////////4AAAADP//////////////gAAAAM//////////////+A"
"AAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAA"
"AAAAAAAAz////9AAAAAAAAAAAAAADP/////////////6AAAAAM//////////////oAAAAAz/////////////+gAAAADP/////////////6AAAAAM////////"
"//////oAAAAAz/////////////+gAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM////"
"/QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM"
"/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAAAAAAAAADes3v/tyoUg"
"AAAAAAAAAAAAAo7//////////ZMAAAAAAAAAAZ//////////////0QAAAAAAAF7///////////////IAAAAAAAf////////////////yAAAAAAB/////////"
"////////8gAAAAAF///////7cyESNYv///IAAAAALv/////7MAAAAAAAFs/yAAAAAK//////kAAAAAAAAAAEsgAAAAL/////+gAAAAAAAAAAAAAAAAAI////"
"/9EAAAAAAAAAAAAAAAAADf////9gAAAAAAAAAAAAAAAAAC/////+EAAAAAAAAAAAAAAAAABf////+wAAAAAAAAAAAAAAAAAAj/////cAAAAAAAAAAAAAAAAA"
"AJ/////1AAAAAAAAAAAAAAAAAACv////9AAAAAAv////////UAAAr/////QAAAAAL////////1AAAK/////0AAAAAC////////9QAACf////9QAAAAAv////"
"////UAAAj/////cAAAAAL////////1AAAF/////7AAAAAC////////9QAAAv/////gAAAAAAAADP////UAAADf////9gAAAAAAAAz////1AAAAj/////0AAA"
"AAAAAM////9QAAAC//////gAAAAAAADP////UAAAAK//////cAAAAAAAz////1AAAAAu//////ogAAAAAM////9QAAAABv//////+mMQEkjv////UAAAAACP"
"/////////////////1AAAAAACP////////////////9QAAAAAABu////////////////UAAAAAAAAr//////////////tQAAAAAAAAADrv/////////7cgAA"
"AAAAAAAAAABIrO/+3bl0EAAAAAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAA"
"AG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM//"
"///QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG////"
"/0AAAAAM///////////////////0AAAAAM///////////////////0AAAAAM///////////////////0AAAAAM///////////////////0AAAAAM////////"
"///////////0AAAAAM///////////////////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAA"
"AM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG"
"/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM////"
"/QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAAAAAG/////0AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP"
"////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AA"
"AAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP//"
"//0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAAAADP////0AAAAAAAz////9"
"AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9"
"AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9"
"AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9AAAAAAAM/////QAAAAAADP////0AAAAAAAz////9"
"AAAAAAAM/////QAAAAAADP////0AAAAAAAz////8AAAAAAAO////+wAAAAAAL/////oAAAAAAI/////3AAAAAAT/////8wAAABOf/////9AAAJ////////9g"
"AACf///////7AAAAn///////0QAAAJ//////+hAAAACf////+1AAAAAAn/7cliAAAAAAAAAAz////9AAAAAAAD7/////wQAAAM/////QAAAAAAPv/////BAA"
"AADP////0AAAAAA+/////8EAAAAAz////9AAAAAD7/////wQAAAAAM/////QAAAAPv/////BAAAAAADP////0AAAA+/////8EAAAAAAAz////9AAAE7/////"
"wQAAAAAAAM/////QAATv/////BAAAAAAAADP////0ABO/////8EAAAAAAAAAz////9AE7/////wQAAAAAAAAAM/////QTv/////BAAAAAAAAAADP////1O//"
"///8EAAAAAAAAAAAz////+7/////wQAAAAAAAAAAAM///////////BAAAAAAAAAAAADP/////////8EAAAAAAAAAAAAAz/////////wQAAAAAAAAAAAAAM//"
"///////6AAAAAAAAAAAAAADP/////////5AAAAAAAAAAAAAAz//////////5AAAAAAAAAAAAAM///////////5AAAAAAAAAAAADP////7//////5AAAAAAAA"
"AAAAz////9T//////5AAAAAAAAAAAM/////QT//////5AAAAAAAAAADP////0AT//////5AAAAAAAAAAz////9AAT//////5AAAAAAAAAM/////QAAT/////"
"/5AAAAAAAADP////0AAAT//////5AAAAAAAAz////9AAAAT//////4AAAAAAAM/////QAAAAT//////4AAAAAADP////0AAAAAX//////4AAAAAAz////9AA"
"AAAAX//////4AAAAAM/////QAAAAAAX//////4AAAADP////0AAAAAAAX//////4AAAAz////9AAAAAAAAX//////4AAAM/////QAAAAAAAAAAAADP////0A"
"AAAAAAAAAAAAz////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAAAAAAAAAAz////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAA"
"AAAAAAAAz////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAAAAAAAAAAz////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAAAAAA"
"AAAAz////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAAAAAAAAAAz////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAAAAAAAAAA"
"z////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAAAAAAAAAAz////9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP////0AAAAAAAAAAAAAz///"
"/9AAAAAAAAAAAAAM/////QAAAAAAAAAAAADP//////////////8QAAz///////////////EAAM///////////////xAADP//////////////8QAAz///////"
"////////EAAM///////////////xAADP//////cAAAAAAAAAr//////4AAAAAM///////QAAAAAAAAH///////gAAAAAz///////QAAAAAAAB///////+AAA"
"AADP//////+gAAAAAAAN///////4AAAAAM////////IAAAAAAF////////gAAAAAz///////9wAAAAAAv///////+AAAAADP///////9AAAAAAL////////4"
"AAAAAM////////9QAAAACP////////gAAAAAz////////7AAAAAe////////+AAAAADP////7///8gAAAG////7////4AAAAAM////+P///4AAAAz///2v//"
"//gAAAAAz////2r///4AAAP///96////+AAAAADP////ZP///2AACv///xr////4AAAAAM////9g3///wAAf///5Cv////gAAAAAz////2B////zAH////MK"
"////+AAAAADP////YB7///kA3///wAr////4AAAAAM////9gCf///hT///9gCv////gAAAAAz////2AD////a////hAK////+AAAAADP////YADP///f///4"
"AAr////4AAAAAM////9gAG////////IACv////gAAAAAz////2AADv//////sAAK////+AAAAADP////YAAI//////9QAAr////4AAAAAM////9gAAL/////"
"/QAACv////gAAAAAz////2AAAL/////3AAAK////+AAAAADP////YAAAX/////EAAAr////4AAAAAM////9gAAAN////oAAACv////gAAAAAz////2AAAAf/"
"//9AAAAK////+AAAAADP////YAAAAf///AAAAAr////4AAAAAM////9gAAAAAAAAAAAACv////gAAAAAz////2AAAAAAAAAAAAAK////+AAAAADP////YAAA"
"AAAAAAAAAAr////4AAAAAM////9gAAAAAAAAAAAACv////gAAAAAz////2AAAAAAAAAAAAAK////+AAAAADP////YAAAAAAAAAAAAAr////4AAAAAM//////"
"IAAAAAAA7////0AAAAAM//////oAAAAAAA7////0AAAAAM//////8wAAAAAA7////0AAAAAM//////+wAAAAAA7////0AAAAAM///////zAAAAAA7////0AA"
"AAAM///////7AAAAAA7////0AAAAAM////////QAAAAA7////0AAAAAM////////wAAAAA7////0AAAAAM////////9QAAAA7////0AAAAAM/////////QAA"
"AA7////0AAAAAM/////////2AAAA7////0AAAAAM////+f///9AAAA7////0AAAAAM////9q////YAAA7////0AAAAAM////9i////4QAA7////0AAAAAM//"
"//9gn///9wAA7////0AAAAAM////9gHv///hAA7////0AAAAAM////9gCP///4AA7////0AAAAAM////9gAe///+EA7////0AAAAAM////9gAH////gA7///"
"/0AAAAAM////9gAB7///8g7////0AAAAAM////9gAAf///+Q7////0AAAAAM////9gAADf///y7////0AAAAAM////9gAABv///67////0AAAAAM////9gAA"
"AN/////////0AAAAAM////9gAAAF/////////0AAAAAM////9gAAAAz////////0AAAAAM////9gAAAAX////////0AAAAAM////9gAAAADP///////0AAAA"
"AM////9gAAAABP///////0AAAAAM////9gAAAAAL///////0AAAAAM////9gAAAAAD///////0AAAAAM////9gAAAAAAr//////0AAAAAM////9gAAAAAAP/"
"/////0AAAAAM////9gAAAAAACv/////0AAAAAAAAAAADes7v7spzAAAAAAAAAAAAAAABff////////6BAAAAAAAAAAAABu///////////+cAAAAAAAAAABv/"
"/////////////CAAAAAAAAAc///////////////9IAAAAAAAHP////////////////0QAAAAAAn//////pQgFI7/////+wAAAAAE//////wgAAAAK//////2"
"AAAAAM/////8EAAAAAAL/////9AAAABP/////yAAAAAAAB7/////UAAACv////+QAAAAAAAAf/////sAAADv////8wAAAAAAAAH/////8QAAP/////0AAAAA"
"AAAAC/////9AAAb/////kAAAAAAAAACP////9wAAj/////cAAAAAAAAABf////+QAAn/////UAAAAAAAAABP////+wAAr/////QAAAAAAAAAA/////+wAAr/"
"////QAAAAAAAAAAv/////AAAr/////QAAAAAAAAAA/////+wAAn/////UAAAAAAAAAA/////+wAAj/////cAAAAAAAAABf////+QAAb/////kAAAAAAAAACP"
"////9wAAP/////0AAAAAAAAAC/////9AAADv////8wAAAAAAAAH/////8QAACv////+AAAAAAAAAf/////sAAABP/////yAAAAAAAB7/////UAAAAM/////8"
"EAAAAAAL/////9AAAAAE//////wgAAAAK//////2AAAAAAn//////pQgFI7/////+wAAAAAAHP////////////////0QAAAAAAAc///////////////9IAAA"
"AAAAABv//////////////CAAAAAAAAAABu///////////+cAAAAAAAAAAAABff////////6BAAAAAAAAAAAAAAADes7v/spzAAAAAAAAAAAAz/////////7c"
"pzAAAAAAAADP/////////////FAAAAAAAM//////////////+yAAAAAAz///////////////0gAAAADP///////////////9EAAAAM////////////////+A"
"AAAAz////9AAABSf/////+EAAADP////0AAAAAX/////9QAAAM/////QAAAAAJ/////5AAAAz////9AAAAAAT/////sAAADP////0AAAAAAv/////AAAAM//"
"///QAAAAAC/////8AAAAz////9AAAAAAT/////oAAADP////0AAAAACf////+QAAAM/////QAAAABf/////1AAAAz////9AAABOf/////+EAAADP////////"
"////////gAAAAM////////////////0QAAAAz///////////////0gAAAADP//////////////sgAAAAAM/////////////8YAAAAAAAz/////////7cpzAA"
"AAAAAADP////0AAAAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAAA"
"z////9AAAAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAAAM/////Q"
"AAAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAAAAAAAAAAA3rO7+7KdAAAAAAAAAAAAAAAAX3////////+ggAAAAAAAAAAAAbv///////////4AAAAAAAAAAAb"
"//////////////wgAAAAAAAAHP///////////////jAAAAAAABz////////////////9IAAAAAAJ//////6UIBSO//////sAAAAABP/////8IAAAACv/////"
"9gAAAADP/////BAAAAAAC//////hAAAAT/////8gAAAAAAAe/////2AAAAr/////kAAAAAAAAH/////7AAAA7/////MAAAAAAAAB//////EAAD/////9AAAA"
"AAAAAAv/////QAAG/////5AAAAAAAAAAj/////cAAI/////3AAAAAAAAAAX/////kAAJ/////1AAAAAAAAAAT/////sAAK/////0AAAAAAAAAAP/////sAAK"
"/////0AAAAAAAAAAL/////wAAK/////0AAAAAAAAAAP/////sAAJ/////1AAAAAAAAAAP/////oAAI/////2AAAAAAAAAAX/////kAAG/////5AAAAAAAAAA"
"j/////cAAD/////8AAAAAAAAAAv/////QAAA7/////IAAAAAAAAB/////+EAAAr/////gAAAAAAAAH/////6AAAAT/////4QAAAAAAAe/////1AAAADf////"
"+wAAAAAAC//////AAAAABf/////7IAAAACv/////9AAAAAAK//////6EEBSO//////kAAAAAAB3////////////////8EAAAAAAALf///////////////RAA"
"AAAAAAAb//////////////sQAAAAAAAAAAfv///////////nAAAAAAAAAAAAAX3/////////sQAAAAAAAAAAAAAAA3rN7/////4wAAAAAAAAAAAAAAAAAAAD"
"7////RAAAAAAAAAAAAAAAAAAAAb////7AAAAAAAAAAAAAAAAAAAACf////gAAAAAAAAAAAAAAAAAAAAM////9QAAAAAAAAAAAAAAAAAAAC7////zAAAAAAAA"
"AAAAAAAAAAAAT////9EAAAAAAAAAAAAAAAAAAAB/////sAAAAADP////////7tuFEAAAAAAAAAz/////////////ogAAAAAAAM//////////////9gAAAAAA"
"DP//////////////9gAAAAAAz///////////////4gAAAAAM////////////////gAAAAADP////0AABOO/////9AAAAAAz////9AAAABP/////xAAAAAM//"
"///QAAAAC/////8gAAAADP////0AAAAAf/////MAAAAAz////9AAAAAH/////yAAAAAM/////QAAAACP////8AAAAADP////0AAAAAv////8AAAAAAz////9"
"AAAABP////9gAAAAAM/////QAAE4/////8AAAAAADP//////////////0gAAAAAAz/////////////+xAAAAAAAM////////////+1AAAAAAAADP////////"
"////tAAAAAAAAAz/////////////+AAAAAAAAM//////////////+AAAAAAADP////0AAm3/////9AAAAAAAz////9AAAAv/////0AAAAAAM/////QAAAB3/"
"////YAAAAADP////0AAAAF/////+AAAAAAz////9AAAAAM/////2AAAAAM/////QAAAABf/////QAAAADP////0AAAAADP////9gAAAAz////9AAAAAAX///"
"//0AAAAM/////QAAAAAA3/////UAAADP////0AAAAAAG/////8AAAAz////9AAAAAAAN/////0AAAM/////QAAAAAABv/////AAADP////0AAAAAAADv////"
"9AAAAAAASL3v/ty5ZBAAAAAAAAAAB9//////////2kAAAAAAADz////////////4AAAAAAA+/////////////4AAAAAAHf/////////////4AAAAAAj/////"
"/////////4AAAAAA7////+hBACNp3//4AAAAAE/////SAAAAAABJ74AAAAAI////9gAAAAAAAAF3AAAAAJ////8wAAAAAAAAAAAAAAAK////9AAAAAAAAAAA"
"AAAAAK////+gAAAAAAAAAAAAAAAJ/////5IAAAAAAAAAAAAAAG//////+3QQAAAAAAAAAAAC/////////9liAAAAAAAAAAr///////////2CAAAAAAAALv//"
"//////////kQAAAAAABO/////////////TAAAAAAACz////////////+IAAAAAAABs////////////oAAAAAAAAAOM//////////8gAAAAAAAAAAFHvv////"
"//9wAAAAAAAAAAAAAEr/////+gAAAAAAAAAAAAAABf////+wAAAAAAAAAAAAAAAL////+wAAAAAAAAAAAAAAAJ////+gAAAGkwAAAAAAAAAM////+QAAAG/8"
"cgAAAAAABv////9QAAAG///9lkIQElv/////8QAAAG////////////////oAAAAG///////////////+IAAAAG///////////////0AAAAAF7///////////"
"//1AAAAAAABJ3//////////YEAAAAAAAAAAVeb3u/tynQAAAAAAAz///////////////////8s////////////////////LP///////////////////yz///"
"////////////////8s////////////////////LP///////////////////yAAAAAAAK/////wAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAr/////AAAA"
"AAAAAAAAAAAK/////wAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAr/"
"////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAACv////8AAAAAAAAA"
"AAAAAAr/////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAACv////8A"
"AAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAA"
"Cv////8AAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAK/////wAAAAAAAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAA"
"AACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0A"
"AAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz///"
"/9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM"
"/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAL/////QAAAAAACP////8gAAAAr////+AAAAAAAJ/////xAA"
"AACf////8AAAAAAAr/////AAAAAI/////zAAAAAADP////0AAAAAX/////YAAAAAAf////+gAAAAAf/////AAAAAAH/////2AAAAAAz/////gAAAAD7/////"
"IAAAAABf/////7UQE4//////oAAAAAAAz///////////////8wAAAAAAAu//////////////9wAAAAAAAATv////////////+QAAAAAAAAACz///////////"
"5gAAAAAAAAAAAGz////////+ggAAAAAAAAAAAAADac3v7ct0AAAAAAAAn/////IAAAAAAAAAAH/////zT/////cAAAAAAAAAAN/////ADf////wAAAAAAAAA"
"A/////9wCP////8gAAAAAAAACP////8gAv////+AAAAAAAAADf////sAAM/////QAAAAAAAAT/////UAAG/////zAAAAAAAAn////+EAAB/////5AAAAAAAA"
"7////6AAAAr////+AAAAAAAF/////0AAAAX/////QAAAAAAK/////QAAAADv////oAAAAAAf////+AAAAACf////4QAAAABv////8wAAAAA/////9QAAAAC/"
"////wAAAAAAN////+wAAAAH/////cAAAAAAH/////xAAAAf/////EAAAAAAC/////2AAAAz////7AAAAAAAAv////8AAAC/////1AAAAAAAAb/////IAAI//"
"///hAAAAAAAAH/////cAAN////+QAAAAAAAACv////wAA/////9AAAAAAAAABP////8wCP////0AAAAAAAAAAO////+ADv////gAAAAAAAAAAI/////QT///"
"//IAAAAAAAAAAD/////0n////8AAAAAAAAAAAAz////67////2AAAAAAAAAAAAf//////////xAAAAAAAAAAAAL/////////+gAAAAAAAAAAAAC/////////"
"9QAAAAAAAAAAAABv////////4AAAAAAAAAAAAAAe////////kAAAAAAAAAAAAAAK////////MAAAAAAAAAAAAAAE///////9AAAAAAAAAAAAAAAA3//////4"
"AAAAAAAAAAAAAAAAj//////yAAAAAAAACP////wAAAAAAA7////6AAAAAAAf////8wBP////8AAAAAAC/////9AAAAAABP////4AAf////9AAAAAAG//////"
"IAAAAACP////sAAM////9wAAAAAJ//////UAAAAAC/////cAAJ////+wAAAAAN//////kAAAAADv////QAAF/////gAAAAAf//////wAAAAAP/////EAAC//"
"///zAAAABf//////8QAAAAf////8AAAA3////2AAAACP//////9AAAAAr////4AAAAr////6AAAADP///f//+AAAAA7////1AAAAb////9AAAAD///9v//+w"
"AAAC/////xAAAAP/////IAAAT///wv///gAAAG/////QAAAADv////UAAAf///gN///zAAAJ////+QAAAAC/////kAAAv///UK///3AAAN////9gAAAAB///"
"//wAAA7///EG///6AAAf////8gAAAAA/////8QAD///9AC///+AABf////4AAAAAAP////9AAG///5AA7///IACP////oAAAAAAL////+AAK///2AAr///YA"
"DP////cAAAAAAI////+wAN///yAAf///kAH/////MAAAAAAE/////wAv///gAAP///0AT/////AAAAAAAB/////zBf//+gAADv//8Qj////7AAAAAAAAz///"
"/3Cf//9wAAC///9Qv////4AAAAAAAAn////7DP//8wAACP//+A7////0AAAAAAAAX////+H///8AAABP///D/////xAAAAAAAAL/////f///sAAAAf///3//"
"///AAAAAAAAADf////3///gAAAAM///9////+QAAAAAAAACv////////QAAAAJ////////9QAAAAAAAABv////////EAAAAF////////8gAAAAAAAAA/////"
"///8AAAAAC////////4AAAAAAAAAAO///////5AAAAAA3///////oAAAAAAAAAAL///////1AAAAAAr///////cAAAAAAAAAAH///////yAAAAAAb///////"
"MAAAAAAAAAAE///////QAAAAAAP//////+AAAAAAAAAAAA//////+gAAAAAADv/////7AAAAAAAAAAAAz/////9gAAAAAACv/////4AAAAAABf////+gAAAA"
"AAAAX/////sACv////9QAAAAAAAe/////iAAHv////4QAAAAAAr/////YAAAX/////sAAAAABf////+wAAAAr/////YAAAAB7////+IAAAAB7////+IAAACv"
"////9gAAAAAF/////7AAAF/////7AAAAAAAK/////2AAHv////4gAAAAAAAd/////iAK/////2AAAAAAAABP////+wX/////sAAAAAAAAACf////9+/////i"
"AAAAAAAAAAHf//////////UAAAAAAAAAAAT/////////+gAAAAAAAAAAAAn////////+EAAAAAAAAAAAAB3///////9QAAAAAAAAAAAAAE///////6AAAAAA"
"AAAAAAAAAK//////8QAAAAAAAAAAAAAALv//////cAAAAAAAAAAAAAAL////////MAAAAAAAAAAAAAb////////8AAAAAAAAAAAAAu/////////3AAAAAAAA"
"AAAAv//////////zAAAAAAAAAABv////+//////AAAAAAAAAAC7////9GP////+AAAAAAAAAC/////9ADf////8wAAAAAAAG/////5AAP/////wAAAAAAALv"
"////0QAAj/////gAAAAAAL/////0AAAAz/////MAAAAAf/////kAAAAD/////8AAAAAu/////RAAAAAH/////4AAAAz/////QAAAAAAM/////zAAB/////+Q"
"AAAAAAA//////QAC/////9EAAAAAAAB/////+ADP////9AAAAAAAAADP////8y//////UAAAAAAAAB7/////cH/////9EAAAAAAACv/////AAM/////5AAAA"
"AAAE//////IAA//////zAAAAAAHf////9wAACP/////AAAAAAI/////8AAAADf////9wAAAAP/////8wAAAAT/////4gAAAM/////4AAAAAAn/////sAAAf/"
"////0QAAAAAB3/////UAAu/////0AAAAAAAE/////+EAv/////kAAAAAAAAK/////5Bf/////RAAAAAAAAAe/////17/////QAAAAAAAAABf//////////+g"
"AAAAAAAAAACv/////////+EAAAAAAAAAAAHv////////9QAAAAAAAAAAAAb////////6AAAAAAAAAAAAAAv///////4gAAAAAAAAAAAAAC7//////2AAAAAA"
"AAAAAAAAAH//////sAAAAAAAAAAAAAAAAM/////yAAAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAAAK/////wAAAAAAAAAA"
"AAAAAACv////8AAAAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAA"
"AAAK/////wAAAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAAAr/////AAAAAAAAAAAAAAAAAK/////wAAAAAAAAAAAAAAAACv////8AAAAAAAAAAAAAAAAA"
"r/////AAAAAAAAAAb//////////////////AAAb//////////////////AAAb//////////////////AAAb//////////////////AAAb///////////////"
"///AAAb/////////////////+QAAAAAAAAAAAAAF//////0QAAAAAAAAAAAAA+/////+IAAAAAAAAAAAAAHf/////1AAAAAAAAAAAAAAv/////+AAAAAAAAA"
"AAAAAI//////sAAAAAAAAAAAAABf/////9EAAAAAAAAAAAAAPv/////jAAAAAAAAAAAAAB3/////9QAAAAAAAAAAAAAL//////gAAAAAAAAAAAAACP/////7"
"AAAAAAAAAAAAAAX//////RAAAAAAAAAAAAAC7/////4wAAAAAAAAAAAAAd//////UAAAAAAAAAAAAACv/////4AAAAAAAAAAAAAAj/////+wAAAAAAAAAAAA"
"AF//////0QAAAAAAAAAAAAAu//////MAAAAAAAAAAAAAHf/////1AAAAAAAAAAAAAAr/////+QAAAAAAAAAAAAAH//////sAAAAAAAAAAAAABP/////9EAAA"
"AAAAAAAAAALv/////zAAAAAAAAAAAAAAz//////////////////0AA7//////////////////0AA7//////////////////0AA7//////////////////0AA"
"7//////////////////0AA7//////////////////0AAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP//"
"//gAAAAAAACP////gAAAAAAACP////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH///3AAAAAAAAAJ///5AAAAAAAAAL///6AAAAAA"
"AAAM///8AAAAAAAAAO///+AAAAAAAAAf////EAAAAAAAA/////IAAAAAAABP////QAAAAAAABv////YAAAAAAACP////gAAAAAAACP////gAAAAAAACP////"
"gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAACP////gAAAAAAA"
"CP////gAAAAAAACP////gAAAAAAACP////gAAAAAAF/////AAAAABf////wAAAAAX////8AAAAAF/////AAAAABf////wAAAAAX////8AAAAAF/////AAAAA"
"Bf////wAAAAAX////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////EAAAAAAAAAAAH/////EAAAAAAAAAAAH/////EAAAAAAAAAAAH/////EAAAAAAAAAAAH/////EAAAAAAAAA"
"AAH/////EAAAAAAAAAAAH/////EAAAAAAAAAAAH/////EAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////EAAA"
"AAAAAAAAL/////AAAAAAAAAAAAX////+AAAAAAAAAAAAz////7AAAAAAAAAAAJ/////1AAAAAAAAAACP/////AAAAAAAAAAAj/////4gAAAAAAAAAI/////+"
"QAAAAAAAAAB//////0AAAAAAAAAAP/////5AAAAAAAAAAAz/////QAAAAAAAAAAD/////2AAAAAAAAAAAI/////AAAAAAAAAAAAK////9gAAAAAAAAAAAM//"
"//9QAAAAAAAAAAAM////9gAAAAAASAAAAK/////RAAAABL+wAAAH/////9UgJI3/+wAAAD////////////+wAAAAv///////////+wAAAALv//////////+w"
"AAAAA+//////////+wAAAAABnv///////8YQAAAAAAAWnN7+24UQAAAAAAAAAAAAAAAB3//+QAAAAAAAAAAAAAAAAAAL///jAAAAAAAAAAAAAAAAAAB///4w"
"AAAAAAAAAAAAAAAAAAP//9IAAAAAAAAAAAAAAAAAAB3//SAAAAAAAAAAAAAAAAAAAK//wQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAj//////yAAAAAAAAAAAAAAAA3//////4AAAAAAAAAAAAAAAE///////9AAAAAAAAAAAAAAAK////////MAAAAAAAAAAAAAAe////////"
"kAAAAAAAAAAAAABv////////4AAAAAAAAAAAAAC/////////9QAAAAAAAAAAAAL/////////+gAAAAAAAAAAAAf////8/////xAAAAAAAAAAAAz////1v///"
"/2AAAAAAAAAAAD/////xb////8AAAAAAAAAAAI////+gH/////IAAAAAAAAAAO////9QC/////gAAAAAAAAABP////8QBv////0AAAAAAAAACv////oAAf//"
"//9AAAAAAAAAHv////UAAL////+QAAAAAAAAb/////EAAG/////hAAAAAAAAv////7AAAC/////1AAAAAAAC/////1AAAAz////7AAAAAAAH/////xAAAAf/"
"////EAAAAAAN////+wAAAAL/////cAAAAAA/////9gAAAADP////wAAAAACf////////////////8wAAAADv////////////////+AAAAAX/////////////"
"/////QAAAAr//////////////////0AAAB///////////////////6AAAG///////////////////+EAAM/////QAAAAAAAAT/////UAAv////+AAAAAAAAA"
"Df////sACP////8gAAAAAAAACP////8gDf////wAAAAAAAAAA/////9wT/////cAAAAAAAAAAN/////An/////IAAAAAAAAAAH/////zAAAAAAAAAACv//+A"
"AAAAAAAAAAAAAABv//9wAAAAAAAAAAAAAAA///9gAAAAAAAAAAAAAAAd//9QAAAAAAAAAAAAAAAK//5AAAAAAAAAAAAAAAAG//5AAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAz//////////////4AAAADP//////////////gAAAAM//////////////+AAAAAz//////////////4AAAADP////"
"//////////gAAAAM//////////////+AAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP"
"////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP/////////////6AAAAAM//////////////oAAAAAz/////////////+gAA"
"AADP/////////////6AAAAAM//////////////oAAAAAz/////////////+gAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAA"
"AAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAAAAAAAAAAAADP////0AAAAAAAAAAAAAAM/////QAAAAAAAAAAAAAAz////9AAAA"
"AAAAAAAAAADP//////////////8QAAAM///////////////xAAAAz///////////////EAAADP//////////////8QAAAM///////////////xAAAAz/////"
"//////////EAAAAAAE///9IAAAAAHf//wQAAAAAL///BAAAAAAf//7EAAAAAA///oAAAAAAB3/+QAAAAAAAAAAAAAAAAAAAAAAAAAAAAAM/////QAAAADP//"
"//0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAA"
"AM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////"
"0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM/////QAAAADP////0AAAAAz////9AAAAAM"
"/////QAAAAAAAAAAKu60AAAO/zAAAAAAAAAAAAAAAD7///oQAf/yAAAAAAAAAAAAAAAL/////UGf/gAAAAAAAAAAAAAAAv/3Fu////+QAAAAAAAAAAAAAABP"
"/gACv///0QAAAAAAAAAAAAAABf/AAABs/qIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADP/////yAAAAAAAO////9A"
"AAAADP/////6AAAAAAAO////9AAAAADP//////MAAAAAAO////9AAAAADP//////sAAAAAAO////9AAAAADP//////8wAAAAAO////9AAAAADP//////+wAA"
"AAAO////9AAAAADP///////0AAAAAO////9AAAAADP///////8AAAAAO////9AAAAADP////////UAAAAO////9AAAAADP////////0AAAAO////9AAAAADP"
"////////9gAAAO////9AAAAADP////n////QAAAO////9AAAAADP////av///2AAAO////9AAAAADP////Yv///+EAAO////9AAAAADP////YJ////cAAO//"
"//9AAAAADP////YB7///4QAO////9AAAAADP////YAj///+AAO////9AAAAADP////YAHv///hAO////9AAAAADP////YAB////4AO////9AAAAADP////YA"
"Ae////IO////9AAAAADP////YAAH////kO////9AAAAADP////YAAA3///8u////9AAAAADP////YAAAb///+u////9AAAAADP////YAAADf////////9AAA"
"AADP////YAAABf////////9AAAAADP////YAAAAM////////9AAAAADP////YAAAAF////////9AAAAADP////YAAAAAz///////9AAAAADP////YAAAAAT/"
"//////9AAAAADP////YAAAAAC///////9AAAAADP////YAAAAAA///////9AAAAADP////YAAAAAAK//////9AAAAADP////YAAAAAAD//////9AAAAADP//"
"//YAAAAAAAr/////9AAAAAAAAAAAAAAABP///SAAAAAAAAAAAAAAAAAAAAHf//wQAAAAAAAAAAAAAAAAAAAAv//8EAAAAAAAAAAAAAAAAAAAAH//+xAAAAAA"
"AAAAAAAAAAAAAAA///oAAAAAAAAAAAAAAAAAAAAAHf/5AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA3rO7+7KcwAAAAAAAAAAAAAAAX3///"
"/////+gQAAAAAAAAAAAAbv///////////nAAAAAAAAAAAb//////////////wgAAAAAAAAHP///////////////SAAAAAAABz////////////////9EAAAAA"
"AJ//////6UIBSO//////sAAAAABP/////8IAAAACv/////9gAAAADP/////BAAAAAAC//////QAAAAT/////8gAAAAAAAe/////1AAAAr/////kAAAAAAAAH"
"/////7AAAA7/////MAAAAAAAAB//////EAAD/////9AAAAAAAAAAv/////QAAG/////5AAAAAAAAAAj/////cAAI/////3AAAAAAAAAAX/////kAAJ/////1"
"AAAAAAAAAAT/////sAAK/////0AAAAAAAAAAP/////sAAK/////0AAAAAAAAAAL/////wAAK/////0AAAAAAAAAAP/////sAAJ/////1AAAAAAAAAAP/////"
"sAAI/////3AAAAAAAAAAX/////kAAG/////5AAAAAAAAAAj/////cAAD/////9AAAAAAAAAAv/////QAAA7/////MAAAAAAAAB//////EAAAr/////gAAAAA"
"AAAH/////7AAAAT/////8gAAAAAAAe/////1AAAADP/////BAAAAAAC//////QAAAABP/////8IAAAACv/////9gAAAAAJ//////6UIBSO//////sAAAAAAB"
"z////////////////9EAAAAAAAHP///////////////SAAAAAAAAAb//////////////wgAAAAAAAAAAbv///////////nAAAAAAAAAAAAAX3////////+gQ"
"AAAAAAAAAAAAAAA3rO7/7KcwAAAAAAAAAAAAAAAAAAAALv//4wAAAAAAAAAAAAAAAAAADP//0gAAAAAAAAAAAAAAAAAACf//0gAAAAAAAAAAAAAAAAAABf//"
"wQAAAAAAAAAAAAAAAAAAAu//wQAAAAAAAAAAAAAAAAAAAM//sQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAz////9AA"
"AAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM////"
"/QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP"
"////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAA"
"AAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////"
"IAAAAL/////QAAAAAACP////8gAAAAr////+AAAAAAAJ/////xAAAACf////8AAAAAAAr/////AAAAAI/////zAAAAAADP////0AAAAAX/////YAAAAAAf//"
"//+gAAAAAf/////AAAAAAH/////2AAAAAAz/////gAAAAD7/////IAAAAABf/////7UQE4//////oAAAAAAAz///////////////8wAAAAAAAu//////////"
"////9wAAAAAAAATv////////////+QAAAAAAAAACz///////////5gAAAAAAAAAAAGz////////+ggAAAAAAAAAAAAADac3v7ct0AAAAAAAAAAAAAAAG///Q"
"AI///AAAAAAAAAAAAAAAb//9AAj//8AAAAAAAAAAAAAABv//0ACP//wAAAAAAAAAAAAAAG///QAI///AAAAAAAAAAAAAAAb//9AAj//8AAAAAAAAAAAAAABv"
"//0ACP//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADP////0AAAAAAAj/////IAAAAM//"
"///QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAA"
"DP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8g"
"AAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj///"
"//IAAAAM/////QAAAAAACP////8gAAAAz////9AAAAAAAI/////yAAAADP////0AAAAAAAj/////IAAAAM/////QAAAAAACP////8gAAAAv////9AAAAAAAI"
"/////yAAAACv////4AAAAAAAn/////EAAAAJ/////wAAAAAACv////8AAAAAj/////MAAAAAAM/////QAAAABf////9gAAAAAB/////6AAAAAB/////8AAAA"
"AAf/////YAAAAADP////+AAAAAPv////8gAAAAAF//////tRATj/////+gAAAAAADP///////////////zAAAAAAAC7//////////////3AAAAAAAABO////"
"/////////5AAAAAAAAAALP///////////mAAAAAAAAAAAAbP////////6CAAAAAAAAAAAAAANpze/ty3QAAAAAAAAAAAAAAAAAAAAAAAA2m97v7tuXQAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAEnv/////////+tQAAAAAAAAAAAAAAAAAAAAAAAABt//////////////6BAAAAAAAAAAAAAAAAAAAAAATf////////////////"
"5gAAAAAAAAAAAAAAAAAAABn///////////////////sgAAAAAAAAAAAAAAAAABz////////////////////+MAAAAAAAAAAAAAAAAC3/////////////////"
"/////kAAAAAAAAAAAAAAAB3///////////////////////4wAAAAAAAAAAAAAAz////////////////////////+IAAAAAAAAAAAAAj/////////////////"
"/////////AAAAAAAAAAAAAT///////////////////////////cAAAAAAAAAAADf//////////6EEBN9///////////yAAAAAAAAAAB///////////oQAAAA"
"B///////////oAAAAAAAAAAe//////////kAAAAAAAX//////////zAAAAAAAAAG//////////wAAAAAAAAJ//////////oAAAAAAAAA3/////////9AAAAA"
"AAAAHv/////////yAAAAAAAAT//////////AAAAAAAAAAI//////////cAAAAAAACf/////////2AAAAAAAAAAP//////////AAAAAAAAN//////////IAAA"
"AAAAAAAN//////////IAAAAAAD//////////0AAAAAAAAAAAr/////////9gAAAAAAb/////////+gAAAAAAAAAABv/////////6AAAAAACv/////////3AA"
"AAAAAAAAAE//////////0AAAAAAN//////////UAAAAAAAAAAAL//////////xAAAAAB//////////8wAAAAAAAAAAAP//////////QAAAAAP//////////y"
"AAAAAAAAAAAA3/////////9gAAAABf//////////AAAAAAAAAAAADP/////////5AAAAAH//////////4AAAAAAAAAAAAL//////////oAAAAAj/////////"
"/QAAAAAAAAAAAAr/////////+wAAAACf/////////9AAAAAAAAAAAACf/////////9AAAAAK//////////wAAAAAAAAAAAAJ//////////4AAAAAv///////"
"///AAAAAAAAAAAAAj//////////gAAAAC//////////7AAAAAAAAAAAACP//////////AAAAAM//////////sAAAAAAAAAAAAI//////////8AAAAAz/////"
"////+wAAAAAAAAAAAAj//////////wAAAAC//////////8AAAAAAAAAAAACP//////////AAAAAL//////////wAAAAAAAAAAAAI//////////4AAAAAr///"
"///////AAAAAAAAAAAAAn//////////gAAAACf/////////9AAAAAAAAAAAACf/////////9AAAAAI//////////0AAAAAAAAAAAAK//////////sAAAAAf/"
"/////////gAAAAAAAAAAAAv/////////+gAAAABf//////////EAAAAAAAAAAADP/////////5AAAAAD//////////8gAAAAAAAAAAAO//////////YAAAAA"
"H//////////0AAAAAAAAAAAA//////////9AAAAAAN//////////UAAAAAAAAAAAL//////////yAAAAAAr/////////+AAAAAAAAAAABP/////////9AAAA"
"AABv/////////6AAAAAAAAAAAH//////////oAAAAAAD//////////4AAAAAAAAAAAr/////////9gAAAAAADv/////////yAAAAAAAAAADv/////////yAA"
"AAAAAJ//////////cAAAAAAAAAA//////////8AAAAAAAAT//////////AAAAAAAAAAJ//////////cAAAAAAAAN//////////QAAAAAAAAB7/////////8g"
"AAAAAAAAb//////////QAAAAAAAAr/////////+gAAAAAAAAAe//////////oAAAAAAAb//////////zAAAAAAAAAAf//////////6EAAAAAj//////////6"
"AAAAAAAAAAAN///////////oQQE33///////////IAAAAAAAAAAAT///////////////////////////gAAAAAAAAAAAAJ//////////////////////////"
"wAAAAAAAAAAAAADP////////////////////////4gAAAAAAAAAAAAAB3///////////////////////4wAAAAAAAAAAAAAAAt//////////////////////"
"5AAAAAAAAAAAAAAAAAHP////////////////////4wAAAAAAAAAAAAAAAAABn///////////////////sgAAAAAAAAAAAAAAAAAAAE3////////////////+"
"YAAAAAAAAAAAAAAAAAAAAAAG3//////////////oEAAAAAAAAAAAAAAAAAAAAAAAAEnv//////////tRAAAAAAAAAAAAAAAAAAAAAAAAAAAANpve7/7bl0AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAli+//////////gAAAAAAAAAAAAAAAAAAAAAAAJYvv////////////+AAAAAAAAAAAAAAAAAAAACWL7///////////////"
"/4AAAAAAAAAAAAAAAAAAAB////////////////////gAAAAAAAAAAAAAAAAAAAH///////////////////+AAAAAAAAAAAAAAAAAAAAf////////////////"
"///4AAAAAAAAAAAAAAAAAAAB////////////////////gAAAAAAAAAAAAAAAAAAAH///////////////////+AAAAAAAAAAAAAAAAAAAAf//////////////"
"/////4AAAAAAAAAAAAAAAAAAAB////////////////////gAAAAAAAAAAAAAAAAAAAH///////////////////+AAAAAAAAAAAAAAAAAAAAf////////////"
"///////4AAAAAAAAAAAAAAAAAAAB///////adC//////////gAAAAAAAAAAAAAAAAAAAH///2nQQAAH/////////+AAAAAAAAAAAAAAAAAAAAdp0EAAAAAAf"
"/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"Af/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/////////+AAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAf/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////gAAAAAAAAAAAAAAAAAAACv////////////////////////"
"////8wAAAAAAAAAK/////////////////////////////zAAAAAAAAAAr/////////////////////////////MAAAAAAAAACv//////////////////////"
"//////8wAAAAAAAAAK/////////////////////////////zAAAAAAAAAAr/////////////////////////////MAAAAAAAAACv////////////////////"
"////////8wAAAAAAAAAK/////////////////////////////zAAAAAAAAAAr/////////////////////////////MAAAAAAAAACv//////////////////"
"//////////8wAAAAAAAAAK/////////////////////////////zAAAAAAAAAAr/////////////////////////////MAAAAAAAAAAAAAAAA1ebze7/7tun"
"UgAAAAAAAAAAAAAAAAAAAAAAAAJZz/////////////2UAAAAAAAAAAAAAAAAAAAAFa7//////////////////XEAAAAAAAAAAAAAAAAmv///////////////"
"///////nAAAAAAAAAAAAAAAN/////////////////////////CAAAAAAAAAAAAAA3/////////////////////////5AAAAAAAAAAAAADf//////////////"
"////////////UAAAAAAAAAAAAN///////////////////////////0AAAAAAAAAAAA3///////////////////////////4QAAAAAAAAAADf////////////"
"///////////////6AAAAAAAAAAAN////////////////////////////8wAAAAAAAAAA3///////6nQhASWe/////////////7AAAAAAAAAADf/////pQAAA"
"AAAABu////////////8QAAAAAAAAAN////xhAAAAAAAAAALP///////////2AAAAAAAAAA3//8UAAAAAAAAAAAABz///////////oAAAAAAAAADf/VAAAAAA"
"AAAAAAAAAu///////////QAAAAAAAAAN+BAAAAAAAAAAAAAAAAj///////////AAAAAAAAAAkgAAAAAAAAAAAAAAAAAf//////////8QAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAz//////////yAAAAAAAAAAAAAAAAAAAAAAAAAAAACf//////////IAAAAAAAAAAAAAAAAAAAAAAAAAAAAI//////////8QAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAf//////////wAAAAAAAAAAAAAAAAAAAAAAAAAAAACf/////////9AAAAAAAAAAAAAAAAAAAAAAAAAAAAAL//////////kAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAB7/////////9gAAAAAAAAAAAAAAAAAAAAAAAAAAAAX//////////xAAAAAAAAAAAAAAAAAAAAAAAAAAAADP/////////6AAAAAAAAAAAA"
"AAAAAAAAAAAAAAAABv//////////MAAAAAAAAAAAAAAAAAAAAAAAAAAAAu//////////oAAAAAAAAAAAAAAAAAAAAAAAAAAAAL//////////4gAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAK//////////9gAAAAAAAAAAAAAAAAAAAAAAAAAAAJ//////////+gAAAAAAAAAAAAAAAAAAAAAAAAAAAJ///////////AAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAb///////////RAAAAAAAAAAAAAAAAAAAAAAAAAAAc///////////SAAAAAAAAAAAAAAAAAAAAAAAAAAA9///////////SAAAAAAAAAA"
"AAAAAAAAAAAAAAAABO///////////SAAAAAAAAAAAAAAAAAAAAAAAAAABf///////////SAAAAAAAAAAAAAAAAAAAAAAAAAAB////////////BAAAAAAAAAA"
"AAAAAAAAAAAAAAAACf//////////+xAAAAAAAAAAAAAAAAAAAAAAAAAAG///////////+gAAAAAAAAAAAAAAAAAAAAAAAAAAHP//////////+AAAAAAAAAAA"
"AAAAAAAAAAAAAAAALf//////////9gAAAAAAAAAAAAAAAAAAAAAAAAAATv//////////5QAAAAAAAAAAAAAAAAAAAAAAAAAAX///////////4wAAAAAAAAAA"
"AAAAAAAAAAAAAAAAf///////////0gAAAAAAAAAAAAAAAAAAAAAAAAAAn///////////sQAAAAAAAAAAAAAAAAAAAAAAAAABv///////////oAAAAAAAAAAA"
"AAAAAAAAAAAAAAABz///////////gAAAAAAAAAAAAAAAAAAAAAAAAAAC3///////////YAAAAAAAAAAAAAAAAAAAAAAAAAAE7//////////+QAAAAAAAAAAA"
"AAAAAAAAAAAAAAAF///////////9MAAAAAAAAAAAAAAAAAAAAAAAAAAH///////////8IAAAAAAAAAAAAAAAAAAAAAAAAAAA////////////////////////"
"//////+QAAAAAAAAD//////////////////////////////5AAAAAAAAAP//////////////////////////////kAAAAAAAAA//////////////////////"
"////////+QAAAAAAAAD//////////////////////////////5AAAAAAAAAP//////////////////////////////kAAAAAAAAA////////////////////"
"//////////+QAAAAAAAAD//////////////////////////////5AAAAAAAAAP//////////////////////////////kAAAAAAAAA//////////////////"
"////////////+QAAAAAAAAD//////////////////////////////5AAAAAAAAAP//////////////////////////////kAAAAAAAAAAAAAAAABRom83u/+"
"7cuoYwAAAAAAAAAAAAAAAAAAAAAAAUit//////////////+4MAAAAAAAAAAAAAAAAAADfP///////////////////9cQAAAAAAAAAAAAAAAF////////////"
"///////////+cAAAAAAAAAAAAAAAX////////////////////////8IAAAAAAAAAAAAABf/////////////////////////kAAAAAAAAAAAAAF//////////"
"////////////////9AAAAAAAAAAAAAX//////////////////////////+IAAAAAAAAAAABf//////////////////////////+gAAAAAAAAAAAF////////"
"////////////////////QAAAAAAAAAAAX///////////////////////////+gAAAAAAAAAABf/////adTEQESWM//////////////EAAAAAAAAAAF///7Yg"
"AAAAAAAAAq////////////9AAAAAAAAAAAX/xRAAAAAAAAAAAABf///////////3AAAAAAAAAABaMAAAAAAAAAAAAAAAT///////////kAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAJ//////////+gAAAAAAAAAAAAAAAAAAAAAAAAAAAAP//////////7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAO//////////oAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAA3/////////+QAAAAAAAAAAAAAAAAAAAAAAAAAAAADf/////////3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAP//////////QAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAE//////////8QAAAAAAAAAAAAAAAAAAAAAAAAAAAAr/////////+gAAAAAAAAAAAAAAAAAAAAAAAAAAAAT//////////zAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAXv/////////6AAAAAAAAAAAAAAAAAAAAAAAAAAADr//////////9EAAAAAAAAAAAAAAAAAAAAAAAEkad///////////+MAAAAAAAAA"
"AAAAAAAAAv///////////////////9MAAAAAAAAAAAAAAAAAAC///////////////////5EAAAAAAAAAAAAAAAAAAAL/////////////////+jAAAAAAAAAA"
"AAAAAAAAAAAv///////////////7YgAAAAAAAAAAAAAAAAAAAAAC////////////////6UAAAAAAAAAAAAAAAAAAAAAAL//////////////////WEAAAAAAA"
"AAAAAAAAAAAAAv///////////////////kAAAAAAAAAAAAAAAAAAAC////////////////////+QAAAAAAAAAAAAAAAAAAL/////////////////////sAAA"
"AAAAAAAAAAAAAAAv/////////////////////7AAAAAAAAAAAAAAAAAC//////////////////////9wAAAAAAAAAAAAAAAAAAAAABEkaM//////////////"
"IAAAAAAAAAAAAAAAAAAAAAAAAAAW3///////////+gAAAAAAAAAAAAAAAAAAAAAAAAAAAH////////////EAAAAAAAAAAAAAAAAAAAAAAAAAAABP////////"
"//9wAAAAAAAAAAAAAAAAAAAAAAAAAAAAf//////////6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAO//////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAn/////"
"/////xAAAAAAAAAAAAAAAAAAAAAAAAAAAAB///////////IAAAAAAAAAAAAAAAAAAAAAAAAAAAAF//////////8wAAAAAAAAAAAAAAAAAAAAAAAAAAAAb///"
"///////zAAAAAAAAAAAAAAAAAAAAAAAAAAAACf//////////IAAAAAAAAAAAAAAAAAAAAAAAAAAAAO//////////8QAAAAAAAqMAAAAAAAAAAAAAAAAAAH//"
"/////////gAAAAAAAC/7QAAAAAAAAAAAAAAAAE///////////7AAAAAAAAL//8cQAAAAAAAAAAAAAH////////////cAAAAAAAAv////tyAAAAAAAAAAFd//"
"//////////8gAAAAAAAC///////qhTIQASNXv/////////////+gAAAAAAAAL//////////////////////////////zAAAAAAAAAv//////////////////"
"///////////5AAAAAAAAAC/////////////////////////////8EAAAAAAAAAL////////////////////////////9IAAAAAAAAAAv////////////////"
"///////////9IAAAAAAAAAAC///////////////////////////7EAAAAAAAAAAAL//////////////////////////mAAAAAAAAAAAAAv//////////////"
"//////////6BAAAAAAAAAAAAAAJ77////////////////////7YQAAAAAAAAAAAAAAAAAEet///////////////9piAAAAAAAAAAAAAAAAAAAAAAATV5rN3u"
"/+7cuoZBAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK////////////EAAAAAAAAAAAAAAAAAAAAAAAAAAF////////////8QAAAAAAAAAAAAAAAAAAAAAA"
"AAAC7////////////xAAAAAAAAAAAAAAAAAAAAAAAAAAv/////////////EAAAAAAAAAAAAAAAAAAAAAAAAAb/////////////8QAAAAAAAAAAAAAAAAAAAA"
"AAAALv/////////////xAAAAAAAAAAAAAAAAAAAAAAAAC///////////////EAAAAAAAAAAAAAAAAAAAAAAABv//////////////8QAAAAAAAAAAAAAAAAAA"
"AAAAAu///////////////xAAAAAAAAAAAAAAAAAAAAAAAM////////////////EAAAAAAAAAAAAAAAAAAAAAAH////////////////8QAAAAAAAAAAAAAAAA"
"AAAAAC/////////////////xAAAAAAAAAAAAAAAAAAAAAAz/////////////////EAAAAAAAAAAAAAAAAAAAAAf///////3/////////8QAAAAAAAAAAAAAA"
"AAAAAAP///////qf/////////xAAAAAAAAAAAAAAAAAAAADP//////4Z//////////EAAAAAAAAAAAAAAAAAAACP//////9Qn/////////8QAAAAAAAAAAAA"
"AAAAAAA///////+gCf/////////xAAAAAAAAAAAAAAAAAAAN///////RAJ//////////EAAAAAAAAAAAAAAAAAAI///////0AAn/////////8QAAAAAAAAAA"
"AAAAAAAE///////5AACf/////////xAAAAAAAAAAAAAAAAAB3//////9EAAJ//////////EAAAAAAAAAAAAAAAAAn///////MAAAn/////////8QAAAAAAAA"
"AAAAAAAAT///////gAAACf/////////xAAAAAAAAAAAAAAAAHf//////wAAAAJ//////////EAAAAAAAAAAAAAAACf//////8wAAAAn/////////8QAAAAAA"
"AAAAAAAABP//////9wAAAACf/////////xAAAAAAAAAAAAAAAe///////AAAAAAJ//////////EAAAAAAAAAAAAAAK///////yAAAAAAn/////////8QAAAA"
"AAAAAAAAAF///////3AAAAAACf/////////xAAAAAAAAAAAAAB7//////7AAAAAAAJ//////////EAAAAAAAAAAAAAr//////+IAAAAAAAn/////////8QAA"
"AAAAAAAAAAX///////YAAAAAAACf/////////xAAAAAAAAAAAAHv//////sAAAAAAAAJ//////////EAAAAAAAAAAAC///////4QAAAAAAAAn/////////8Q"
"AAAAAAAAAABv//////9QAAAAAAAACf/////////xAAAAAAAAAAAu//////+gAAAAAAAAAJ//////////EAAAAAAAAAAL///////hAAAAAAAAAAn/////////"
"8QAAAAAAAAAB///////0AAAAAAAAAACf/////////xAAAAAAAAAAH//////5AAAAAAAAAAAJ//////////EAAAAAAAAAAf//////////////////////////"
"////////8wAAAB///////////////////////////////////zAAAAH///////////////////////////////////MAAAAf////////////////////////"
"//////////8wAAAB///////////////////////////////////zAAAAH///////////////////////////////////MAAAAf//////////////////////"
"////////////8wAAAB///////////////////////////////////zAAAAH///////////////////////////////////MAAAAf////////////////////"
"//////////////8wAAAB///////////////////////////////////zAAAAH///////////////////////////////////MAAAAAAAAAAAAAAAAAAAAAAA"
"n/////////8QAAAAAAAAAAAAAAAAAAAAAAAAAAAACf/////////xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJ//////////EAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAn/////////8QAAAAAAAAAAAAAAAAAAAAAAAAAAAACf/////////xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJ//////////EAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAn/////////8QAAAAAAAAAAAAAAAAAAAAAAAAAAAACf/////////xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJ//////////EAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAn/////////8QAAAAAAAAAAAAAAAAAAAAAAAAAAAACf/////////xAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJ//////////EAAAAAAAAAAAAACv//////"
"////////////////////cAAAAAAAAAAAAK//////////////////////////9wAAAAAAAAAAAAr//////////////////////////3AAAAAAAAAAAACv////"
"//////////////////////cAAAAAAAAAAAAK//////////////////////////9wAAAAAAAAAAAAr//////////////////////////3AAAAAAAAAAAACv//"
"////////////////////////cAAAAAAAAAAAAK//////////////////////////9wAAAAAAAAAAAAr//////////////////////////3AAAAAAAAAAAACv"
"//////////////////////////cAAAAAAAAAAAAK//////////////////////////9wAAAAAAAAAAAAr//////////////////////////3AAAAAAAAAAAA"
"Cv///////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAr///////+AAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AACv///////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAr///////+AAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAACv///////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAK////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAr///////+AAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAACv///////4JYve/+7cqFIAAAAAAAAAAAAAAAAAAAAK///////////////////9lAAAAAAAAAAAAAAAAAAAr/////////////////////1xAAAAAAAA"
"AAAAAAAACv//////////////////////5gAAAAAAAAAAAAAAAK////////////////////////sgAAAAAAAAAAAAAAr////////////////////////+QAAA"
"AAAAAAAAAACv/////////////////////////0AAAAAAAAAAAAAK//////////////////////////9AAAAAAAAAAAAAr//////////////////////////+"
"IAAAAAAAAAAACv//////////////////////////+wAAAAAAAAAAAK////////////////////////////UAAAAAAAAAAAr/////24UyEBI2rv//////////"
"///QAAAAAAAAAACv//6mIAAAAAAAAAbf////////////UAAAAAAAAAAK/7UQAAAAAAAAAAAAj///////////+wAAAAAAAAAAmCAAAAAAAAAAAAAAAG//////"
"//////EAAAAAAAAAAAAAAAAAAAAAAAAAAAB///////////9QAAAAAAAAAAAAAAAAAAAAAAAAAAAA3//////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAABf//"
"////////sAAAAAAAAAAAAAAAAAAAAAAAAAAAAB7//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAC///////////AAAAAAAAAAAAAAAAAAAAAAAAAAAAAJ"
"//////////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAj//////////xAAAAAAAAAAAAAAAAAAAAAAAAAAAACP//////////EAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AJ//////////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAv//////////wAAAAAAAAAAAAAAAAAAAAAAAAAAAAH//////////9AAAAAAAAAAAAAAAAAAAAAAAAAA"
"AABf//////////sAAAAAAAA5IAAAAAAAAAAAAAAAAAAN//////////9wAAAAAAAD/oEAAAAAAAAAAAAAAAAI///////////0AAAAAAAAP//pIAAAAAAAAAAA"
"AAAG///////////+AAAAAAAAA////7QAAAAAAAAAAAAZ////////////kAAAAAAAAD/////+lBAAAAAAAABt////////////8wAAAAAAAAP///////+4UyEB"
"I2rv////////////+gAAAAAAAAA//////////////////////////////iAAAAAAAAAD/////////////////////////////2AAAAAAAAAAP///////////"
"/////////////////6AAAAAAAAAAA////////////////////////////7AAAAAAAAAAAD///////////////////////////6AAAAAAAAAAAAP/////////"
"/////////////////4AAAAAAAAAAAAA//////////////////////////UAAAAAAAAAAAAAASe//////////////////////5wAAAAAAAAAAAAAAAABJ3///"
"///////////////9cQAAAAAAAAAAAAAAAAAAACac//////////////yDAAAAAAAAAAAAAAAAAAAAAAAAACV5vN3v/+3LlkEAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAlis3u/u3Ll1IAAAAAAAAAAAAAAAAAAAAAAAAAAEnf///////////+pzAAAAAAAAAAAAAAAAAAAAAAGO/////////////////ZQAAAAAAAAAAAAA"
"AAAAABjv///////////////////0AAAAAAAAAAAAAAAAAF3/////////////////////QAAAAAAAAAAAAAAAAK//////////////////////9AAAAAAAAAAA"
"AAAAAs///////////////////////0AAAAAAAAAAAAAAAt////////////////////////QAAAAAAAAAAAAAAt////////////////////////9AAAAAAAAA"
"AAAAAd/////////////////////////0AAAAAAAAAAAAAK//////////////////////////QAAAAAAAAAAAAH/////////////ZYyEBI1i+////9AAAAAAA"
"AAAAAC////////////owAAAAAAAABJ7//0AAAAAAAAAAAAv//////////8IAAAAAAAAAAAAEv/QAAAAAAAAAAAX//////////4AAAAAAAAAAAAAAAClAAAAA"
"AAAAAADP/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAABP/////////6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAL/////////+EAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAB//////////YAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/////////0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAC/////////+AAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAf/////////zAAAAAAAAAAAAAAAAAAAAAAAAAAAAAE/////////9AAAAN6zu/u25YgAAAAAAAAAAAAAAAAj/////////oAA57/////////2CAAAA"
"AAAAAAAAAAC/////////+AO/////////////+iAAAAAAAAAAAAAN/////////2j///////////////+AAAAAAAAAAAAB//////////7/////////////////"
"wgAAAAAAAAAAL////////////////////////////+MAAAAAAAAABP/////////////////////////////jAAAAAAAAAG//////////////////////////"
"////4QAAAAAAAAf//////////////////////////////7AAAAAAAAB///////////////////////////////9wAAAAAAAI////////////////////////"
"///////+EAAAAAAAj//////////////oQgElr///////////+AAAAAAACP////////////+RAAAAADz//////////+AAAAAAAI////////////+QAAAAAAAc"
"//////////9QAAAAAAf////////////QAAAAAAAAP//////////6AAAAAAB////////////1AAAAAAAAAJ//////////0AAAAAAF///////////+AAAAAAAA"
"AAP//////////xAAAAAAT///////////oAAAAAAAAAAO//////////QAAAAAA///////////9wAAAAAAAAAAv/////////9QAAAAAB///////////0AAAAAA"
"AAAACf/////////2AAAAAADf//////////MAAAAAAAAAAI//////////cAAAAAAL//////////8wAAAAAAAAAAf/////////9wAAAAAAj//////////zAAAA"
"AAAAAAB//////////3AAAAAABf//////////MAAAAAAAAAAI//////////YAAAAAAB//////////9AAAAAAAAAAAn/////////9AAAAAAADP/////////3AA"
"AAAAAAAAC//////////yAAAAAAAH//////////oAAAAAAAAAAO/////////+AAAAAAAAL//////////gAAAAAAAAAD//////////sAAAAAAAAM//////////"
"UAAAAAAAAAn/////////9wAAAAAAAAX//////////QAAAAAAAAP//////////yAAAAAAAAAN//////////kAAAAAAAHP/////////7AAAAAAAAAAb///////"
"///5EAAAAAPP//////////UAAAAAAAAAAM///////////oQgElr///////////wAAAAAAAAAAAT///////////////////////////8wAAAAAAAAAAAI////"
"//////////////////////+AAAAAAAAAAAAAC//////////////////////////AAAAAAAAAAAAAAB3////////////////////////RAAAAAAAAAAAAAAAt"
"///////////////////////SAAAAAAAAAAAAAAAAHP////////////////////+xAAAAAAAAAAAAAAAAAAn///////////////////+AAAAAAAAAAAAAAAAA"
"AAAE3/////////////////wwAAAAAAAAAAAAAAAAAAAAAG3//////////////8UAAAAAAAAAAAAAAAAAAAAAAAAEnv//////////2DAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAANpve7/7cqFIAAAAAAAAAAAAAAAAAL///////////////////////////////9AAAAAAAAv///////////////////////////////0AAAAAAAC"
"////////////////////////////////QAAAAAAAL///////////////////////////////9AAAAAAAAv///////////////////////////////0AAAAAA"
"AC////////////////////////////////QAAAAAAAL///////////////////////////////9AAAAAAAAv///////////////////////////////0AAAA"
"AAAC////////////////////////////////QAAAAAAAL///////////////////////////////8gAAAAAAAv//////////////////////////////+gAA"
"AAAAAC///////////////////////////////zAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAN//////////UA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAF//////////0AAAAAAAAAAAAAAAAAAAAAAAAAAAAAz/////////9gAAAAAAAAAAAAAAAAAAAAAAAAAAAAT//////////g"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////////3AAAAAAAAAAAAAAAAAAAAAAAAAAAAA//////////+EAAAAAAAAAAAAAAAAAAAAAAAAAAAAK//////////"
"kAAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////////8gAAAAAAAAAAAAAAAAAAAAAAAAAAAAj/////////+gAAAAAAAAAAAAAAAAAAAAAAAAAAAAHv////////"
"/zAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAN//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAG////////"
"//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAz/////////9QAAAAAAAAAAAAAAAAAAAAAAAAAAAAT//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAC///////"
"///3AAAAAAAAAAAAAAAAAAAAAAAAAAAAA//////////+EAAAAAAAAAAAAAAAAAAAAAAAAAAAAK//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////"
"////8gAAAAAAAAAAAAAAAAAAAAAAAAAAAAj/////////+QAAAAAAAAAAAAAAAAAAAAAAAAAAAAHv/////////zAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/////"
"/////7AAAAAAAAAAAAAAAAAAAAAAAAAAAAAN//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAG//////////wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAz///"
"//////9QAAAAAAAAAAAAAAAAAAAAAAAAAAAAT//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////////2AAAAAAAAAAAAAAAAAAAAAAAAAAAAA///"
"///////+EAAAAAAAAAAAAAAAAAAAAAAAAAAAAK//////////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////////8QAAAAAAAAAAAAAAAAAAAAAAAAAAAAj/"
"////////+QAAAAAAAAAAAAAAAAAAAAAAAAAAAAHv/////////yAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAO"
"//////////MAAAAAAAAAAAAAAAAAAAAAAAAAAAAG//////////sAAAAAAAAAAAAAAAAAAAAAAAAAAAAAz/////////9QAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"T//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////////2AAAAAAAAAAAAAAAAAAAAAAAAAAAAA//////////+AAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AK//////////cAAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////////4QAAAAAAAAAAAAAAAAAAAAAAAAAAAAn/////////+AAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAHv/////////yAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAO//////////MAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAG//////////sAAAAAAAAAAAAAAAAAAAAAAAAAAAAA3/////////9AAAAAAAAAAAAAAAAAAAAAAAAAAAAAT//////////AAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAC//////////1AAAAAAAAAAAAAAAAAAAAAAAAAAAAA//////////9AAAAAAAAAAAAAAAAAAAAAAAAAAAAAK//////////cAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAACWKvO7//u3KhjAAAAAAAAAAAAAAAAAAAAAAAAABau/////////////8cgAAAAAAAAAAAAAAAAAAAABK//////////////////xQAAAAAAAAAA"
"AAAAAAAAK/////////////////////1AAAAAAAAAAAAAAAAAf///////////////////////kAAAAAAAAAAAAAAAr////////////////////////8EAAAAA"
"AAAAAAAAr//////////////////////////BAAAAAAAAAAAAf///////////////////////////oAAAAAAAAAAAL////////////////////////////1AA"
"AAAAAAAACv////////////////////////////0AAAAAAAAAAv/////////////////////////////1AAAAAAAAAH////////////xjEBJa////////////"
"oAAAAAAAAAv//////////+QAAAAAA8///////////gAAAAAAAADv/////////+IAAAAAAAHf//////////IAAAAAAAAf//////////YAAAAAAAAD////////"
"//9AAAAAAAAC//////////4AAAAAAAAAC//////////1AAAAAAAAP/////////+gAAAAAAAAAH//////////YAAAAAAAAv/////////4AAAAAAAAAAX/////"
"////9QAAAAAAAB//////////cAAAAAAAAABf/////////0AAAAAAAADv////////+AAAAAAAAAAF//////////IAAAAAAAAL/////////6AAAAAAAAAAj///"
"//////4AAAAAAAAAf/////////4AAAAAAAAADP////////+gAAAAAAAAAv/////////2AAAAAAAAA//////////0AAAAAAAAAAr/////////4gAAAAAAAd//"
"///////9AAAAAAAAAAAu/////////+QAAAAAA9//////////QAAAAAAAAAAAb//////////8YxASWv//////////kAAAAAAAAAAAAI//////////////////"
"////////oAAAAAAAAAAAAACP////////////////////////oAAAAAAAAAAAAAAATv/////////////////////+YAAAAAAAAAAAAAAAABjv////////////"
"///////5IAAAAAAAAAAAAAAAAAABfP////////////////2CAAAAAAAAAAAAAAAAAAAAAn3///////////////5yAAAAAAAAAAAAAAAAAAAAS///////////"
"/////////FAAAAAAAAAAAAAAAAAEz//////////////////////VAAAAAAAAAAAAAAAI////////////////////////+RAAAAAAAAAAAAAb////////////"
"//////////////0gAAAAAAAAAAAc///////////////////////////9IAAAAAAAAAAK///////////5YhASWO///////////AAAAAAAAAAF//////////+R"
"AAAAAAB///////////cAAAAAAAAA7/////////9gAAAAAAAAPv/////////xAAAAAAAAb/////////+AAAAAAAAAAF//////////gAAAAAAADP/////////h"
"AAAAAAAAAADP/////////gAAAAAAAf/////////4AAAAAAAAAAAG//////////MAAAAAAE//////////QAAAAAAAAAAAL/////////9gAAAAAAf/////////"
"8gAAAAAAAAAAAP/////////5AAAAAACP/////////xAAAAAAAAAAAA7/////////oAAAAAAJ//////////EAAAAAAAAAAADf////////+wAAAAAAn///////"
"//8gAAAAAAAAAAAP/////////7AAAAAACP/////////0AAAAAAAAAAAC//////////sAAAAAAH//////////gAAAAAAAAAAAb/////////+gAAAAAAX/////"
"/////hAAAAAAAAAADP/////////4AAAAAAA///////////gAAAAAAAAABf//////////UAAAAAAA7//////////2AAAAAAAAA+//////////8gAAAAAACv//"
"////////+RAAAAAAB////////////QAAAAAAAF////////////6VIQEljv///////////3AAAAAAAADf//////////////////////////////EAAAAAAAAG"
"//////////////////////////////gAAAAAAAAAC/////////////////////////////0QAAAAAAAAAC7///////////////////////////8wAAAAAAAA"
"AAA+//////////////////////////9QAAAAAAAAAAAAPf////////////////////////5QAAAAAAAAAAAAABv///////////////////////wwAAAAAAAA"
"AAAAAAAF3////////////////////+cAAAAAAAAAAAAAAAAAAGz//////////////////XEAAAAAAAAAAAAAAAAAAAACe+/////////////8gwAAAAAAAAAA"
"AAAAAAAAAAAAAAA2ir3u//7tyoZBAAAAAAAAAAAAAAAAAAAAAAAAAAACWKze/+7bliAAAAAAAAAAAAAAAAAAAAAAAAAAAAKM///////////pQAAAAAAAAAAA"
"AAAAAAAAAAAAAEv//////////////9UAAAAAAAAAAAAAAAAAAAAAA7/////////////////9QAAAAAAAAAAAAAAAAAAAB////////////////////4AAAAAA"
"AAAAAAAAAAAAG/////////////////////+xAAAAAAAAAAAAAAAAHf//////////////////////0gAAAAAAAAAAAAAAHP///////////////////////8EA"
"AAAAAAAAAAAAC//////////////////////////AAAAAAAAAAAAACP//////////////////////////gAAAAAAAAAAAA///////////////////////////"
"/0AAAAAAAAAAAL///////////6YhAkjv//////////0AAAAAAAAAAE///////////TAAAAABn//////////2AAAAAAAAAAv//////////SAAAAAAAI//////"
"////4AAAAAAAAAH//////////0AAAAAAAADP/////////2AAAAAAAABv/////////6AAAAAAAAAE//////////wAAAAAAAAK//////////UAAAAAAAAADf//"
"///////zAAAAAAAA3/////////8AAAAAAAAAAI//////////gAAAAAAAH//////////AAAAAAAAAAAb//////////QAAAAAAA//////////6AAAAAAAAAAA/"
"//////////IAAAAAAF//////////kAAAAAAAAAAC//////////9QAAAAAAb/////////+AAAAAAAAAAAH//////////5AAAAAABv/////////4AAAAAAAAAA"
"Af//////////wAAAAAAG//////////kAAAAAAAAAAC///////////gAAAAAAb/////////+gAAAAAAAAAAP///////////IAAAAABf/////////8AAAAAAAA"
"AABv//////////8wAAAAAD//////////8AAAAAAAAAAI///////////1AAAAAAH//////////0AAAAAAAAAA3///////////YAAAAAAN//////////oAAAAA"
"AAAAP///////////9wAAAAAAn//////////zAAAAAAAADP///////////4AAAAAABP//////////0QAAAAAACP////////////gAAAAAAA7//////////9MA"
"AAAAGf////////////+QAAAAAAB////////////6YhAkjv/////////////5AAAAAAAB7///////////////////////////////gAAAAAAABv//////////"
"////////////////////+AAAAAAAAAv//////////////////////////////3AAAAAAAAAd//////////////////////////////YAAAAAAAAALv//////"
"//////////////////////9QAAAAAAAAAD3////////////////////////////zAAAAAAAAAAAs/////////////////9//////////IAAAAAAAAAAACP//"
"/////////////4X/////////4AAAAAAAAAAAAAKv////////////+iB/////////+wAAAAAAAAAAAAAAKN/////////+kwAJ/////////5AAAAAAAAAAAAAA"
"AAAmm97//spzAAAAz/////////UAAAAAAAAAAAAAAAAAAAAAAAAAAAAAL/////////8QAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////AAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAM/////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAF//////////IAAAAAAAAAAAAAAAAAAAAAAAAAAAAA3/////////sAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAn/////////9QAAAAAAAAAAAAAAAAAAAAAAAAAAAAf//////////QAAAAAAAAAAA6QAAAAAAAAAAAAAAAf//////////1AAAAAAAAAA"
"AD/8UAAAAAAAAAAAACv//////////8AAAAAAAAAAAAP//+pAAAAAAAAAAp////////////MAAAAAAAAAAAA/////64UyEBI1nf////////////gAAAAAAAAA"
"AAAD//////////////////////////sAAAAAAAAAAAAAP/////////////////////////0QAAAAAAAAAAAAA/////////////////////////4gAAAAAAAA"
"AAAAAD////////////////////////4gAAAAAAAAAAAAAAP///////////////////////wgAAAAAAAAAAAAAAA///////////////////////oQAAAAAAAA"
"AAAAAAAD/////////////////////+UAAAAAAAAAAAAAAAAAP////////////////////pEAAAAAAAAAAAAAAAAAADjf////////////////6BAAAAAAAAAA"
"AAAAAAAAAAAAN77////////////ZQAAAAAAAAAAAAAAAAAAAAAAAAAACV5vN7v7tyoUgAAAAAAAAAAAAAAAAAAAAAAAAAAAUaKzd7/7tuXQQAAAAAAAAAAAA"
"AAAAAANp3////////////8cgAAAAAAAAAAAAACau/////////////////7MAAAAAAAAAAAAO////////////////////+hAAAAAAAAAAAO//////////////"
"///////+MAAAAAAAAAAO//////////////////////5AAAAAAAAAAO///////////////////////jAAAAAAAAAO///////////////////////9AAAAAAAA"
"AO////////////////////////cAAAAAAAAO////////////////////////4QAAAAAAAO////////////////////////9QAAAAAAAO//////2WMQAUjf//"
"////////+gAAAAAAAO////6DAAAAAAAI///////////gAAAAAAAO///FAAAAAAAAAAf//////////xAAAAAAAO/9UAAAAAAAAAAADP/////////zAAAAAAAO"
"5wAAAAAAAAAAAAB//////////0AAAAAAAKIAAAAAAAAAAAAABP/////////1AAAAAAAAAAAAAAAAAAAAAAA//////////0AAAAAAAAAAAAAAAAAAAAAABP//"
"///////zAAAAAAAAAAAAAAAAAAAAAAB//////////xAAAAAAAAAAAAAAAAAAAAAADf/////////QAAAAAAAAAAAAAAAAAAAAAAb/////////+QAAAAAAAAAA"
"AAAAAAAAAAAC7/////////9QAAAAAAAAAAAAAAAAAAAAAc//////////0AAAAAAAAAAAAAAAAAAAAAC///////////YAAAAAAAAAAAAAAAAAAAABv///////"
"///8AAAAAAAAAAAAAAAAAAAAAc///////////iAAAAAAAAAAAAAAAAAAAALf//////////9QAAAAAAAAAAAAAAAAAAAD7///////////cAAAAAAAAAAAAAAA"
"AAAAA+///////////4AAAAAAAAAAAAAAAAAAAAPv//////////+AAAAAAAAAAAAAAAAAAAAD7///////////cAAAAAAAAAAAAAAAAAAAAd///////////1AA"
"AAAAAAAAAAAAAAAAAAC///////////5AAAAAAAAAAAAAAAAAAAAAb//////////+MAAAAAAAAAAAAAAAAAAAAA7//////////jAAAAAAAAAAAAAAAAAAAAAF"
"//////////8wAAAAAAAAAAAAAAAAAAAAAJ//////////cAAAAAAAAAAAAAAAAAAAAAAN/////////+EAAAAAAAAAAAAAAAAAAAAAAP/////////6AAAAAAAA"
"AAAAAAAAAAAAAAAP/////////4AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf////"
"/////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAA"
"AAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf//////"
"///3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAA"
"AAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAAAAAAAf/////////3AAAAAAAAAAAAAAAAAADv////////////"
"////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv////////////"
"////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv////////////"
"////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv////////////"
"////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv////////////////////////////sAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv////////////"
"///////////////xAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv////////////"
"///////////////xAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv////////////"
"///////////////xAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv///////////////////////////xAAAAAAAAAADv////////////"
"///////////////xAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AAAAAAAAAAAAAAAAAAAAAAAAAAAADv/////////5AA"
"AAAAAAAAAAAAAAAAAAAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////"
"////////////////+gAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////"
"////////////////+gAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////"
"////////////////+gAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////////////////////+gAAAAAAAADv////////////"
"////////////////+gAAAAAAAADv///////////AAAAAAAAAAAAAAAL/////////+QAAAAAAAAAA7///////////9QAAAAAAAAAAAAAC//////////kAAAAA"
"AAAAAO////////////0AAAAAAAAAAAAAAv/////////5AAAAAAAAAADv////////////YAAAAAAAAAAAAAL/////////+QAAAAAAAAAA7////////////+EA"
"AAAAAAAAAAAC//////////kAAAAAAAAAAO/////////////3AAAAAAAAAAAAAv/////////5AAAAAAAAAADv/////////////hAAAAAAAAAAAAL/////////"
"+QAAAAAAAAAA7/////////////+AAAAAAAAAAAAC//////////kAAAAAAAAAAO//////////////8gAAAAAAAAAAAv/////////5AAAAAAAAAADv////////"
"//////kAAAAAAAAAAAL/////////+QAAAAAAAAAA7///////////////IAAAAAAAAAAC//////////kAAAAAAAAAAO///////////////6AAAAAAAAAAAv//"
"///////5AAAAAAAAAADv///////////////zAAAAAAAAAAL/////////+QAAAAAAAAAA7///////////////+wAAAAAAAAAC//////////kAAAAAAAAAAO//"
"//////////////9AAAAAAAAAAv/////////5AAAAAAAAAADv////////////////wAAAAAAAAAL/////////+QAAAAAAAAAA7/////////////////UAAAAA"
"AAAC//////////kAAAAAAAAAAO/////////////////9AAAAAAAAAv/////////5AAAAAAAAAADv/////////////////2AAAAAAAAL/////////+QAAAAAA"
"AAAA7//////////////////QAAAAAAAC//////////kAAAAAAAAAAO/////////97///////9wAAAAAAAv/////////5AAAAAAAAAADv/////////H//////"
"//4QAAAAAAL/////////+QAAAAAAAAAA7/////////we////////gAAAAAAC//////////kAAAAAAAAAAO/////////8B////////+EAAAAAAv/////////5"
"AAAAAAAAAADv/////////ADf///////5AAAAAAL/////////+QAAAAAAAAAA7/////////wAb////////yAAAAAC//////////kAAAAAAAAAAO/////////8"
"AAz///////+gAAAAAv/////////5AAAAAAAAAADv/////////AAF////////8wAAAAL/////////+QAAAAAAAAAA7/////////wAAM////////sAAAAC////"
"//////kAAAAAAAAAAO/////////8AABP////////QAAAAv/////////5AAAAAAAAAADv/////////AAAC////////8AAAAL/////////+QAAAAAAAAAA7///"
"//////wAAAP////////1AAAC//////////kAAAAAAAAAAO/////////8AAAAr////////AAAAv/////////5AAAAAAAAAADv/////////AAAAC////////9g"
"AAL/////////+QAAAAAAAAAA7/////////wAAAAJ////////0AAC//////////kAAAAAAAAAAO/////////8AAAAAe////////YAAv/////////5AAAAAAAA"
"AADv/////////AAAAACP///////+EAL/////////+QAAAAAAAAAA7/////////wAAAAAHv///////3AC//////////kAAAAAAAAAAO/////////8AAAAAAf/"
"///////hAv/////////5AAAAAAAAAADv/////////AAAAAAB3///////+AL/////////+QAAAAAAAAAA7/////////wAAAAAAG////////8i//////////kA"
"AAAAAAAAAO/////////8AAAAAAAN////////kv/////////5AAAAAAAAAADv/////////AAAAAAABf////////T/////////+QAAAAAAAAAA7/////////wA"
"AAAAAADP///////8//////////kAAAAAAAAAAO/////////8AAAAAAAAT//////////////////5AAAAAAAAAADv/////////AAAAAAAAAv/////////////"
"////+QAAAAAAAAAA7/////////wAAAAAAAAD//////////////////kAAAAAAAAAAO/////////8AAAAAAAAAK/////////////////5AAAAAAAAAADv////"
"/////AAAAAAAAAAv////////////////+QAAAAAAAAAA7/////////wAAAAAAAAACf////////////////kAAAAAAAAAAO/////////8AAAAAAAAAAL/////"
"///////////5AAAAAAAAAADv/////////AAAAAAAAAAAj///////////////+QAAAAAAAAAA7/////////wAAAAAAAAAAB7///////////////kAAAAAAAAA"
"AO/////////8AAAAAAAAAAAH///////////////5AAAAAAAAAADv/////////AAAAAAAAAAAAe//////////////+QAAAAAAAAAA7/////////wAAAAAAAAA"
"AABv//////////////kAAAAAAAAAAO/////////8AAAAAAAAAAAADf/////////////5AAAAAAAAAADv/////////AAAAAAAAAAAAAX/////////////+QAA"
"AAAAAAAA7/////////wAAAAAAAAAAAAAz/////////////kAAAAAAAAAAO/////////8AAAAAAAAAAAAAF/////////////5AAAAAAAAAADv/////////AAA"
"AAAAAAAAAAAM////////////+QAAAAAAAAAA7/////////wAAAAAAAAAAAAABP////////////kAAAAAAAAAAO/////////8AAAAAAAAAAAAAAC/////////"
"///5AAAAAAAAAADv/////////AAAAAAAAAAAAAAAP///////////+QAAAAAAAAAAAAAAAAAAAVebzu/+7dy5dkIAAAAAAAAAAAAAAAAAAAAAAAAAA43/////"
"/////////sl0EAAAAAAAAAAAAAAAAAAAAG3////////////////////JUQAAAAAAAAAAAAAAAAXf///////////////////////6AAAAAAAAAAAAAAAa////"
"/////////////////////7AAAAAAAAAAAAAALf/////////////////////////7AAAAAAAAAAAAAC3//////////////////////////7AAAAAAAAAAAAAc"
"///////////////////////////7AAAAAAAAAAAACf///////////////////////////7AAAAAAAAAAAAT////////////////////////////7AAAAAAAA"
"AAAAz////////////////////////////7AAAAAAAAAAAD/////////////////////////////7AAAAAAAAAAAJ///////////+t1MRABI1et///////7AA"
"AAAAAAAAAO//////////5xAAAAAAAAAAFJ3////7AAAAAAAAAAAv/////////9IAAAAAAAAAAAAAAnz//7AAAAAAAAAABf/////////zAAAAAAAAAAAAAAAA"
"A577AAAAAAAAAAB/////////+wAAAAAAAAAAAAAAAAAAF5AAAAAAAAAACf////////9wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACv////////9QAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAACv////////9gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACv////////+gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACf/////////zAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAB//////////9MAAAAAAAAAAAAAAAAAAAAAAAAAAAAABf//////////+TAAAAAAAAAAAAAAAAAAAAAAAAAAAAAv////////"
"////2EEAAAAAAAAAAAAAAAAAAAAAAAAAAN///////////////adBAAAAAAAAAAAAAAAAAAAAAAAH//////////////////2nQQAAAAAAAAAAAAAAAAAAAB//"
"///////////////////8hAAAAAAAAAAAAAAAAAAAj//////////////////////+kwAAAAAAAAAAAAAAAAHf///////////////////////8UAAAAAAAAAAA"
"AAAAA+/////////////////////////EAAAAAAAAAAAAAAAE7/////////////////////////kQAAAAAAAAAAAAAAPv/////////////////////////CAA"
"AAAAAAAAAAAAAb/////////////////////////9EAAAAAAAAAAAAAAAXf////////////////////////wAAAAAAAAAAAAAAAAFz///////////////////"
"////9wAAAAAAAAAAAAAAAAA43//////////////////////hAAAAAAAAAAAAAAAAAAA3rv///////////////////4AAAAAAAAAAAAAAAAAAAAACWc//////"
"///////////+AAAAAAAAAAAAAAAAAAAAAAAAA2rv//////////////MAAAAAAAAAAAAAAAAAAAAAAAAAADjv////////////cAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAG7///////////oAAAAAAAAAAAAAAAAAAAAAAAAAAAAAG///////////wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAe//////////0AAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAH//////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC//////////4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//////////0AAAAAAAAqIA"
"AAAAAAAAAAAAAAAAAAAB//////////0AAAAAAAAv+SAAAAAAAAAAAAAAAAAAAD//////////sAAAAAAAAv//kgAAAAAAAAAAAAAAAAAI//////////kAAAAA"
"AAAv///7QAAAAAAAAAAAAAAAAu//////////cAAAAAAAAv/////YMAAAAAAAAAAAAAPf//////////QAAAAAAAAv///////YQQAAAAAAAAAY7//////////+"
"EAAAAAAAAv/////////8llMRABJHv////////////6AAAAAAAAAv///////////////////////////////1AAAAAAAAAv//////////////////////////"
"/////QAAAAAAAAAv//////////////////////////////9QAAAAAAAAAv//////////////////////////////oAAAAAAAAAAv////////////////////"
"/////////9EAAAAAAAAAAv/////////////////////////////jAAAAAAAAAAAv////////////////////////////0gAAAAAAAAAAAZ7/////////////"
"/////////////6EAAAAAAAAAAAAABa7///////////////////////1QAAAAAAAAAAAAAAAABIz////////////////////FAAAAAAAAAAAAAAAAAAAAAUe+"
"//////////////63IAAAAAAAAAAAAAAAAAAAAAAAAAE2ibze7//u26hjAAAAAAAAAAAAAACP//////////////////////////////////////iP////////"
"//////////////////////////////iP//////////////////////////////////////iP//////////////////////////////////////iP////////"
"//////////////////////////////iP//////////////////////////////////////iP//////////////////////////////////////iP////////"
"//////////////////////////////iP//////////////////////////////////////iP//////////////////////////////////////iP////////"
"//////////////////////////////iP//////////////////////////////////////gAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAA"
"AAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAAAAAAAAAAAAAAABP//////////QAAAAAAAAAAAAAA=";


static uint32_t g_hr[HR_W * HR_H];
static uint32_t g_bg[HR_W * HR_H];
static uint8_t  g_fgd[FG_NDATA];

static void hr_b64(void)
{
    static signed char T[256];
    const char *p = fg_b64;
    uint32_t acc = 0;
    int bits = 0, i;
    size_t n = 0;
    for (i = 0; i < 256; i++) T[i] = -1;
    for (i = 0; i < 26; i++) { T['A' + i] = (signed char)i; T['a' + i] = (signed char)(26 + i); }
    for (i = 0; i < 10; i++) T['0' + i] = (signed char)(52 + i);
    T['+'] = 62; T['/'] = 63;
    for (; *p && n < FG_NDATA; p++) {
        if (T[(unsigned char)*p] < 0) continue;
        acc = (acc << 6) | (uint32_t)T[(unsigned char)*p];
        bits += 6;
        if (bits >= 8) { bits -= 8; g_fgd[n++] = (uint8_t)(acc >> bits); }
    }
}

/* fondo: degradado azul noche -> morado con estrellas pequenas (provisional, distinto de NesNet) */
static void hr_make_bg(void)
{
    uint32_t rs = 0xA57A0001u;
    int x, y, i;
    for (y = 0; y < HR_H; y++) {
        int t = y * 256 / HR_H;
        int r = (8 * (256 - t) + 34 * t) >> 8, g = (12 * (256 - t) + 14 * t) >> 8, b = (40 * (256 - t) + 66 * t) >> 8;
        for (x = 0; x < HR_W; x++) {
            int dx = (x - 640) / 8, w = 40 - (dx * dx) / 160;      /* brillo suave al centro */
            int rr = r, gg = g, bb = b;
            if (w > 0) { rr += w / 5; gg += w / 4; bb += w / 2; }
            g_bg[y * HR_W + x] = 0xFF000000u | ((uint32_t)rr << 16) | ((uint32_t)gg << 8) | (uint32_t)bb;
        }
    }
    for (i = 0; i < 260; i++) {
        int sx, sy, v;
        rs = rs * 1103515245u + 12345u; sx = (int)((rs >> 8) % HR_W);
        rs = rs * 1103515245u + 12345u; sy = (int)((rs >> 8) % HR_H);
        rs = rs * 1103515245u + 12345u; v = 70 + (int)((rs >> 8) % 120);
        g_bg[sy * HR_W + sx] = 0xFF000000u | ((uint32_t)v << 16) | ((uint32_t)v << 8) | (uint32_t)(v + 40 > 255 ? 255 : v + 40);
    }
}

static void hr_rect(int x0, int y0, int x1, int y1, uint32_t col, int alpha)   /* x1,y1 exclusivos; alpha 0..256 */
{
    int x, y;
    int cr = (int)((col >> 16) & 255), cg = (int)((col >> 8) & 255), cb = (int)(col & 255);
    if (x0 < 0) x0 = 0;
    if (y0 < 0) y0 = 0;
    if (x1 > HR_W) x1 = HR_W;
    if (y1 > HR_H) y1 = HR_H;
    for (y = y0; y < y1; y++)
        for (x = x0; x < x1; x++) {
            uint32_t *d = &g_hr[y * HR_W + x];
            if (alpha >= 256) { *d = 0xFF000000u | (col & 0xFFFFFF); continue; }
            {
                int r = (int)((*d >> 16) & 255), g = (int)((*d >> 8) & 255), b = (int)(*d & 255);
                r = (r * (256 - alpha) + cr * alpha) >> 8; g = (g * (256 - alpha) + cg * alpha) >> 8; b = (b * (256 - alpha) + cb * alpha) >> 8;
                *d = 0xFF000000u | ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
            }
        }
}

static void hr_frame_rect(int x0, int y0, int x1, int y1, int t, uint32_t col)
{
    hr_rect(x0, y0, x1, y0 + t, col, 256); hr_rect(x0, y1 - t, x1, y1, col, 256);
    hr_rect(x0, y0, x0 + t, y1, col, 256); hr_rect(x1 - t, y0, x1, y1, col, 256);
}

static void hr_panel(int x0, int y0, int x1, int y1)
{
    hr_rect(x0, y0, x1, y1, 0xFF0A0C24u, 210);
    hr_frame_rect(x0, y0, x1, y1, 2, 0xFF4A5AA8u);
}

static const FGlyph *hr_glyph(int sz, int cp)
{
    int lo = fg_start[sz], hi = fg_start[sz + 1] - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (fg_tab[mid].cp == cp) return &fg_tab[mid];
        if (fg_tab[mid].cp < cp) lo = mid + 1; else hi = mid - 1;
    }
    return NULL;
}

/* siguiente caracter UTF-8 (1 y 2 bytes); lo demas sale como '?' */
static int hr_next(int sz, const char **ps)
{
    const unsigned char *p = (const unsigned char *)*ps;
    int c = *p++;
    if (c >= 0xC2 && c <= 0xDF && (*p & 0xC0) == 0x80) { c = ((c & 0x1F) << 6) | (*p & 0x3F); p++; }
    else if (c >= 0xE0 && c <= 0xEF && (p[0] & 0xC0) == 0x80 && (p[1] & 0xC0) == 0x80) { c = '?'; p += 2; }
    else if (c >= 0xF0 && c <= 0xF4 && (p[0] & 0xC0) == 0x80 && (p[1] & 0xC0) == 0x80 && (p[2] & 0xC0) == 0x80) { c = '?'; p += 3; }
    else if (c >= 0x80) c = '?';
    if (c < 32 || (c > 126 && c < 0xA0)) c = '?';
    if ((sz == FS_H || sz == FS_X) && c >= 'a' && c <= 'z') c -= 32;
    *ps = (const char *)p;
    return c;
}

static int hr_cw(int sz, int cp)
{
    const FGlyph *g = hr_glyph(sz, cp);
    if (!g && cp != '?') g = hr_glyph(sz, '?');
    return g ? g->adv : fg_asc[sz] / 3;
}

static int hr_tw(const char *s, int sz)
{
    int w = 0;
    while (*s) w += hr_cw(sz, hr_next(sz, &s));
    return w;
}

static void hr_glyph_draw(int x, int base, const FGlyph *g, uint32_t col)
{
    int gx, gy, cr = (int)((col >> 16) & 255), cg = (int)((col >> 8) & 255), cb = (int)(col & 255);
    if (!g || !g->w) return;
    for (gy = 0; gy < g->h; gy++) {
        int py = base + g->by + gy;
        if (py < 0 || py >= HR_H) continue;
        for (gx = 0; gx < g->w; gx++) {
            int px = x + g->bx + gx, idx = gy * g->w + gx, a;
            uint8_t v;
            if (px < 0 || px >= HR_W) continue;
            v = g_fgd[g->off + (uint32_t)(idx >> 1)];
            a = (idx & 1) ? (v & 15) : (v >> 4);
            if (!a) continue;
            a = a * 17; a += a >> 7;
            {
                uint32_t *d = &g_hr[py * HR_W + px];
                int r = (int)((*d >> 16) & 255), gg = (int)((*d >> 8) & 255), b = (int)(*d & 255);
                r = (r * (256 - a) + cr * a) >> 8; gg = (gg * (256 - a) + cg * a) >> 8; b = (b * (256 - a) + cb * a) >> 8;
                *d = 0xFF000000u | ((uint32_t)r << 16) | ((uint32_t)gg << 8) | (uint32_t)b;
            }
        }
    }
}

static int hr_text(int x, int base, const char *s, int sz, uint32_t col, int shadow)
{
    int x0 = x;
    while (*s) {
        int cp = hr_next(sz, &s);
        const FGlyph *g = hr_glyph(sz, cp);
        if (!g) g = hr_glyph(sz, '?');
        if (g) {
            if (shadow) hr_glyph_draw(x + shadow, base + shadow, g, HC_SHAD);
            hr_glyph_draw(x, base, g, col);
            x += g->adv;
        } else x += fg_asc[sz] / 3;
    }
    return x - x0;
}

static void hr_textc(int cx, int base, const char *s, int sz, uint32_t col) { hr_text(cx - hr_tw(s, sz) / 2, base, s, sz, col, 2); }

/* copia s en out acortada con "..." para que mida como maximo maxw pixeles (sin cortar letras UTF-8) */
static void fit_px(const char *s, int sz, int maxw, char *out, size_t cap)
{
    const char *p = s;
    int w = 0, dots = hr_tw("...", sz);
    size_t keep = 0;
    if (hr_tw(s, sz) <= maxw) { snprintf(out, cap, "%s", s); return; }
    while (*p) {
        const char *q = p;
        int cw = hr_cw(sz, hr_next(sz, &q));
        if (w + cw + dots > maxw) break;
        w += cw;
        p = q;
        keep = (size_t)(p - s);
    }
    if (keep + 4 > cap) keep = cap > 4 ? cap - 4 : 0;
    memcpy(out, s, keep);
    memcpy(out + keep, "...", 4);
}

static void hr_tri(int x, int yc, int h, uint32_t col)
{
    int i, j;
    for (i = 0; i < h; i++) {
        int half = i < h / 2 ? i : h - 1 - i;
        for (j = 0; j <= half; j++) hr_rect(x + j * 2, yc - h / 2 + i, x + j * 2 + 2, yc - h / 2 + i + 1, col, 256);
    }
}

static void hr_px(int x, int y, uint32_t col, int a)
{
    uint32_t *d;
    int r, g, b;
    if (x < 0 || y < 0 || x >= HR_W || y >= HR_H) return;
    d = &g_hr[y * HR_W + x];
    r = (int)((*d >> 16) & 255); g = (int)((*d >> 8) & 255); b = (int)(*d & 255);
    r = (r * (256 - a) + (int)((col >> 16) & 255) * a) >> 8;
    g = (g * (256 - a) + (int)((col >> 8) & 255) * a) >> 8;
    b = (b * (256 - a) + (int)(col & 255) * a) >> 8;
    *d = 0xFF000000u | ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b;
}

static void hr_disc(int cx, int cy, int r, uint32_t col)
{
    int x, y;
    for (y = cy - r - 1; y <= cy + r + 1; y++)
        for (x = cx - r - 1; x <= cx + r + 1; x++) {
            int d2 = (x - cx) * (x - cx) + (y - cy) * (y - cy);
            if (d2 <= (r - 1) * (r - 1)) hr_px(x, y, col, 256);
            else if (d2 <= r * r) hr_px(x, y, col, 160);
        }
}

/* insignia de boton: "X", "O", "\x01" = cuadrado, "\x02" = triangulo, u otro texto (START) */
static int hr_badge(int x, int y, const char *label, uint32_t col)
{
    int w = 34, tw;
    if ((label[0] == 1 || label[0] == 2) && !label[1]) {
        int r;
        hr_disc(x + 17, y + 17, 17, HC_WHITE);
        hr_disc(x + 17, y + 17, 15, col);
        if (label[0] == 1) hr_frame_rect(x + 10, y + 10, x + 24, y + 24, 2, HC_WHITE);
        else {
            for (r = 0; r < 15; r++) {
                int half = r * 9 / 14, yy = y + 9 + r;
                hr_rect(x + 17 - half - 1, yy, x + 17 - half + 1, yy + 1, HC_WHITE, 256);
                hr_rect(x + 17 + half - 1, yy, x + 17 + half + 1, yy + 1, HC_WHITE, 256);
            }
            hr_rect(x + 8, y + 23, x + 27, y + 25, HC_WHITE, 256);
        }
        return 34;
    }
    tw = hr_tw(label, FS_S);
    if (tw > 20) w = tw + 24;
    hr_disc(x + 17, y + 17, 17, HC_WHITE);
    hr_disc(x + 17, y + 17, 15, col);
    if (w > 34) {
        hr_disc(x + w - 17, y + 17, 17, HC_WHITE);
        hr_rect(x + 17, y, x + w - 17, y + 34, HC_WHITE, 256);
        hr_disc(x + w - 17, y + 17, 15, col);
        hr_rect(x + 17, y + 2, x + w - 17, y + 32, col, 256);
    }
    hr_text(x + (w - tw) / 2, y + 25, label, FS_S, HC_WHITE, 0);
    return w;
}

typedef struct { const char *b; const char *t; uint32_t c; } HHint;
static int hint_w(const HHint *h) { int bw = (h->b[0] == 1 || h->b[0] == 2) && !h->b[1] ? 34 : (hr_tw(h->b, FS_S) > 20 ? hr_tw(h->b, FS_S) + 24 : 34); return bw + 10 + hr_tw(h->t, FS_S); }
static void hr_hints(const HHint *h, int n)
{
    int i, total = 0, x, y = 664;
    for (i = 0; i < n; i++) total += hint_w(&h[i]);
    total += 40 * (n - 1);
    x = (HR_W - total) / 2;
    for (i = 0; i < n; i++) {
        int bw = hr_badge(x, y, h[i].b, h[i].c);
        x += bw + 10;
        x += hr_text(x, y + 25, h[i].t, FS_S, HC_DIM, 2) + 40;
    }
}

static int g_hr_ready;
static void hr_init(void)
{
    if (g_hr_ready) return;
    hr_b64();
    hr_make_bg();
    g_hr_ready = 1;
}

/* fondo + encabezado: "NOVASYNC" y el subtitulo de la pantalla; a la derecha, estado de la conexion */
static char g_peer_txt[64];
static void hr_head(const char *sub)
{
    int x = 70;
    hr_init();
    memcpy(g_hr, g_bg, sizeof g_hr);
    hr_rect(56, 58, 62, 132, HC_CYAN, 256);
    x += hr_text(x, 104, "NOVA", FS_H, HC_WHITE, 3);
    x += hr_text(x + 4, 104, "SYNC", FS_H, HC_CYAN, 3) + 4;
    hr_text(x + 14, 104, APP_VER, FS_S, HC_DIM, 2);
    if (sub) hr_text(72, 140, sub, FS_M, HC_DIM, 2);
    if (g_peer_txt[0]) {
        int w = hr_tw(g_peer_txt, FS_S);
        hr_disc(HR_W - 90 - w, 92, 7, HC_GREEN);
        hr_text(HR_W - 74 - w, 100, g_peer_txt, FS_S, HC_GREEN, 2);
    }
    hr_rect(56, 160, HR_W - 56, 162, 0xFF3A4688u, 256);
}

/* fila de lista: barra morada con flecha si esta marcada */
static void hr_row(int x, int y, int w, int h, const char *txt, const char *right, int sel, int dim)
{
    int base = y + h / 2 + 11;
    char t[300];
    int rw = right ? hr_tw(right, FS_M) : 0;
    if (sel) { hr_rect(x, y, x + w, y + h, HC_ACC, 256); hr_tri(x + 14, y + h / 2, 20, HC_WHITE); }
    fit_px(txt, FS_M, w - 64 - (rw ? rw + 30 : 0), t, sizeof t);
    hr_text(x + 46, base, t, FS_M, sel ? HC_WHITE : (dim ? HC_MUTE : HC_DIM), 2);
    if (right) hr_text(x + w - 20 - rw, base, right, FS_M, sel ? HC_WHITE : (dim ? HC_MUTE : HC_DIM), 2);
}

static void hr_bar(int x0, int y0, int x1, int y1, uint64_t num, uint64_t den, uint32_t col)
{
    int w = x1 - x0, f;
    hr_rect(x0, y0, x1, y1, 0xFF1A1E44u, 256);
    if (den == 0) f = 0;
    else f = (int)((double)num / (double)den * (double)w);
    if (f > w) f = w;
    if (f > 0) hr_rect(x0, y0, x0 + f, y1, col, 256);
    hr_frame_rect(x0, y0, x1, y1, 2, 0xFF4A5AA8u);
}

static void hr_arrow(int cx, int cy, int up)
{
    int r;
    for (r = 0; r < 12; r++) {
        int half = up ? r : 11 - r;
        hr_rect(cx - half, cy - 6 + r, cx + half + 1, cy - 5 + r, HC_DIM, 256);
    }
}

/* ------------------------------------------------------------------ */
/* Plataforma: video (CPU directo, como NesNet con render=cpu), mando   */
/* ------------------------------------------------------------------ */

#ifdef NOVA_PS3
static uint32_t g_ui_prev, g_rep_t, g_rep_bits;

#define CB_SIZE   0x100000
#define HOST_SIZE (32 * 1024 * 1024)
#define GCM_LABEL_INDEX 255

static gcmContextData *g_ctx;
static u32 g_dw, g_dh, g_pitch, g_off[2], g_dpitch, g_doff;
static u32 g_cur, g_first = 1, g_label = 1;
static u32 *g_cbuf[2], *g_dbuf;
static padData g_pd;

static void gpu_wait_finish(void)
{
    int guard = 0;
    rsxSetWriteBackendLabel(g_ctx, GCM_LABEL_INDEX, g_label);
    rsxFlushBuffer(g_ctx);
    while (*(vu32 *)gcmGetLabelAddress(GCM_LABEL_INDEX) != g_label) {
        usleep(30);
        if ((++guard & 0x3FF) == 0) pump();
        if (guard > 100000) { logf_("AVISO: gpu_wait_finish agoto el tiempo (3 s)"); break; }
    }
    ++g_label;
}

static void gpu_wait_idle(void)
{
    rsxSetWriteBackendLabel(g_ctx, GCM_LABEL_INDEX, g_label);
    rsxSetWaitLabel(g_ctx, GCM_LABEL_INDEX, g_label);
    ++g_label;
    gpu_wait_finish();
}

static void gpu_set_target(u32 idx)
{
    gcmSurface sf;
    memset(&sf, 0, sizeof sf);
    sf.colorFormat      = GCM_SURFACE_X8R8G8B8;
    sf.colorTarget      = GCM_SURFACE_TARGET_0;
    sf.colorLocation[0] = GCM_LOCATION_RSX;
    sf.colorOffset[0]   = g_off[idx];
    sf.colorPitch[0]    = g_pitch;
    sf.colorLocation[1] = GCM_LOCATION_RSX;
    sf.colorLocation[2] = GCM_LOCATION_RSX;
    sf.colorLocation[3] = GCM_LOCATION_RSX;
    sf.colorOffset[1]   = 0;
    sf.colorOffset[2]   = 0;
    sf.colorOffset[3]   = 0;
    sf.colorPitch[1]    = 64;
    sf.colorPitch[2]    = 64;
    sf.colorPitch[3]    = 64;
    sf.depthFormat      = GCM_SURFACE_ZETA_Z16;
    sf.depthLocation    = GCM_LOCATION_RSX;
    sf.depthOffset      = g_doff;
    sf.depthPitch       = g_dpitch;
    sf.type             = GCM_SURFACE_TYPE_LINEAR;
    sf.antiAlias        = GCM_SURFACE_CENTER_1;
    sf.width            = g_dw;
    sf.height           = g_dh;
    sf.x                = 0;
    sf.y                = 0;
    rsxSetSurface(g_ctx, &sf);
}

static void gpu_init(void)
{
    videoState state;
    videoConfiguration vconfig;
    videoResolution res;
    void *host_addr = memalign(1024 * 1024, HOST_SIZE);
    int rid;

    rsxInit(&g_ctx, CB_SIZE, HOST_SIZE, host_addr);
    videoGetState(0, 0, &state);
    rid = (int)state.displayMode.resolution;
    logf_("video: modo de la TV resolucion id=%d", rid);
    if (rid != VIDEO_RESOLUTION_720 && videoGetResolutionAvailability(VIDEO_PRIMARY, VIDEO_RESOLUTION_720, VIDEO_ASPECT_AUTO, 0) == 1) {
        rid = VIDEO_RESOLUTION_720;
        logf_("video: uso 720p");
    }
    videoGetResolution(rid, &res);
    state.displayMode.resolution = (u8)rid;

    memset(&vconfig, 0, sizeof vconfig);
    vconfig.resolution = state.displayMode.resolution;
    vconfig.format     = VIDEO_BUFFER_FORMAT_XRGB;
    vconfig.pitch      = res.width * sizeof(u32);

    gpu_wait_idle();
    videoConfigure(0, &vconfig, NULL, 0);
    videoGetState(0, 0, &state);
    logf_("video: configurado %ux%u", (unsigned)res.width, (unsigned)res.height);

    gcmSetFlipMode(GCM_FLIP_VSYNC);

    g_dw = res.width;
    g_dh = res.height;
    g_pitch = g_dw * sizeof(u32);
    g_cbuf[0] = (u32 *)rsxMemalign(64, g_dh * g_pitch);
    g_cbuf[1] = (u32 *)rsxMemalign(64, g_dh * g_pitch);
    rsxAddressToOffset(g_cbuf[0], &g_off[0]);
    rsxAddressToOffset(g_cbuf[1], &g_off[1]);
    gcmSetDisplayBuffer(0, g_off[0], g_pitch, g_dw, g_dh);
    gcmSetDisplayBuffer(1, g_off[1], g_pitch, g_dw, g_dh);

    g_dpitch = g_dw * sizeof(u32);
    g_dbuf = (u32 *)rsxMemalign(64, (g_dh * g_dpitch) * 2);
    rsxAddressToOffset(g_dbuf, &g_doff);

    memset(g_cbuf[0], 0, g_dh * g_pitch);
    memset(g_cbuf[1], 0, g_dh * g_pitch);
    gpu_set_target(g_cur);
}

static void gpu_flip(void)
{
    if (!g_first) {
        int guard = 0;
        while (gcmGetFlipStatus() != 0) {
            usleep(200);
            if ((++guard & 0xFF) == 0) pump();
            if (guard > 15000) { logf_("AVISO: el flip no termino en 3 s"); break; }
        }
        gcmResetFlipStatus();
    } else {
        gcmResetFlipStatus();
    }
    gcmSetFlip(g_ctx, g_cur);
    rsxFlushBuffer(g_ctx);
    gcmSetWaitFlip(g_ctx);
    g_cur ^= 1;
    gpu_set_target(g_cur);
    g_first = 0;
}

/* copia el cuadro de 1280x720 al buffer de pantalla (igual de ancho: de una vez; otra resolucion: vecino mas cercano) */
static void hr_blit(uint32_t *base, int dw, int dh)
{
    int x, y;
    if (dw == HR_W && dh == HR_H) { memcpy(base, g_hr, sizeof g_hr); return; }
    for (y = 0; y < dh; y++) {
        const uint32_t *s = g_hr + (size_t)(y * HR_H / dh) * HR_W;
        uint32_t *d = base + (size_t)y * dw;
        for (x = 0; x < dw; x++) d[x] = s[x * HR_W / dw];
    }
}

static void present(void)
{
    static unsigned pn, last_beat;
    if (!g_first) {
        int guard = 0;
        while (gcmGetFlipStatus() != 0 && guard++ < 15000) usleep(200);
    }
    pn++;
    if (pn <= 3) logf_("diag: cuadro %u: copio a buffer %u (%ux%u)", pn, (unsigned)g_cur, (unsigned)g_dw, (unsigned)g_dh);
    hr_blit((uint32_t *)g_cbuf[g_cur], (int)g_dw, (int)g_dh);
    if (pn <= 3) logf_("diag: cuadro %u: copiado, voy a mostrarlo", pn);
    gpu_flip();
    if (pn <= 3) logf_("diag: cuadro %u: flip enviado", pn);
    if (now_ms() - last_beat >= 5000) { last_beat = now_ms(); logf_("diag: latido, %u cuadros mostrados", pn); }
}

static void sysutil_cb(u64 status, u64 param, void *usrdata)
{
    (void)param; (void)usrdata;
    if (status == SYSUTIL_EXIT_GAME) g_running = 0;
}

static void pump(void) { sysUtilCheckCallback(); }

static void exit_cb(void)
{
    sysUtilUnregisterCallback(SYSUTIL_EVENT_SLOT0);
    if (g_ctx) { gcmSetWaitFlip(g_ctx); rsxFinish(g_ctx, 1); }
}

static void platform_init(void)
{
    gpu_init();
    atexit(exit_cb);
    sysUtilRegisterCallback(0, sysutil_cb, NULL);
}

static void net_ensure(void)
{
    static int ready;
    if (ready) return;
    logf_("iniciando red");
#ifdef NOVA_PS3
    /* v1.1: netInitialize() de PSL1GHT le da a TODA la red solo 128 KB; los buffers de los sockets seguramente salen de ahi
       (probable causa de que la v1.0.1 se quedara sin memoria y de que la v1.0 fuera a ~300 KB/s). Aqui se pide mas, bajando de tamano
       si la consola no lo acepta, y al final 128 KB como antes. */
    {
        extern void *__netMemory;
        static const int ladder[] = { 0, 2048, 1024, 512 };      /* 0 = lo pedido en config (netmem) */
        s32 r = sysModuleLoad(SYSMODULE_NET);
        int i, done = 0;
        if (r < 0) logf_("red: sysModuleLoad(NET) = %d", (int)r);
        for (i = 0; i < 4 && !done && !__netMemory; i++) {
            int kb = ladder[i] ? ladder[i] : g_netmem_kb;
            netInitParam p;
            void *m;
            if (i > 0 && kb >= g_netmem_kb) continue;
            m = malloc((size_t)kb * 1024);
            if (!m) { logf_("red: no hay memoria para %d KB", kb); continue; }
            memset(&p, 0, sizeof p);
            p.memory = (u32)((u64)m); p.memory_size = (u32)(kb * 1024); p.flags = 0;
            r = netInitializeNetworkEx(&p);
            if (r == 0) { __netMemory = m; done = 1; logf_("red: memoria de red %d KB", kb); }
            else { free(m); logf_("red: la consola no acepto %d KB (error %d)", kb, (int)r); }
        }
        if (!__netMemory) {                                      /* como PSL1GHT: 128 KB */
            void *m = malloc(0x20000);
            netInitParam p;
            memset(&p, 0, sizeof p);
            p.memory = (u32)((u64)m); p.memory_size = 0x20000; p.flags = 0;
            r = m ? netInitializeNetworkEx(&p) : -1;
            if (r == 0) { __netMemory = m; logf_("red: memoria de red 128 KB (la normal)"); }
            else { logf_("red: ERROR al iniciar la red (%d)", (int)r); if (m) free(m); }
        }
    }
#endif
    ready = 1;
    logf_("red lista");
}

static padData *pad_read(void)
{
    padInfo pi;
    padData d;
    ioPadGetInfo(&pi);
    if (!pi.status[0]) { memset(&g_pd, 0, sizeof g_pd); g_pd.ANA_L_H = g_pd.ANA_L_V = 128; return &g_pd; }
    memset(&d, 0, sizeof d);
    ioPadGetData(0, &d);
    if (d.len > 0) g_pd = d;
    else if (!g_pd.ANA_L_H && !g_pd.ANA_L_V) g_pd.ANA_L_H = g_pd.ANA_L_V = 128;
    return &g_pd;
}

static uint32_t ui_now_bits(void)
{
    padData *d = pad_read();
    uint32_t c = 0;
    if (d->BTN_UP || d->ANA_L_V < 40)     c |= UI_UP;
    if (d->BTN_DOWN || d->ANA_L_V > 215)  c |= UI_DOWN;
    if (d->BTN_LEFT || d->ANA_L_H < 40)   c |= UI_LEFT;
    if (d->BTN_RIGHT || d->ANA_L_H > 215) c |= UI_RIGHT;
    if (d->BTN_CROSS)    c |= UI_OK;
    if (d->BTN_CIRCLE)   c |= UI_CANCEL;
    if (d->BTN_START)    c |= UI_START;
    if (d->BTN_SQUARE)   c |= UI_SQUARE;
    if (d->BTN_TRIANGLE) c |= UI_TRI;
    return c;
}

/* pulsaciones nuevas; arriba/abajo/izq/der se repiten si se mantienen (para listas largas) */
static uint32_t ui_edges(void)
{
    uint32_t c = ui_now_bits(), e = c & ~g_ui_prev, dirs = c & (UI_UP | UI_DOWN | UI_LEFT | UI_RIGHT), t = now_ms();
    if (e & (UI_UP | UI_DOWN | UI_LEFT | UI_RIGHT)) { g_rep_bits = dirs; g_rep_t = t + 380; }
    else if (dirs && dirs == g_rep_bits && (int32_t)(t - g_rep_t) >= 0) { e |= dirs; g_rep_t = t + 70; }
    else if (!dirs) g_rep_bits = 0;
    g_ui_prev = c;
    return e;
}

static void ui_prime(void) { g_ui_prev = ui_now_bits(); }

#else /* ------------------------- version de pruebas (PC) ------------- */

static void pump(void) {}
static void net_ensure(void) {}
static int  ui_script_cond(char c);         /* definida con las pantallas */
static const char *g_ui_script = "";
static int g_ui_has_script;
static uint32_t g_present_n;
static int g_dump_req;
static void dump_ppm(const char *path)
{
    char p[600];
    FILE *f;
    int i;
    snprintf(p, sizeof p, "%s", path);
    f = fopen(p, "wb");
    if (!f) return;
    fprintf(f, "P6\n%d %d\n255\n", HR_W, HR_H);
    for (i = 0; i < HR_W * HR_H; i++) {
        uint8_t rgb[3] = { (uint8_t)(g_hr[i] >> 16), (uint8_t)(g_hr[i] >> 8), (uint8_t)g_hr[i] };
        fwrite(rgb, 1, 3, f);
    }
    fclose(f);
}
static void present(void)
{
    g_present_n++;
    if (g_dump_req) {
        const char *dir = getenv("NOVA_SHOTDIR");
        char path[400];
        g_dump_req = 0;
        if (dir) {
            static int k;
            snprintf(path, sizeof path, "%s/%s_%02d.ppm", dir, getenv("NOVA_TAG") ? getenv("NOVA_TAG") : "s", ++k);
            dump_ppm(path);
            logf_("captura de prueba: %s", path);
        }
    }
    sleep_ms(4);
}

/* Guion de botones: u d l r = direcciones, x = OK, o = O, s = START, q = cuadrado, t = triangulo,
 * p = guardar captura (NOVA_SHOTDIR), '.' = un ciclo sin nada, mayusculas = esperar una condicion (ver ui_script_cond).
 * Al agotarse el guion la app se cierra. */
static uint32_t ui_edges(void)
{
    char c = *g_ui_script;
    static uint32_t next_t;
    if (!c) { if (g_ui_has_script) g_running = 0; return 0; }
    if (c >= 'A' && c <= 'Z') { if (!ui_script_cond(c)) return 0; g_ui_script++; next_t = now_ms() + 60; return 0; }
    if ((int32_t)(now_ms() - next_t) < 0) return 0;
    next_t = now_ms() + 40;
    g_ui_script++;
    switch (c) {
    case 'u': return UI_UP;
    case 'd': return UI_DOWN;
    case 'l': return UI_LEFT;
    case 'r': return UI_RIGHT;
    case 'x': return UI_OK;
    case 'o': return UI_CANCEL;
    case 's': return UI_START;
    case 'q': return UI_SQUARE;
    case 't': return UI_TRI;
    case 'p': g_dump_req = 1; return 0;
    default:  return 0;
    }
}
static void ui_prime(void) {}

#endif

/* ------------------------------------------------------------------ */
/* Red basica (de NesNet v2.0)                                          */
/* ------------------------------------------------------------------ */
static int fd_wait(int fd, short ev, int timeout_ms)
{
    uint32_t t0 = now_ms();
    for (;;) {
        struct pollfd p;
        int r;
        p.fd = fd; p.events = ev; p.revents = 0;
        r = poll(&p, 1, 0);
        if (r < 0) return -1;
        if (r > 0) return 1;
        if ((int)(now_ms() - t0) >= timeout_ms) return 0;
        pump();
        if (!g_running) return -1;
        sleep_ms(2);
    }
}

static void sock_nonblock(int fd, int on)
{
#ifdef NOVA_PS3
    int v = on;
    setsockopt(fd, SOL_SOCKET, SO_NBIO, &v, sizeof v);
#else
    int fl = fcntl(fd, F_GETFL, 0);
    fcntl(fd, F_SETFL, on ? (fl | O_NONBLOCK) : (fl & ~O_NONBLOCK));
#endif
}

/* v1.0.2: IGUAL QUE v1.0 (256 KB despues de conectar). La v1.0.1 pedia 512 KB antes de conectar y la PS3
   se quedaba sin memoria de red (error 105 = sin buffers): se cortaba al enviar. Solo se agrega leer el
   tamano que quedo, para el log. */
static int g_buf_snd, g_buf_rcv;
static void sock_bufs_kb(int fd, int kb)
{
    int sz = kb * 1024, v = 0;
    socklen_t l;
    setsockopt(fd, SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
    setsockopt(fd, SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz);
    l = sizeof v; v = 0; getsockopt(fd, SOL_SOCKET, SO_SNDBUF, &v, &l); g_buf_snd = v;
    l = sizeof v; v = 0; getsockopt(fd, SOL_SOCKET, SO_RCVBUF, &v, &l); g_buf_rcv = v;
}
static void sock_bufs(int fd) { sock_bufs_kb(fd, g_sockbuf_kb); }
/* v1.2: los buffers se piden ANTES de conectar/escuchar (el tamano de la ventana TCP se anuncia en el primer paquete; con los buffers
   puestos despues la ventana se quedaba en 64 KB: 64 KB / 189 ms = ~340 KB/s). Y moderados: 5 sockets x 256 KB agotaban la memoria de red. */
static int g_pre_kb;                      /* si > 0, tcp_connect pide ese buffer antes de conectar */

static int      g_conn_kind;
static int      g_conn_err;
static uint32_t g_conn_ms;

static int tcp_connect(uint32_t ip, int port, int timeout_ms)
{
    struct sockaddr_in a;
    uint32_t t0 = now_ms();
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    g_conn_kind = 0; g_conn_err = 0; g_conn_ms = 0;
    if (fd < 0) { g_conn_kind = 3; g_conn_err = errno; goto fail; }
    if (g_pre_kb > 0) sock_bufs_kb(fd, g_pre_kb);
    sock_nonblock(fd, 1);
    memset(&a, 0, sizeof a);
    a.sin_family = AF_INET;
    a.sin_port = htons((uint16_t)port);
    a.sin_addr.s_addr = htonl(ip);
    if (connect(fd, (struct sockaddr *)&a, sizeof a) < 0) {
        int err = 0, r;
        socklen_t l = sizeof err;
        r = fd_wait(fd, POLLOUT, timeout_ms);
        if (r <= 0) { g_conn_kind = (r == 0) ? 1 : 2; closesocket(fd); goto fail; }
        if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &l) == 0 && err != 0) {
            g_conn_kind = 2; g_conn_err = err; closesocket(fd); goto fail;
        }
    }
    sock_nonblock(fd, 0);
    g_conn_ms = now_ms() - t0;
    return fd;
fail:
    g_conn_ms = now_ms() - t0;
    logf_("connect %u.%u.%u.%u:%d FALLO: %s (error=%d) tras %u ms",
          (unsigned)(ip >> 24), (unsigned)((ip >> 16) & 255), (unsigned)((ip >> 8) & 255), (unsigned)(ip & 255), port,
          g_conn_kind == 1 ? "SIN RESPUESTA (timeout)" : g_conn_kind == 3 ? "NO SE PUDO CREAR EL SOCKET" : "RECHAZADO O ERROR DE RED",
          g_conn_err, (unsigned)g_conn_ms);
    return -1;
}

static int tcp_listen(int port)
{
    struct sockaddr_in a;
    int one = 1, rb, rl;
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) { logf_("escucha: socket() fallo (errno=%d)", errno); return -1; }
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    sock_bufs_kb(fd, g_sockbuf_kb);          /* v1.2: antes de listen(): los sockets aceptados lo heredan */
    logf_("escucha: buffer snd=%d rcv=%d", g_buf_snd, g_buf_rcv);
    memset(&a, 0, sizeof a);
    a.sin_family = AF_INET;
    a.sin_port = htons((uint16_t)port);
    a.sin_addr.s_addr = htonl(INADDR_ANY);
    rb = bind(fd, (struct sockaddr *)&a, sizeof a);
    rl = rb < 0 ? -1 : listen(fd, 8);       /* v1.1: 8 (las conexiones de datos llegan casi juntas) */
    logf_("escucha: puerto TCP %d  bind=%d listen=%d", port, rb, rl);
    if (rb < 0 || rl < 0) { closesocket(fd); return -1; }
    return fd;
}

static int parse_ip(const char *s, uint32_t *out)
{
    unsigned a, b, c, d;
    char tail;
    if (sscanf(s, "%u.%u.%u.%u%c", &a, &b, &c, &d, &tail) < 4) return 0;
    if (a > 255 || b > 255 || c > 255 || d > 255) return 0;
    *out = (a << 24) | (b << 16) | (c << 8) | d;
    return 1;
}

/* IP publica: GET http://api.ipify.org (devuelve solo la IP en texto) */
static int get_public_ip(uint32_t *ip)
{
    static const char req[] =
        "GET / HTTP/1.0\r\nHost: api.ipify.org\r\nConnection: close\r\n\r\n";
    struct hostent *he;
    uint8_t *b;
    char buf[512];
    int fd, n, len = 0;
    char *body;
    uint32_t sip;

#ifdef NOVA_HOST
    if (getenv("NOVA_PUBLIC_IP")) return parse_ip(getenv("NOVA_PUBLIC_IP"), ip);
#endif
    he = gethostbyname("api.ipify.org");
    if (!he || !he->h_addr_list || !he->h_addr_list[0]) return 0;
    b = (uint8_t *)he->h_addr_list[0];
    sip = ((uint32_t)b[0] << 24) | (b[1] << 16) | (b[2] << 8) | b[3];
    fd = tcp_connect(sip, 80, 6000);
    if (fd < 0) return 0;
    if (send(fd, req, (int)sizeof req - 1, 0) <= 0) { closesocket(fd); return 0; }
    while (len < (int)sizeof buf - 1 && fd_wait(fd, POLLIN, 6000) > 0) {
        n = (int)recv(fd, buf + len, (int)sizeof buf - 1 - len, 0);
        if (n <= 0) break;
        len += n;
    }
    closesocket(fd);
    buf[len] = 0;
    body = strstr(buf, "\r\n\r\n");
    if (!body) return 0;
    body += 4;
    while (*body == ' ' || *body == '\r' || *body == '\n') body++;
    return parse_ip(body, ip);
}

/* ------------------------------------------------------------------ */
/* UPnP (igual que NesNet v2.0; solo cambia el nombre de la regla)       */
/* ------------------------------------------------------------------ */
typedef struct {
    int      router;
    int      opened;
    int      http;
    int      error;
    uint32_t public_ip;
    uint32_t local_ip;
} Upnp;

#define UPNP_BUF 12288
static char     g_ubuf[UPNP_BUF];
static uint32_t g_ctl_ip;
static int      g_ctl_port;
static char     g_ctl_path[160], g_ctl_svc[96];
static int      g_upnp_added, g_upnp_port, g_upnp_udp_added;

#define IP4(ip) (unsigned)((ip) >> 24), (unsigned)(((ip) >> 16) & 255), (unsigned)(((ip) >> 8) & 255), (unsigned)((ip) & 255)

static int ip_privada(uint32_t ip)
{
    return (ip >> 24) == 10 || (ip >> 20) == 0xAC1 || (ip >> 16) == 0xC0A8 || (ip >> 22) == ((100u << 2) | 1) ||
           (ip >> 24) == 127 || (ip >> 16) == 0xA9FE || ip == 0;
}

static void sa_fill(struct sockaddr_in *s, uint32_t ip, int port)
{
    memset(s, 0, sizeof *s);
#ifdef NOVA_PS3
    s->sin_len = sizeof *s;               /* PSL1GHT es BSD: con sin_len=0, sendto falla con ENOENT */
#endif
    s->sin_family = AF_INET;
    s->sin_port = htons((uint16_t)port);
    s->sin_addr.s_addr = htonl(ip);
}

static uint32_t local_ip_get(void)
{
#ifdef NOVA_PS3
    static int loaded;
    union net_ctl_info info;
    if (!loaded) { loaded = 1; sysModuleLoad(SYSMODULE_NETCTL); netCtlInit(); }
    if (netCtlGetInfo(NET_CTL_INFO_IP_ADDRESS, &info) < 0) return 0;
    if (inet_addr(info.ip_address) == INADDR_NONE) return 0;
    return ntohl(inet_addr(info.ip_address));
#else
    return 0x7F000001u;
#endif
}

static int upnp_udp_ask(uint32_t ip, int port, const char *req, int len, char *resp, int cap, int ms)
{
    struct sockaddr_in s;
    struct timeval tv;
    uint32_t t0;
    int fd, n = -1;
    fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd < 0) return -1;
    tv.tv_sec = 0; tv.tv_usec = 100000;
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
    sa_fill(&s, ip, port);
    if (sendto(fd, req, (size_t)len, 0, (struct sockaddr *)&s, sizeof s) == len) {
        t0 = now_ms();
        for (;;) {
            socklen_t sl = sizeof s;
            int r = (int)recvfrom(fd, resp, (size_t)cap, 0, (struct sockaddr *)&s, &sl);
            if (r > 0) { n = r; break; }
            if ((int)(now_ms() - t0) >= ms) break;
            pump();
            if (!g_running) break;
            sleep_ms(2);
        }
    }
    closesocket(fd);
    return n;
}

static int upnp_http(uint32_t ip, int port, const char *req, int ms)
{
    int fd, len = 0, n;
    fd = tcp_connect(ip, port, ms);
    if (fd < 0) return -1;
    if (send(fd, req, (int)strlen(req), 0) <= 0) { closesocket(fd); return -1; }
    while (len < UPNP_BUF - 1 && fd_wait(fd, POLLIN, ms) > 0) {
        n = (int)recv(fd, g_ubuf + len, UPNP_BUF - 1 - len, 0);
        if (n <= 0) break;
        len += n;
    }
    closesocket(fd);
    g_ubuf[len] = 0;
    return len > 0 ? len : -1;
}

static const char *x_tag(const char *p, const char *name, char *out, size_t cap)
{
    char open[64], close_[64];
    const char *s, *e;
    size_t n;
    snprintf(open, sizeof open, "<%s>", name);
    snprintf(close_, sizeof close_, "</%s>", name);
    s = strstr(p, open);
    if (!s) return NULL;
    e = strstr(s, close_);
    if (!e) return NULL;
    s += strlen(open);
    n = (size_t)(e - s) < cap - 1 ? (size_t)(e - s) : cap - 1;
    memcpy(out, s, n);
    out[n] = 0;
    return e;
}

static int x_url(const char *url, uint32_t *ip, int *port, char *path, size_t cap)
{
    unsigned a, b, c, d, pt = 80;
    const char *slash;
    if (strncmp(url, "http://", 7) != 0 || sscanf(url + 7, "%u.%u.%u.%u", &a, &b, &c, &d) != 4) return 0;
    if (a > 255 || b > 255 || c > 255 || d > 255) return 0;
    slash = strchr(url + 7, '/');
    sscanf(url + 7, "%*[0-9.]:%u", &pt);
    *ip = (a << 24) | (b << 16) | (c << 8) | d;
    *port = (int)pt;
    snprintf(path, cap, "%s", slash ? slash : "/");
    return 1;
}

static int ci_prefix(const char *s, const char *pre)
{
    for (; *pre; s++, pre++) {
        char x = *s, y = *pre;
        if (x >= 'A' && x <= 'Z') x = (char)(x + 32);
        if (y >= 'A' && y <= 'Z') y = (char)(y + 32);
        if (x != y) return 0;
    }
    return 1;
}

static int upnp_discover(void)
{
    static const char search[] =
        "M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: \"ssdp:discover\"\r\nMX: 2\r\n"
        "ST: urn:schemas-upnp-org:device:InternetGatewayDevice:1\r\n\r\n";
    char url[192], path[160], req[360], type[96], ctl[160];
    uint32_t dip = 0;
    int dport = 0, n;
    const char *p;
    url[0] = 0;
    n = upnp_udp_ask(0xEFFFFFFAu, 1900, search, (int)sizeof search - 1, g_ubuf, UPNP_BUF - 1, 2000);
    if (n <= 0) { logf_("upnp: SSDP sin respuesta en 2 s (el router no tiene UPnP o lo bloquea)"); return 0; }
    g_ubuf[n] = 0;
    p = g_ubuf;
    while (p && !ci_prefix(p, "location:")) { p = strchr(p, '\n'); p = p ? p + 1 : NULL; }
    if (!p || sscanf(p + 9, " %191s", url) != 1) { logf_("upnp: la respuesta SSDP no trae LOCATION"); return 0; }
    if (!x_url(url, &dip, &dport, path, sizeof path)) { logf_("upnp: URL de descripcion no valida: %s", url); return 0; }
    snprintf(req, sizeof req, "GET %s HTTP/1.0\r\nHost: %u.%u.%u.%u:%d\r\nConnection: close\r\n\r\n", path, IP4(dip), dport);
    if (upnp_http(dip, dport, req, 3000) <= 0) { logf_("upnp: no pude leer la descripcion del router (%s)", url); return 0; }
    for (p = g_ubuf; (p = x_tag(p, "serviceType", type, sizeof type)) != NULL;) {
        if ((strstr(type, "WANIPConnection") || strstr(type, "WANPPPConnection")) && x_tag(p, "controlURL", ctl, sizeof ctl)) {
            snprintf(g_ctl_svc, sizeof g_ctl_svc, "%s", type);
            g_ctl_ip = dip; g_ctl_port = dport;
            if (ctl[0] == '/') { snprintf(g_ctl_path, sizeof g_ctl_path, "%s", ctl); return 1; }
            if (!strncmp(ctl, "http://", 7)) return x_url(ctl, &g_ctl_ip, &g_ctl_port, g_ctl_path, sizeof g_ctl_path);
            snprintf(g_ctl_path, sizeof g_ctl_path, "/%s", ctl);
            return 1;
        }
    }
    logf_("upnp: el router no ofrece WANIPConnection/WANPPPConnection");
    return 0;
}

static int upnp_soap(const char *action, const char *args, int *err)
{
    static char body[1024], req[1792];
    char code[16], status[8];
    snprintf(body, sizeof body,
             "<?xml version=\"1.0\"?>\r\n<s:Envelope xmlns:s=\"http://schemas.xmlsoap.org/soap/envelope/\" "
             "s:encodingStyle=\"http://schemas.xmlsoap.org/soap/encoding/\"><s:Body><u:%s xmlns:u=\"%s\">%s</u:%s>"
             "</s:Body></s:Envelope>\r\n", action, g_ctl_svc, args, action);
    snprintf(req, sizeof req,
             "POST %s HTTP/1.0\r\nHost: %u.%u.%u.%u:%d\r\nContent-Type: text/xml; charset=\"utf-8\"\r\n"
             "Content-Length: %d\r\nSOAPAction: \"%s#%s\"\r\nConnection: close\r\n\r\n%s",
             g_ctl_path, IP4(g_ctl_ip), g_ctl_port, (int)strlen(body), g_ctl_svc, action, body);
    *err = 0;
    if (upnp_http(g_ctl_ip, g_ctl_port, req, 3000) <= 0 || sscanf(g_ubuf, "HTTP/%*s %7s", status) != 1) return -1;
    if (x_tag(g_ubuf, "errorCode", code, sizeof code)) *err = atoi(code);
    return atoi(status);
}

static void upnp_open(int port, Upnp *u)
{
    char args[640], ip[20], value[40];
    unsigned a, b, c, d;
    int status, err = 0, lease = 7200;

    memset(u, 0, sizeof *u);
    u->local_ip = local_ip_get();
    logf_("upnp: IP local de la consola = %u.%u.%u.%u", IP4(u->local_ip));
    if (!upnp_discover()) return;
    u->router = 1;
    logf_("upnp: router en %u.%u.%u.%u:%d servicio=%s", IP4(g_ctl_ip), g_ctl_port, g_ctl_svc);
    if (upnp_soap("GetExternalIPAddress", "", &err) == 200 && x_tag(g_ubuf, "NewExternalIPAddress", value, sizeof value) &&
        sscanf(value, "%u.%u.%u.%u", &a, &b, &c, &d) == 4 && a < 256 && b < 256 && c < 256 && d < 256) {
        u->public_ip = (a << 24) | (b << 16) | (c << 8) | d;
        logf_("upnp: IP WAN del router = %u.%u.%u.%u%s", IP4(u->public_ip), ip_privada(u->public_ip) ? "  (PRIVADA: CGNAT o doble NAT)" : "");
    } else {
        logf_("upnp: el router no dio su IP WAN (error=%d)", err);
    }
    if (!u->local_ip) { logf_("upnp: no conozco la IP local, no abro el puerto"); return; }
    snprintf(ip, sizeof ip, "%u.%u.%u.%u", IP4(u->local_ip));
    for (;;) {
        snprintf(args, sizeof args,
                 "<NewRemoteHost></NewRemoteHost><NewExternalPort>%d</NewExternalPort><NewProtocol>TCP</NewProtocol>"
                 "<NewInternalPort>%d</NewInternalPort><NewInternalClient>%s</NewInternalClient><NewEnabled>1</NewEnabled>"
                 "<NewPortMappingDescription>NovaSync</NewPortMappingDescription><NewLeaseDuration>%d</NewLeaseDuration>",
                 port, port, ip, lease);
        status = upnp_soap("AddPortMapping", args, &err);
        if (err == 725 && lease != 0) { lease = 0; continue; }
        break;
    }
    u->http = status; u->error = err;
    if (status == 200) {
        u->opened = 1; g_upnp_added = 1; g_upnp_port = port;
    } else if (err == 718) {
        snprintf(args, sizeof args,
                 "<NewRemoteHost></NewRemoteHost><NewExternalPort>%d</NewExternalPort><NewProtocol>TCP</NewProtocol>", port);
        u->opened = upnp_soap("GetSpecificPortMappingEntry", args, &err) == 200 &&
                    x_tag(g_ubuf, "NewInternalClient", value, sizeof value) && !strcmp(value, ip);
    }
    logf_("upnp: AddPortMapping TCP %d -> %s: http=%d error=%d abierto=%d", port, ip, status, u->error, u->opened);
    /* v1.5: el mismo numero de puerto tambien en UDP (para la conexion rapida) */
    lease = 7200;
    for (;;) {
        snprintf(args, sizeof args,
                 "<NewRemoteHost></NewRemoteHost><NewExternalPort>%d</NewExternalPort><NewProtocol>UDP</NewProtocol>"
                 "<NewInternalPort>%d</NewInternalPort><NewInternalClient>%s</NewInternalClient><NewEnabled>1</NewEnabled>"
                 "<NewPortMappingDescription>NovaSync UDP</NewPortMappingDescription><NewLeaseDuration>%d</NewLeaseDuration>",
                 port, port, ip, lease);
        status = upnp_soap("AddPortMapping", args, &err);
        if (err == 725 && lease != 0) { lease = 0; continue; }
        break;
    }
    if (status == 200) { g_upnp_udp_added = 1; g_upnp_port = port; }
    logf_("upnp: AddPortMapping UDP %d -> %s: http=%d error=%d", port, ip, status, err);
}

static void upnp_close(void)
{
    char args[256];
    int err = 0;
    if (g_upnp_udp_added) {
        int e2 = 0;
        g_upnp_udp_added = 0;
        snprintf(args, sizeof args,
                 "<NewRemoteHost></NewRemoteHost><NewExternalPort>%d</NewExternalPort><NewProtocol>UDP</NewProtocol>", g_upnp_port);
        upnp_soap("DeletePortMapping", args, &e2);
        logf_("upnp: regla UDP del puerto %d quitada del router (error=%d)", g_upnp_port, e2);
    }
    if (!g_upnp_added) return;
    g_upnp_added = 0;
    snprintf(args, sizeof args,
             "<NewRemoteHost></NewRemoteHost><NewExternalPort>%d</NewExternalPort><NewProtocol>TCP</NewProtocol>", g_upnp_port);
    upnp_soap("DeletePortMapping", args, &err);
    logf_("upnp: regla del puerto %d quitada del router (error=%d)", g_upnp_port, err);
}

/* Codigo = IP publica del host en decimal de 10 digitos (como NesNet). El puerto es el de la app (7790). */
static void code_encode(uint32_t ip, char *out)
{
    uint32_t v = ip;
    int i;
    for (i = 9; i >= 0; i--) { out[i] = (char)('0' + (int)(v % 10)); v /= 10; }
    out[10] = 0;
}

static int code_decode(const char *code, uint32_t *ip)
{
    uint64_t v = 0;
    int i, n = 0;
    for (i = 0; code[i]; i++) {
        if (code[i] < '0' || code[i] > '9') continue;
        v = v * 10 + (uint64_t)(code[i] - '0');
        n++;
        if (n > 10) return 0;
    }
    if (n != 10 || v >= (1ULL << 32)) return 0;
    *ip = (uint32_t)v;
    return *ip != 0;
}

static void code_pretty(const char *code, char *out)
{
    int i, k = 0;
    for (i = 0; code[i] && i < 10; i++) {
        if (i == 3 || i == 6) out[k++] = ' ';
        out[k++] = code[i];
    }
    out[k] = 0;
}

/* ------------------------------------------------------------------ */
/* Lugares: discos, USB y accesos rapidos                               */
/* ------------------------------------------------------------------ */
typedef struct { char label[96]; char path[PATH_CAP]; int ok; int other; } Place;

static const struct { const char *label; const char *appid; } k_emus[5] = {
    { "ROMs de NesNet",         "NESN00001" },
    { "ROMs de SilverSky",      "SILV00001" },
    { "ROMs de Katari",         "KATA00001" },
    { "ROMs de MegaGenesis",    "MEGA00001" },
    { "ROMs de Arcade Station", "ARCA00001" },
};

static void recv_dir(char *out, size_t cap) { snprintf(out, cap, "%s/recibidos", g_dir); }

/* destinos para quien recibe: Recibidos, Packages, los 5 emuladores y "Otra carpeta..." */
static int places_dest(Place *pl)
{
    int n = 0, i;
    memset(pl, 0, sizeof(Place) * 10);
    snprintf(pl[n].label, sizeof pl[n].label, "Recibidos (NovaSync)");
    recv_dir(pl[n].path, sizeof pl[n].path); pl[n].ok = 1; n++;
    snprintf(pl[n].label, sizeof pl[n].label, "Packages (instalar desde el XMB)");
    snprintf(pl[n].path, sizeof pl[n].path, "/dev_hdd0/packages"); pl[n].ok = 1; n++;
    for (i = 0; i < 5; i++) {
        char usr[160];
        snprintf(usr, sizeof usr, "/dev_hdd0/game/%s/USRDIR", k_emus[i].appid);
        snprintf(pl[n].label, sizeof pl[n].label, "%s", k_emus[i].label);
        snprintf(pl[n].path, sizeof pl[n].path, "%s/roms", usr);
        pl[n].ok = fs_isdir(usr);                    /* si el emulador no esta instalado, el acceso queda apagado */
        n++;
    }
    snprintf(pl[n].label, sizeof pl[n].label, "Otra carpeta...");
    pl[n].ok = 1; pl[n].other = 1; n++;
    return n;
}

/* v1.7: destinos cuando lo que llega son caratulas (.png): Recibidos, la carpeta covers de cada emulador y "Otra carpeta..." */
static int places_dest_cov(Place *pl)
{
    int n = 0, i;
    memset(pl, 0, sizeof(Place) * 10);
    snprintf(pl[n].label, sizeof pl[n].label, "Recibidos (NovaSync)");
    recv_dir(pl[n].path, sizeof pl[n].path); pl[n].ok = 1; n++;
    for (i = 0; i < 5; i++) {
        char usr[160];
        snprintf(usr, sizeof usr, "/dev_hdd0/game/%s/USRDIR", k_emus[i].appid);
        snprintf(pl[n].label, sizeof pl[n].label, "Carátulas de %s", k_emus[i].label + (strncmp(k_emus[i].label, "ROMs de ", 8) ? 0 : 8));
        snprintf(pl[n].path, sizeof pl[n].path, "%s/covers", usr);
        pl[n].ok = fs_isdir(usr);
        n++;
    }
    snprintf(pl[n].label, sizeof pl[n].label, "Otra carpeta...");
    pl[n].ok = 1; pl[n].other = 1; n++;
    return n;
}

/* raiz del explorador: disco duro, USB conectados y accesos rapidos que existan */
static int places_root(Place *pl, int cap)
{
    int n = 0, k;
    Place d[10];
    int nd = places_dest(d);
    snprintf(pl[n].label, sizeof pl[n].label, "Disco duro (dev_hdd0)");
    snprintf(pl[n].path, sizeof pl[n].path, "/dev_hdd0"); pl[n].ok = 1; pl[n].other = 0; n++;
    for (k = 0; k < 8 && n < cap; k++) {
        char p[32];
        snprintf(p, sizeof p, "/dev_usb%03d", k);
        if (!fs_isdir(p)) continue;
        snprintf(pl[n].label, sizeof pl[n].label, "USB %d (dev_usb%03d)", k, k);
        snprintf(pl[n].path, sizeof pl[n].path, "%s", p); pl[n].ok = 1; pl[n].other = 0; n++;
    }
    for (k = 0; k < nd && n < cap; k++) {
        if (d[k].other || !d[k].ok || !fs_isdir(d[k].path)) continue;
        pl[n] = d[k]; n++;
    }
    return n;
}

/* ------------------------------------------------------------------ */
/* Explorador                                                          */
/* ------------------------------------------------------------------ */
typedef struct { char name[NAME_MAX_ + 1]; uint8_t is_dir; uint64_t size; } Ent;
static Ent   g_ents[LIST_MAX];
static int   g_nents;
static Place g_rootp[24];
static int   g_nrootp;
static char  g_cwd[PATH_CAP];               /* "" = raiz (lugares) */
static int   g_bsel, g_btop;
static int   g_list_trunc;

typedef struct { char path[PATH_CAP]; uint64_t size; } Mark;
static Mark  g_marks[MARK_MAX];
static int   g_nmarks;

static int ent_cmp(const void *a, const void *b)
{
    const Ent *x = (const Ent *)a, *y = (const Ent *)b;
    const char *p, *q;
    if (x->is_dir != y->is_dir) return x->is_dir ? -1 : 1;
    for (p = x->name, q = y->name; *p && *q; p++, q++) {
        int c1 = tolower((unsigned char)*p), c2 = tolower((unsigned char)*q);
        if (c1 != c2) return c1 - c2;
    }
    return (unsigned char)*p - (unsigned char)*q;
}

static void browse_load(const char *dir, const char *reselect)
{
    g_nents = 0; g_bsel = 0; g_btop = 0; g_list_trunc = 0;
    snprintf(g_cwd, sizeof g_cwd, "%s", dir);
    if (!g_cwd[0]) {
        g_nrootp = places_root(g_rootp, 24);
        return;
    }
    {
        char rpth[PATH_CAP + 256];
        DIR *d;
        struct dirent *de;
        rp(rpth, sizeof rpth, g_cwd);
        d = opendir(rpth);
        if (!d) { logf_("explorador: no pude abrir %s (errno=%d)", g_cwd, errno); return; }
        while ((de = readdir(d)) != NULL) {
            char lp[PATH_CAP];
            int isd = 0;
            uint64_t sz = 0;
            if (!strcmp(de->d_name, ".") || !strcmp(de->d_name, "..")) continue;
            if (strlen(de->d_name) > NAME_MAX_) continue;
            if (g_nents >= LIST_MAX) { g_list_trunc = 1; break; }
            snprintf(lp, sizeof lp, "%s/%s", g_cwd, de->d_name);
            if (!fs_stat(lp, &isd, &sz)) continue;
            snprintf(g_ents[g_nents].name, sizeof g_ents[g_nents].name, "%s", de->d_name);
            g_ents[g_nents].is_dir = (uint8_t)isd;
            g_ents[g_nents].size = isd ? 0 : sz;
            g_nents++;
        }
        closedir(d);
    }
    qsort(g_ents, (size_t)g_nents, sizeof(Ent), ent_cmp);
    if (reselect) {
        int i;
        for (i = 0; i < g_nents; i++) if (!strcmp(g_ents[i].name, reselect)) { g_bsel = i; break; }
    }
    logf_("explorador: %s (%d entradas%s)", g_cwd, g_nents, g_list_trunc ? ", lista cortada" : "");
}

static int browse_count(void) { return g_cwd[0] ? g_nents : g_nrootp; }

/* sube un nivel; desde la raiz de un disco vuelve a la lista de lugares */
static void browse_up(void)
{
    char parent[PATH_CAP], child[NAME_MAX_ + 1];
    char *s;
    if (!g_cwd[0]) return;
    snprintf(parent, sizeof parent, "%s", g_cwd);
    s = strrchr(parent, '/');
    if (!s || s == parent) { browse_load("", NULL); return; }       /* "/dev_hdd0" -> lista de lugares */
    snprintf(child, sizeof child, "%s", s + 1);
    *s = 0;
    browse_load(parent, child);
}

static int mark_find(const char *lp)
{
    int i;
    for (i = 0; i < g_nmarks; i++) if (!strcmp(g_marks[i].path, lp)) return i;
    return -1;
}

static int mark_toggle(const char *lp, uint64_t size, int force)   /* force: -1 alternar, 0 quitar, 1 poner; devuelve 1 si queda marcado */
{
    int i = mark_find(lp);
    if (i >= 0 && force != 1) { g_marks[i] = g_marks[--g_nmarks]; return 0; }
    if (i < 0 && force != 0) {
        if (g_nmarks >= MARK_MAX) return 0;
        snprintf(g_marks[g_nmarks].path, sizeof g_marks[g_nmarks].path, "%s", lp);
        g_marks[g_nmarks].size = size;
        g_nmarks++;
        return 1;
    }
    return i >= 0;
}

static uint64_t marks_total(void) { uint64_t t = 0; int i; for (i = 0; i < g_nmarks; i++) t += g_marks[i].size; return t; }

/* ------------------------------------------------------------------ */
/* Conexion y mensajes                                                  */
/* ------------------------------------------------------------------ */
static int      g_net = -1;
static int      g_lfd = -1;                 /* host: socket de escucha mientras espera */
static int      g_is_host;
static int      g_peer_ok;
static uint32_t g_peer_ip;
static uint32_t g_hello_t;
static uint8_t  g_tx[TXCAP];
static size_t   g_txh, g_txt;
static uint8_t  g_rx[RXCAP];
static size_t   g_rxh, g_rxt;
static uint32_t g_last_rx, g_last_tx;
static int      g_lost;                     /* 1 = se corto la conexion */
static char     g_lost_why[96];

static void lose(const char *why)
{
    if (!g_lost) {
        g_lost = 1; snprintf(g_lost_why, sizeof g_lost_why, "%s", why); logf_("conexion: %s", why);
    }
}

static size_t tx_room(void) { return TXCAP - (g_txt - g_txh); }

static int tx_put(int type, int a, int b, uint32_t v1, uint32_t v2, const void *pay, size_t len)
{
    uint8_t *h;
    if (g_net < 0 || g_lost) return 0;
    if (g_txt + HDR + len > TXCAP) {                /* compactar */
        memmove(g_tx, g_tx + g_txh, g_txt - g_txh);
        g_txt -= g_txh; g_txh = 0;
    }
    if (g_txt + HDR + len > TXCAP) { logf_("AVISO: cola de envio llena (tipo %d)", type); return 0; }
    h = g_tx + g_txt;
    h[0] = (uint8_t)type; h[1] = (uint8_t)a; put16(h + 2, (uint32_t)b);
    put32(h + 4, v1); put32(h + 8, v2); put32(h + 12, (uint32_t)len);
    if (len) memcpy(h + HDR, pay, len);
    g_txt += HDR + len;
    return 1;
}

/* manda lo que se pueda sin bloquear (trozos de 16 KB, como net_send_raw de NesNet); 1 = mando algo */
static int net_flush(void)
{
    int any = 0, loops = 0;
    while (g_txt > g_txh && !g_lost && loops++ < 64) {
        size_t chunk = g_txt - g_txh;
        int r, n;
        if (chunk > 16384) chunk = 16384;
        r = fd_wait(g_net, POLLOUT, 0);
        if (r < 0) { logf_("principal: poll(envio) errno=%d", errno); lose("ERROR DE RED AL ENVIAR"); break; }
        if (r == 0) { g_dg_poll0++; break; }
        {
            uint32_t ts = now_ms();
            n = (int)send(g_net, (const char *)g_tx + g_txh, chunk, 0);
            g_dg_send_ms += now_ms() - ts; g_dg_sends++;
        }
        if (n <= 0) { lose("SE CORTÓ LA CONEXIÓN"); break; }
        g_txh += (size_t)n;
        g_last_tx = now_ms();
        any = 1;
    }
    if (g_txh == g_txt) g_txh = g_txt = 0;
    return any;
}

static void on_msg(const uint8_t *h, const uint8_t *pay, uint32_t len);

/* lee lo que haya y procesa los mensajes completos; 1 = llego algo */
static int net_read(void)
{
    int any = 0, loops = 0;
    while (!g_lost && loops++ < 32) {
        int r = fd_wait(g_net, POLLIN, 0), n;
        if (r < 0) { logf_("principal: poll(recibo) errno=%d", errno); lose("ERROR DE RED AL RECIBIR"); break; }
        if (r == 0) break;
        if (g_rxt == RXCAP) {
            if (g_rxh == 0) { lose("MENSAJE DEMASIADO GRANDE"); break; }
            memmove(g_rx, g_rx + g_rxh, g_rxt - g_rxh);
            g_rxt -= g_rxh; g_rxh = 0;
        }
        n = (int)recv(g_net, (char *)g_rx + g_rxt, RXCAP - g_rxt, 0);
        if (n <= 0) { lose(n == 0 ? "TU AMIGO CERRÓ LA CONEXIÓN" : "SE CORTÓ LA CONEXIÓN"); break; }
        g_rxt += (size_t)n;
        g_last_rx = now_ms();
        any = 1;
        for (;;) {
            uint32_t len;
            if (g_rxt - g_rxh < HDR) break;
            len = get32(g_rx + g_rxh + 12);
            if (len > MAXPAY) { lose("DATOS NO VÁLIDOS DEL OTRO LADO"); break; }
            if (g_rxt - g_rxh < HDR + len) {
                if (g_rxh > 0 && RXCAP - g_rxt < HDR + len) {     /* que quepa el mensaje entero */
                    memmove(g_rx, g_rx + g_rxh, g_rxt - g_rxh);
                    g_rxt -= g_rxh; g_rxh = 0;
                }
                break;
            }
            on_msg(g_rx + g_rxh, g_rx + g_rxh + HDR, len);
            g_rxh += HDR + len;
            if (g_lost || g_net < 0) break;
        }
        if (g_rxh == g_rxt) g_rxh = g_rxt = 0;
    }
    return any;
}


/* ------------------------------------------------------------------ */
/* v1.5: UDP rapido                                                     */
/* Con ~190 ms de ping a Espana, una conexion TCP de la PS3 llega a unos 630 KB/s (su ventana es chica y mas buffer agota la memoria  */
/* de red: error 105). Aqui el archivo viaja por UDP con ventana propia (2 MB en la memoria de la app, no en la de red): paquetes     */
/* numerados, el que recibe avisa cuales llegaron (ACK + mapa de bits), el que envia repite lo perdido y ajusta la velocidad sola     */
/* (sube mientras no se pierde nada, baja al perder). Es un canal ordenado y fiable, asi que se usa como una "conexion de datos" mas  */
/* del sistema M_BULK de la v1.1. Todo lo demas (ofertas, respuestas, cancelar, PING) sigue por la conexion TCP principal.           */
/* Si el UDP no conecta (router sin UPnP para UDP, amigo con version vieja...) se sigue por TCP igual que la v1.2.                    */
/* ------------------------------------------------------------------ */
#define RU_MTU        1200
#define RU_WIN        2048                       /* paquetes (potencia de 2): 2,4 MB en vuelo como maximo */
#define RU_MASK       (RU_WIN - 1)
#define RU_BMAP       256                        /* bytes del mapa de recibidos en cada ACK (2048 paquetes = toda la ventana) */
#define RU_RATE_MIN   (100.0 * 1024.0)
#define RU_RATE_MAX   (10.0 * 1024.0 * 1024.0)
#define RU_RATE_START (400.0 * 1024.0)
enum { RP_HELLO = 1, RP_HACK, RP_DATA, RP_ACK, RP_PING, RP_PONG };

typedef struct { uint16_t len; uint8_t acked, sent; uint32_t ts; } RuSlot;

static struct {
    int      fd, open, state;          /* state: 0 apagado, 1 conectando (cliente) / esperando (host), 2 enlazado, 3 fallo */
    int      host, usable, dead;
    uint32_t sid;
    struct sockaddr_in peer;
    int      have_peer;
    uint32_t t_begin, t_rx, t_hello, t_ping;
    double   srtt, rttvar;             /* ms */
    int      rtt_n;
    uint8_t *sd, *rd;                  /* datos de envio / de recibo: RU_WIN paquetes de RU_MTU */
    RuSlot  *ss;
    uint16_t *rlen;
    uint8_t *rhave;
    uint32_t una, nxt, wr, hi;         /* envio: primero sin confirmar / siguiente a mandar por 1a vez / siguiente a llenar / mayor confirmado */
    uint32_t limit;                    /* el otro lado acepta hasta aqui (exclusivo) */
    double   rate, tokens;             /* bytes/s y fichas */
    uint32_t t_tok, t_loss, t_win, t_rto;
    uint32_t win_sent, win_lost;       /* paquetes mandados / repetidos en la ventana de medida (~1 RTT) */
    int      inc_ok;                   /* 1 = puede subir la velocidad (poca perdida y sin cola) */
    double   min_rtt;
    int      ss_mode;                  /* 1 = subiendo rapido (aun no hubo perdida) */
    uint32_t rcv_nxt, rd_seq, rd_off, echo_ts, ack_n, t_ack, adv_limit;
    uint32_t st_sent, st_retx, st_rto, st_drop, st_ooo, st_serr;
} g_ru;

#ifdef NOVA_HOST
/* pruebas de PC: latencia, perdida y cuello de botella simulados (NOVA_UDP_DELAY ms, NOVA_UDP_LOSS %, NOVA_UDP_BPS bytes/s, NOVA_UDP_BLOCK, NOVA_UDP_CUT ms) */
typedef struct { uint32_t rel; int n; uint8_t b[RU_MTU + 96]; } RuSim;
static RuSim   g_rs[4096];
static int     g_rs_h, g_rs_t;
static double  g_rs_busy;
static uint32_t g_rs_t0;
static void ru_sim_flush(int force_all)
{
    while (g_rs_h != g_rs_t && (force_all || (int32_t)(now_ms() - g_rs[g_rs_h].rel) >= 0)) {
        if (g_ru.open && g_ru.have_peer) sendto(g_ru.fd, (const char *)g_rs[g_rs_h].b, (size_t)g_rs[g_rs_h].n, 0, (struct sockaddr *)&g_ru.peer, sizeof g_ru.peer);
        g_rs_h = (g_rs_h + 1) & 4095;
    }
}
static int ru_sim_send(const uint8_t *p, size_t n)    /* 1 = lo tomo el simulador */
{
    const char *e;
    double delay = (e = getenv("NOVA_UDP_DELAY")) ? atof(e) : 0, loss = (e = getenv("NOVA_UDP_LOSS")) ? atof(e) : 0, bps = (e = getenv("NOVA_UDP_BPS")) ? atof(e) : 0;
    uint32_t t = now_ms();
    double start = (double)t, rel;
    if (!getenv("NOVA_UDP_DELAY") && !getenv("NOVA_UDP_LOSS") && !getenv("NOVA_UDP_BPS") && !getenv("NOVA_UDP_BLOCK") && !getenv("NOVA_UDP_CUT")) return 0;
    if (!g_rs_t0) g_rs_t0 = t;
    if (getenv("NOVA_UDP_BLOCK")) return 1;
    if (getenv("NOVA_UDP_CUT") && (int)(t - g_rs_t0) > atoi(getenv("NOVA_UDP_CUT"))) return 1;
    if (loss > 0 && (double)(rand() % 10000) < loss * 100.0) return 1;
    if (bps > 0) {
        if (g_rs_busy > start) start = g_rs_busy;
        if (start - (double)t > 120.0) return 1;                   /* cola del cuello de botella llena: se pierde */
        g_rs_busy = start + (double)n * 1000.0 / bps;
        rel = g_rs_busy + delay;
    } else rel = (double)t + delay;
    if (((g_rs_t + 1) & 4095) == g_rs_h) return 1;
    g_rs[g_rs_t].rel = (uint32_t)rel; g_rs[g_rs_t].n = (int)n; memcpy(g_rs[g_rs_t].b, p, n);
    g_rs_t = (g_rs_t + 1) & 4095;
    return 1;
}
#endif

static int ru_raw(const uint8_t *p, size_t n)       /* 1 = salio */
{
    int r;
    if (!g_ru.open || !g_ru.have_peer) return 0;
#ifdef NOVA_HOST
    if (ru_sim_send(p, n)) return 1;
#endif
    r = (int)sendto(g_ru.fd, (const char *)p, n, 0, (struct sockaddr *)&g_ru.peer, sizeof g_ru.peer);
    if (r < 0) { g_ru.st_serr++; return 0; }
    return 1;
}

static void ru_hdr(uint8_t *h, int type, int flags, int len, uint32_t a, uint32_t ts)
{
    h[0] = (uint8_t)type; h[1] = (uint8_t)flags; h[2] = (uint8_t)(len >> 8); h[3] = (uint8_t)len;
    put32(h + 4, a); put32(h + 8, ts); put32(h + 12, g_ru.sid);
}

static void ru_ctl(int type, uint32_t a, uint32_t ts)
{
    uint8_t pk[16];
    ru_hdr(pk, type, 0, 0, a, ts);
    ru_raw(pk, 16);
}

static void ru_rtt(uint32_t ts)
{
    double r = (double)(uint32_t)(now_ms() - ts);
    if (r > 10000.0) return;
    if (r < 1.0) r = 1.0;
    if (g_ru.rtt_n == 0) { g_ru.srtt = r; g_ru.rttvar = r / 2.0; }
    else {
        double d = g_ru.srtt - r;
        if (d < 0) d = -d;
        g_ru.rttvar = g_ru.rttvar * 0.75 + d * 0.25;
        g_ru.srtt = g_ru.srtt * 0.875 + r * 0.125;
    }
    g_ru.rtt_n++;
    if (g_ru.min_rtt <= 0 || r < g_ru.min_rtt) g_ru.min_rtt = r;
    if (g_ru.state == 2) g_ru.usable = 1;
}

static void ru_end(void)
{
    if (g_ru.open) closesocket(g_ru.fd);
    free(g_ru.sd); free(g_ru.rd); free(g_ru.ss); free(g_ru.rlen); free(g_ru.rhave);
    memset(&g_ru, 0, sizeof g_ru);
    g_ru.fd = -1;
}

/* arranca el UDP de esta conexion: el host escucha en el mismo puerto (numero) que el TCP; el cliente manda HELLO al host */
static void ru_begin(void)
{
    int sz;
    ru_end();
    g_ru.host = g_is_host;
    g_ru.sd = (uint8_t *)malloc((size_t)RU_WIN * RU_MTU);
    g_ru.rd = (uint8_t *)malloc((size_t)RU_WIN * RU_MTU);
    g_ru.ss = (RuSlot *)calloc(RU_WIN, sizeof(RuSlot));
    g_ru.rlen = (uint16_t *)calloc(RU_WIN, sizeof(uint16_t));
    g_ru.rhave = (uint8_t *)calloc(RU_WIN, 1);
    if (!g_ru.sd || !g_ru.rd || !g_ru.ss || !g_ru.rlen || !g_ru.rhave) { logf_("UDP: sin memoria, solo TCP"); ru_end(); g_ru.state = 3; return; }
    g_ru.fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (g_ru.fd < 0) { logf_("UDP: no pude crear el socket (errno=%d), solo TCP", errno); ru_end(); g_ru.state = 3; return; }
    g_ru.open = 1;
    sz = 256 * 1024; setsockopt(g_ru.fd, SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz);
    sz = 128 * 1024; setsockopt(g_ru.fd, SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
    if (g_ru.host) {
        struct sockaddr_in a;
        sa_fill(&a, 0, g_port);
        if (bind(g_ru.fd, (struct sockaddr *)&a, sizeof a) < 0) { logf_("UDP: bind del puerto %d fallo (errno=%d), solo TCP", g_port, errno); ru_end(); g_ru.state = 3; return; }
    } else {
        sa_fill(&g_ru.peer, g_peer_ip, g_port);
        g_ru.have_peer = 1;
        g_ru.sid = (now_ms() * 2654435761u) ^ g_peer_ip ^ 0x5A5A1234u;
        if (!g_ru.sid) g_ru.sid = 1;
    }
    sock_nonblock(g_ru.fd, 1);
    g_ru.state = 1;
    g_ru.t_begin = g_ru.t_rx = g_ru.t_hello = g_ru.t_ping = g_ru.t_tok = g_ru.t_loss = g_ru.t_ack = g_ru.t_win = g_ru.t_rto = now_ms();
    g_ru.inc_ok = 1;
    g_ru.rate = RU_RATE_START; g_ru.ss_mode = 1; g_ru.tokens = 0;
    g_ru.limit = RU_WIN; g_ru.adv_limit = RU_WIN;
    logf_("UDP: %s, puerto %d (si no conecta, se sigue por TCP)", g_ru.host ? "esperando al cliente" : "probando la conexion rapida", g_port);
}

static void ru_send_ack(int fresh)
{
    uint8_t pk[16 + 4 + RU_BMAP];
    int i;
    uint32_t seq;
    memset(pk + 20, 0, RU_BMAP);
    for (i = 0; i < RU_BMAP * 8; i++) {
        seq = g_ru.rcv_nxt + 1u + (uint32_t)i;
        if (seq - g_ru.rd_seq < RU_WIN && g_ru.rhave[seq & RU_MASK]) pk[20 + (i >> 3)] |= (uint8_t)(1u << (i & 7));
    }
    ru_hdr(pk, RP_ACK, fresh, 4 + RU_BMAP, g_ru.rcv_nxt, g_ru.echo_ts);
    put32(pk + 16, g_ru.rd_seq + RU_WIN);
    ru_raw(pk, sizeof pk);
    g_ru.ack_n = 0; g_ru.t_ack = now_ms(); g_ru.adv_limit = g_ru.rd_seq + RU_WIN;
}

/* quien envia: llena paquetes con lo que da la capa de arriba; devuelve cuantos bytes entraron (0 = ventana llena) */
static size_t ru_write(const uint8_t *b, size_t len)
{
    size_t n = 0;
    if (g_ru.state != 2) return 0;
    while (n < len && (uint32_t)(g_ru.wr - g_ru.una) < RU_WIN) {
        size_t c = len - n > RU_MTU ? RU_MTU : len - n;
        RuSlot *s = &g_ru.ss[g_ru.wr & RU_MASK];
        memcpy(g_ru.sd + (size_t)(g_ru.wr & RU_MASK) * RU_MTU, b + n, c);
        s->len = (uint16_t)c; s->acked = 0; s->sent = 0; s->ts = 0;
        g_ru.wr++; n += c;
    }
    return n;
}

/* quien recibe: entrega lo que ya llego en orden */
static size_t ru_read(uint8_t *b, size_t cap)
{
    size_t n = 0;
    while (n < cap && g_ru.rd_seq != g_ru.rcv_nxt) {
        uint32_t idx = g_ru.rd_seq & RU_MASK;
        size_t avail = g_ru.rlen[idx] - g_ru.rd_off, c = cap - n < avail ? cap - n : avail;
        memcpy(b + n, g_ru.rd + (size_t)idx * RU_MTU + g_ru.rd_off, c);
        n += c; g_ru.rd_off += (uint32_t)c;
        if (g_ru.rd_off >= g_ru.rlen[idx]) { g_ru.rhave[idx] = 0; g_ru.rd_seq++; g_ru.rd_off = 0; }
    }
    return n;
}

static void ru_on_ack(const uint8_t *p, int len, uint32_t cum, uint32_t ts, int fresh)
{
    uint32_t seq, bytes = 0, limit;
    int i;
    if (len < 4 + RU_BMAP) return;
    if ((uint32_t)(cum - g_ru.una) > (uint32_t)(g_ru.nxt - g_ru.una)) return;           /* confirma algo que no mande */
    limit = get32(p);
    if ((int32_t)(limit - g_ru.limit) > 0) g_ru.limit = limit;
    for (seq = g_ru.una; seq != cum; seq++) {
        RuSlot *s = &g_ru.ss[seq & RU_MASK];
        if (!s->acked) { s->acked = 1; bytes += s->len; }
    }
    if (cum != g_ru.una && (int32_t)(cum - 1 - g_ru.hi) > 0) g_ru.hi = cum - 1;
    for (i = 0; i < RU_BMAP * 8; i++) {
        if (!(p[4 + (i >> 3)] & (1u << (i & 7)))) continue;
        seq = cum + 1u + (uint32_t)i;
        if ((uint32_t)(seq - g_ru.una) < (uint32_t)(g_ru.nxt - g_ru.una)) {
            RuSlot *s = &g_ru.ss[seq & RU_MASK];
            if (!s->acked) { s->acked = 1; bytes += s->len; }
            if ((int32_t)(seq - g_ru.hi) > 0) g_ru.hi = seq;
        }
    }
    while (g_ru.una != g_ru.nxt && g_ru.ss[g_ru.una & RU_MASK].acked) g_ru.una++;
    if (fresh) ru_rtt(ts);
    if (bytes && (uint32_t)(g_ru.wr - g_ru.una) > 8) {          /* solo sube si hay datos esperando */
        double rtt = g_ru.rtt_n ? g_ru.srtt : 200.0;
        if (rtt < 20.0) rtt = 20.0;
        if (g_ru.inc_ok) g_ru.rate += (g_ru.ss_mode ? 1.0 : 0.12) * (double)bytes * 1000.0 / rtt;
        if (g_ru.rate >= RU_RATE_MAX) { g_ru.rate = RU_RATE_MAX; g_ru.ss_mode = 0; }
    }
}

static void ru_on_pkt(const uint8_t *p, int n, const struct sockaddr_in *from)
{
    int type, len;
    uint32_t a, ts, sid, now = now_ms();
    if (n < 16) return;
    type = p[0]; len = (p[2] << 8) | p[3]; a = get32(p + 4); ts = get32(p + 8); sid = get32(p + 12);
    if (n < 16 + len) return;
    if (g_ru.host && !g_ru.have_peer) {
        if (type != RP_HELLO || ntohl(from->sin_addr.s_addr) != g_peer_ip) return;
        g_ru.peer = *from; g_ru.have_peer = 1; g_ru.sid = sid ? sid : 1;
        logf_("UDP: HELLO del cliente (puerto %d)", (int)ntohs(from->sin_port));
    } else if (from->sin_addr.s_addr != g_ru.peer.sin_addr.s_addr || from->sin_port != g_ru.peer.sin_port) return;
    if (sid != g_ru.sid) return;
    g_ru.t_rx = now;
    switch (type) {
    case RP_HELLO:
        if (g_ru.host) { ru_ctl(RP_HACK, 0, ts); if (g_ru.state == 1) g_ru.state = 2; }
        break;
    case RP_HACK:
        if (!g_ru.host) { if (g_ru.state == 1) { g_ru.state = 2; logf_("UDP: el host respondio"); } ru_rtt(ts); }
        break;
    case RP_PING:
        ru_ctl(RP_PONG, 0, ts);
        break;
    case RP_PONG:
        ru_rtt(ts);
        break;
    case RP_DATA: {
        uint32_t idx;
        int ooo;
        if (g_ru.state == 1) g_ru.state = 2;
        if (len == 0 || len > RU_MTU) break;
        if (a - g_ru.rd_seq >= RU_WIN) {                                     /* repetido viejo o fuera de la ventana: solo se avisa */
            g_ru.st_drop++;
            g_ru.ack_n = 2; g_ru.echo_ts = ts;
            break;
        }
        idx = a & RU_MASK;
        ooo = a != g_ru.rcv_nxt;
        if (!g_ru.rhave[idx]) {
            memcpy(g_ru.rd + (size_t)idx * RU_MTU, p + 16, (size_t)len);
            g_ru.rlen[idx] = (uint16_t)len; g_ru.rhave[idx] = 1;
            while (g_ru.rcv_nxt - g_ru.rd_seq < RU_WIN && g_ru.rhave[g_ru.rcv_nxt & RU_MASK]) g_ru.rcv_nxt++;
        }
        if (ooo) g_ru.st_ooo++;
        g_ru.echo_ts = ts; g_ru.ack_n++;
        if ((ooo && (int)(now - g_ru.t_ack) >= 4) || g_ru.ack_n >= 4) ru_send_ack(1);
        break;
    }
    case RP_ACK:
        ru_on_ack(p + 16, len, a, ts, p[1] & 1);
        break;
    default:
        break;
    }
}

static void ru_send_data(uint32_t seq)
{
    uint8_t pk[16 + RU_MTU];
    RuSlot *s = &g_ru.ss[seq & RU_MASK];
    uint32_t now = now_ms();
    ru_hdr(pk, RP_DATA, 0, s->len, seq, now);
    memcpy(pk + 16, g_ru.sd + (size_t)(seq & RU_MASK) * RU_MTU, s->len);
    if (!ru_raw(pk, 16u + s->len)) return;
    s->sent = 1; s->ts = now; g_ru.tokens -= 16.0 + s->len;
    g_ru.win_sent++;
}

/* el motor: lee, manda (con ritmo), repite lo perdido, avisa */
static void ru_pump(void)
{
    uint8_t buf[RU_MTU + 128];
    uint32_t now, seq;
    int guard = 0, nretx = 0;
    double rto, cap;
    if (g_ru.state != 1 && g_ru.state != 2) return;
#ifdef NOVA_HOST
    ru_sim_flush(0);
#endif
    for (; guard < 400; guard++) {
        struct sockaddr_in from;
        socklen_t fl = sizeof from;
        int n = (int)recvfrom(g_ru.fd, (char *)buf, sizeof buf, 0, (struct sockaddr *)&from, &fl);
        if (n <= 0) break;
        ru_on_pkt(buf, n, &from);
    }
    now = now_ms();
    if (g_ru.state == 1 && !g_ru.host) {
        if ((int)(now - g_ru.t_hello) >= 300) { ru_ctl(RP_HELLO, 0, now); g_ru.t_hello = now; }
        if ((int)(now - g_ru.t_begin) > 6000) { logf_("UDP: sin respuesta del host tras 6 s -> se sigue por TCP"); ru_end(); g_ru.state = 3; return; }
    }
    if (g_ru.state != 2) return;
    if ((int)(now - g_ru.t_ping) >= (g_ru.rtt_n < 4 ? 400 : 1000)) { ru_ctl(RP_PING, 0, now); g_ru.t_ping = now; }
    if (g_ru.ack_n > 0 && (int)(now - g_ru.t_ack) >= 6) ru_send_ack(1);
    else if ((uint32_t)(g_ru.rd_seq + RU_WIN - g_ru.adv_limit) >= 256 && (int)(now - g_ru.t_ack) >= 10) ru_send_ack(0);
    if ((int)(now - g_ru.t_rx) > 8000) { g_ru.dead = 1; return; }
    /* fichas */
    g_ru.tokens += g_ru.rate * (double)(now - g_ru.t_tok) / 1000.0;
    g_ru.t_tok = now;
    cap = g_ru.rate * 0.05;
    if (cap < 24.0 * (RU_MTU + 16)) cap = 24.0 * (RU_MTU + 16);
    if (g_ru.tokens > cap) g_ru.tokens = cap;
    /* cada ~1 RTT: poca perdida y sin cola -> puede subir; mucha perdida -> baja; entre medias se mantiene (la perdida suelta de internet no es congestion) */
    if ((int)(now - g_ru.t_win) >= (g_ru.rtt_n && g_ru.srtt > 100.0 ? (int)g_ru.srtt : 100)) {
        g_ru.inc_ok = 1;
        if (g_ru.win_sent >= 20) {
            double ratio = (double)g_ru.win_lost / (double)g_ru.win_sent;
            if (ratio > 0.10) { g_ru.rate *= ratio > 0.30 ? 0.6 : 0.8; g_ru.ss_mode = 0; g_ru.inc_ok = 0; if (g_ru.rate < RU_RATE_MIN) g_ru.rate = RU_RATE_MIN; }
            else if (ratio > 0.02) { g_ru.inc_ok = 0; if (ratio > 0.05) g_ru.ss_mode = 0; }
        }
        if (g_ru.rtt_n >= 5 && g_ru.min_rtt > 0) {                  /* la cola del router crece: el ping sube */
            if (g_ru.srtt > g_ru.min_rtt * 2.0 + 60.0) { g_ru.rate *= 0.9; g_ru.ss_mode = 0; g_ru.inc_ok = 0; if (g_ru.rate < RU_RATE_MIN) g_ru.rate = RU_RATE_MIN; }
            else if (g_ru.srtt > g_ru.min_rtt * 1.5 + 30.0) g_ru.inc_ok = 0;
        }
        g_ru.win_sent = g_ru.win_lost = 0; g_ru.t_win = now;
    }
    rto = g_ru.rtt_n ? g_ru.srtt + 4.0 * g_ru.rttvar : 1000.0;
    if (rto < 300.0) rto = 300.0;
    if (rto > 3000.0) rto = 3000.0;
    /* repetir lo perdido: 3 paquetes posteriores ya confirmados (y paso un tiempo razonable) o se agoto el tiempo */
    for (seq = g_ru.una; seq != g_ru.nxt && nretx < 48 && g_ru.tokens > -24.0 * (RU_MTU + 16); seq++) {   /* lo repetido pasa primero, pero tambien con ritmo */
        RuSlot *s = &g_ru.ss[seq & RU_MASK];
        double el;
        int fast, byrto;
        if (s->acked) continue;
        el = (double)(uint32_t)(now - s->ts);
        fast = (int32_t)(g_ru.hi - seq) > 2 && el >= (g_ru.rtt_n ? g_ru.srtt * 1.1 : 200.0);
        byrto = el >= rto;
        if (!fast && !byrto) continue;
        ru_send_data(seq);
        nretx++;
        g_ru.st_retx++;
        if (byrto) g_ru.st_rto++;
        g_ru.win_lost++;
        if (byrto && !fast && (int)(now - g_ru.t_rto) > (int)(2.0 * rto)) {          /* se callo todo (nada confirma): frenar fuerte */
            g_ru.rate *= 0.5;
            if (g_ru.rate < RU_RATE_MIN) g_ru.rate = RU_RATE_MIN;
            g_ru.ss_mode = 0; g_ru.inc_ok = 0; g_ru.t_rto = now;
        }
    }
    /* datos nuevos */
    while (g_ru.nxt != g_ru.wr && (int32_t)(g_ru.limit - g_ru.nxt) > 0 && g_ru.tokens >= 0) {
        uint32_t before = g_ru.st_serr;
        ru_send_data(g_ru.nxt);
        if (g_ru.st_serr != before) break;                           /* sendto fallo (memoria de red): reintento en la proxima vuelta */
        g_ru.nxt++;
        g_ru.st_sent++;
    }
}

/* ------------------------------------------------------------------ */
/* v1.1: conexiones de datos en paralelo                                */
/* La PS3 deja pocos datos "en el aire" por conexion TCP; con 250 ms de latencia (Peru-Espana) eso da ~300 KB/s.   */
/* El cliente abre N conexiones extra al host; el archivo se reparte en mensajes numerados (M_BULK) que van por     */
/* ellas en turnos, y quien recibe los junta en orden (anillo de reorden) antes de escribirlos. FBEGIN/DATA/FEND/  */
/* DONE viajan todos por ahi, asi que el orden de siempre se conserva. Si no hay conexiones extra, todo va por la  */
/* principal igual que en v1.0.2.                                                                                 */
/* ------------------------------------------------------------------ */
#define BS_MAX   8
#define BITEM    (HDR + HDR + CHUNK)              /* mensaje M_BULK completo con un DATA de 64 KB */
#define BTXCAP   (2 * BITEM + 4096)
#define BRXCAP   (2 * BITEM)
#define RING     128                               /* potencia de 2 */
#define BS_PING_MS 10000

typedef struct {
    int      used, ident, fd, udp;
    uint8_t  tx[BTXCAP];
    size_t   th, tt;
    uint8_t  rx[BRXCAP];
    size_t   rh, rt;
    uint32_t last_tx;
} BStream;

static BStream  g_bs[BS_MAX];
static uint32_t g_bseq, g_bnext;                   /* siguiente numero a enviar / siguiente a entregar */
static uint8_t *g_ring;                            /* RING mensajes de (HDR + CHUNK) bytes */
static uint8_t  g_rused[RING];
static int      g_xbulk;                           /* este envio va por las conexiones de datos */
static int      g_bs_want;                         /* cliente: hay que abrir las conexiones de datos */
static int      g_ru_added;                        /* v1.5: el UDP rapido esta en la lista de conexiones de datos */
static int      g_rx_bulk;                         /* v1.5: quien recibe: llegaron datos por la conexion rapida en esta transferencia */

static int bs_again(void) { return errno == EAGAIN || errno == EWOULDBLOCK || errno == EINTR || errno == ENOBUFS || errno == EINPROGRESS; }

static int bs_ready(BStream **out)
{
    int i, n = 0;
    for (i = 0; i < BS_MAX; i++) if (g_bs[i].used && g_bs[i].ident) out[n++] = &g_bs[i];
    return n;
}

static BStream *bs_add(int fd, int ident)
{
    int i;
    for (i = 0; i < BS_MAX; i++) if (!g_bs[i].used) break;
    if (i == BS_MAX) return NULL;
    g_bs[i].used = 1; g_bs[i].ident = ident; g_bs[i].fd = fd; g_bs[i].udp = 0; g_streams_live = 1;
    g_bs[i].th = g_bs[i].tt = g_bs[i].rh = g_bs[i].rt = 0;
    g_bs[i].last_tx = now_ms();
    return &g_bs[i];
}

static void bs_close_all(void)
{
    int i;
    for (i = 0; i < BS_MAX; i++) if (g_bs[i].used) { if (!g_bs[i].udp) closesocket(g_bs[i].fd); g_bs[i].used = 0; g_bs[i].ident = 0; g_bs[i].fd = -1; g_bs[i].udp = 0; }
    g_ru_added = 0;
    g_bseq = g_bnext = 0;
    memset(g_rused, 0, sizeof g_rused);
    g_xbulk = 0; g_bs_want = 0; g_streams_live = 0;
}

static int bulk_ring_ok(void)
{
    if (!g_ring) {
        g_ring = (uint8_t *)malloc((size_t)RING * (HDR + CHUNK));
        if (!g_ring) { logf_("AVISO: sin memoria para el anillo de reorden; sigo con una sola conexion"); return 0; }
    }
    return 1;
}

/* hay lugar en TODAS las conexiones para un mensaje completo? (esto es lo que mantiene el desorden acotado) */
static int bulk_room_ok(void)
{
    BStream *r[BS_MAX];
    int i, n = bs_ready(r);
    if (n == 0) return 0;
    for (i = 0; i < n; i++) if (BTXCAP - (r[i]->tt - r[i]->th) < BITEM + 256) return 0;
    return 1;
}

static int bulk_put(int type, int a, int b, uint32_t v1, uint32_t v2, const void *pay, size_t len)
{
    BStream *r[BS_MAX], *s;
    uint8_t *h, *in;
    int n = bs_ready(r);
    size_t need = HDR + HDR + len;
    if (g_lost || n == 0) return 0;
    s = r[g_bseq % (uint32_t)n];
    if (s->tt + need > BTXCAP) { memmove(s->tx, s->tx + s->th, s->tt - s->th); s->tt -= s->th; s->th = 0; }
    if (s->tt + need > BTXCAP) { lose("COLA INTERNA LLENA"); return 0; }
    h = s->tx + s->tt;
    h[0] = M_BULK; h[1] = 0; put16(h + 2, 0); put32(h + 4, g_bseq); put32(h + 8, 0); put32(h + 12, (uint32_t)(HDR + len));
    in = h + HDR;
    in[0] = (uint8_t)type; in[1] = (uint8_t)a; put16(in + 2, (uint32_t)b); put32(in + 4, v1); put32(in + 8, v2); put32(in + 12, (uint32_t)len);
    if (len) memcpy(in + HDR, pay, len);
    s->tt += need;
    g_bseq++;
    return 1;
}

/* el archivo sale por las conexiones de datos o por la principal */
static int xput(int type, int a, int b, uint32_t v1, uint32_t v2, const void *pay, size_t len)
{
    return g_xbulk ? bulk_put(type, a, b, v1, v2, pay, len) : tx_put(type, a, b, v1, v2, pay, len);
}

static int xroom(void)
{
    return g_xbulk ? bulk_room_ok() : tx_room() >= HDR + CHUNK + HDR + 16;
}

static int bs_flush(BStream *s)
{
    int any = 0, loops = 0;
    while (s->tt > s->th && !g_lost && loops++ < 16) {
        size_t chunk = s->tt - s->th;
        int n;
        if (chunk > 32768) chunk = 32768;
#ifdef NOVA_HOST
        if (getenv("NOVA_BSJITTER")) {          /* prueba: conexiones desparejas para forzar el desorden */
            int k = (int)(s - g_bs);
            if (k % 2 == 1 && (rand() & 3) != 0) break;
            if (k == 2 && chunk > 3000) chunk = 3000;
        }
#endif
        if (s->udp) {                           /* v1.5: por el UDP rapido */
            n = (int)ru_write(s->tx + s->th, chunk);
            if (n <= 0) { g_dg_again++; break; }
            s->th += (size_t)n;
            s->last_tx = now_ms();
            any = 1;
            continue;
        }
        n = (int)send(s->fd, (const char *)s->tx + s->th, chunk, 0);
        if (n < 0) {
            if (bs_again()) { g_dg_again++; break; }
            logf_("conexion extra: send errno=%d", errno);
            lose("ERROR EN UNA CONEXIÓN DE DATOS");
            break;
        }
        if (n == 0) break;
        s->th += (size_t)n;
        s->last_tx = now_ms();
        any = 1;
    }
    if (s->th == s->tt) s->th = s->tt = 0;
    return any;
}

static int bulk_flush(void)
{
    int i, any = 0;
    for (i = 0; i < BS_MAX && !g_lost; i++) {
        BStream *s = &g_bs[i];
        if (!s->used) continue;
        if (s->ident && s->tt == s->th && (int)(now_ms() - s->last_tx) >= BS_PING_MS) {     /* que el router no olvide la conexion */
            uint8_t *h = s->tx + s->tt;
            h[0] = M_PING; h[1] = 0; put16(h + 2, 0); put32(h + 4, 0); put32(h + 8, 0); put32(h + 12, 0);
            s->tt += HDR;
        }
        any |= bs_flush(s);
    }
    return any;
}

/* un mensaje M_BULK completo: se guarda por su numero y se entregan todos los que ya estan en orden */
static void bulk_deliver(uint32_t seq, const uint8_t *inner, uint32_t ilen)
{
    uint32_t d = seq - g_bnext;
    uint8_t *slot;
    if (ilen < HDR || ilen > HDR + CHUNK || get32(inner + 12) != ilen - HDR) { lose("DATOS NO VÁLIDOS (CONEXIÓN DE DATOS)"); return; }
    if (d >= RING || g_rused[seq & (RING - 1)]) { logf_("conexion extra: desorden fuera de rango (seq=%u esperado=%u)", (unsigned)seq, (unsigned)g_bnext); lose("DATOS FUERA DE ORDEN"); return; }
    if (!g_ring) { lose("SIN MEMORIA PARA LAS CONEXIONES DE DATOS"); return; }
    if (d > g_dg_skew) g_dg_skew = d;
    slot = g_ring + (size_t)(seq & (RING - 1)) * (HDR + CHUNK);
    memcpy(slot, inner, ilen);
    g_rused[seq & (RING - 1)] = 1;
    while (g_rused[g_bnext & (RING - 1)] && !g_lost && g_net >= 0) {
        uint8_t *m = g_ring + (size_t)(g_bnext & (RING - 1)) * (HDR + CHUNK);
        g_rused[g_bnext & (RING - 1)] = 0;
        g_bnext++;
        on_msg(m, m + HDR, get32(m + 12));
    }
}

static int bs_read(BStream *s)
{
    int any = 0, loops = 0;
    while (!g_lost && loops++ < 8) {
        int n;
        if (s->rt == BRXCAP) {
            if (s->rh == 0) { lose("MENSAJE DEMASIADO GRANDE (CONEXIÓN DE DATOS)"); break; }
            memmove(s->rx, s->rx + s->rh, s->rt - s->rh);
            s->rt -= s->rh; s->rh = 0;
        }
        if (s->udp) {                           /* v1.5: del UDP rapido (n = 0: no hay nada nuevo) */
            n = (int)ru_read(s->rx + s->rt, BRXCAP - s->rt);
            if (n <= 0) break;
        } else
        n = (int)recv(s->fd, (char *)s->rx + s->rt, BRXCAP - s->rt, 0);
        if (n < 0 && !s->udp) {
            if (bs_again()) break;
            logf_("conexion extra: recv errno=%d", errno);
            lose("ERROR EN UNA CONEXIÓN DE DATOS");
            break;
        }
        if (n == 0 && !s->udp) { lose("TU AMIGO CERRÓ UNA CONEXIÓN DE DATOS"); break; }
        s->rt += (size_t)n;
        g_last_rx = now_ms();
        any = 1;
        for (;;) {
            const uint8_t *h = s->rx + s->rh;
            uint32_t len;
            if (s->rt - s->rh < HDR) break;
            len = get32(h + 12);
            if (len > BITEM - HDR) { lose("DATOS NO VÁLIDOS (CONEXIÓN DE DATOS)"); break; }
            if (s->rt - s->rh < HDR + len) {
                if (s->rh > 0 && BRXCAP - s->rt < HDR + len) {
                    memmove(s->rx, s->rx + s->rh, s->rt - s->rh);
                    s->rt -= s->rh; s->rh = 0;
                }
                break;
            }
            if (h[0] == M_BULK && s->ident) { g_rx_bulk = 1; bulk_deliver(get32(h + 4), h + HDR, len); }
            else if (h[0] == M_STREAM && !s->ident) {
                if (get32(h + 4) != PROTO_MAGIC) { lose("ESO NO ES NOVASYNC (CONEXIÓN DE DATOS)"); break; }
                s->ident = 1;
                logf_("conexion de datos %u lista", (unsigned)get32(h + 8));
            } else if (h[0] == M_PING) { /* nada */ }
            else { lose("DATOS NO VÁLIDOS (CONEXIÓN DE DATOS)"); break; }
            if (g_lost || g_net < 0) break;
            s->rh += HDR + len;
        }
        if (s->rh == s->rt) s->rh = s->rt = 0;
    }
    return any;
}

static int bulk_read(void)
{
    int i, any = 0;
    for (i = 0; i < BS_MAX && !g_lost && g_net >= 0; i++) if (g_bs[i].used) any |= bs_read(&g_bs[i]);
    return any;
}

/* host: acepta las conexiones de datos del cliente (el socket de escucha sigue abierto despues del saludo) */
static void bulk_accept(void)
{
    int guard = 0;
    while (g_is_host && g_lfd >= 0 && g_net >= 0 && guard++ < 8 && fd_wait(g_lfd, POLLIN, 0) > 0) {
        struct sockaddr_in pa;
        socklen_t pl = sizeof pa;
        int c, one = 1;
        BStream *s;
        memset(&pa, 0, sizeof pa);
        c = accept(g_lfd, (struct sockaddr *)&pa, &pl);
        if (c < 0) { logf_("accept (datos) fallo (errno=%d)", errno); break; }
        if (ntohl(pa.sin_addr.s_addr) != g_peer_ip) { logf_("conexion extra de otra IP: la cierro"); closesocket(c); continue; }
        if (!bulk_ring_ok() || !(s = bs_add(c, 0))) { closesocket(c); continue; }
        sock_bufs(c);
        logf_("conexion de datos aceptada: buffer snd=%d rcv=%d", g_buf_snd, g_buf_rcv);
        setsockopt(c, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        sock_nonblock(c, 1);
        (void)s;
    }
}

/* ------------------------------------------------------------------ */
/* Transferencia                                                        */
/* ------------------------------------------------------------------ */
typedef struct {
    char     path[PATH_CAP];       /* quien envia: ruta de origen */
    char     name[NAME_MAX_ + 1];  /* nombre (quien recibe: ya seguro para FAT32) */
    char     saved[NAME_MAX_ + 16];/* quien recibe: nombre con el que quedo (puede ser "x (2).zip") */
    uint64_t size;
    uint8_t  skip;                 /* 1 = no se copia (ya existia y se eligio OMITIR) */
    uint8_t  conflict;
    uint8_t  result;               /* 0 = pendiente, FR_OK, FR_BADCRC, FR_WRITE */
} XFile;

static XFile    g_xf[MARK_MAX];
static int      g_xn;
static uint64_t g_xtotal;           /* bytes que se van a copiar (sin los omitidos) */
static uint64_t g_xdone;            /* bytes ya copiados (enviados a la cola / escritos) */
static int      g_xidx;             /* archivo actual */
static uint64_t g_xfile_done;
static uint32_t g_xcrc;
static FILE    *g_xfp;
static char     g_xpart[PATH_CAP];
static uint32_t g_xt0, g_xspd_t;
static uint64_t g_xspd_b;
static double   g_xspeed;           /* bytes por segundo (suavizado) */
static uint32_t g_offer_id;
static int      g_snd;              /* 0 nada, 1 esperando respuesta, 2 enviando, 3 esperando el final */
static int      g_rcv;              /* 0 nada, 1 decidiendo, 2 recibiendo */
static char     g_rdest[PATH_CAP];  /* carpeta destino elegida */
static char     g_last_dest[PATH_CAP];
static int      g_conflict_mode;    /* 0 reemplazar, 1 renombrar, 2 omitir */
static uint8_t  g_iobuf[CHUNK];

/* ------------------------------------------------------------------ */
/* v1.7: CARATULAS. Solo arma la lista de archivos a enviar (la carpeta covers de un emulador) y usa el mismo envio de     */
/* siempre: el protocolo y el transporte NO cambian (v1.5 / v1.6 / v1.7 se pueden mezclar).                               */
/* ------------------------------------------------------------------ */
#define COV_MAX 1024
static Ent  g_cents[COV_MAX];                /* PNG de la carpeta covers del emulador elegido (ordenados por nombre) */
static int  g_ncents;
static int  g_cov_have[5];                   /* cuantas caratulas tiene cada emulador (-1 = no instalado) */
static int  g_cov_sent[5];                   /* cuantas se enviaron en esta sesion (para seguir con las siguientes) */
static int  g_cov_send;                      /* 1 = el envio en curso es de caratulas */
static int  g_cov_emu;                       /* emulador del envio en curso */
static int  g_cov_offer;                     /* 1 = la oferta que llego son solo .png (se muestran destinos de caratulas) */
static Mark g_cov_stash[MARK_MAX];           /* las marcas del explorador mientras se envian caratulas */
static int  g_cov_stash_n;

static int cov_is_png(const char *n)
{
    size_t l = strlen(n);
    return l > 4 && (n[l - 4] == '.') && (n[l - 3] | 32) == 'p' && (n[l - 2] | 32) == 'n' && (n[l - 1] | 32) == 'g';
}

static void cov_dir(int emu, char *out, size_t cap)
{
    snprintf(out, cap, "/dev_hdd0/game/%s/USRDIR/covers", k_emus[emu].appid);
}

/* lee los PNG de la carpeta covers del emulador a g_cents (ordenados) */
static void cov_scan(int emu)
{
    char lp[PATH_CAP], rpth[PATH_CAP + 256];
    DIR *d;
    struct dirent *de;
    g_ncents = 0;
    cov_dir(emu, lp, sizeof lp);
    rp(rpth, sizeof rpth, lp);
    d = opendir(rpth);
    if (!d) return;
    while ((de = readdir(d)) != NULL && g_ncents < COV_MAX) {
        char fp[PATH_CAP];
        int isd = 0;
        uint64_t sz = 0;
        if (strlen(de->d_name) > NAME_MAX_ || !cov_is_png(de->d_name)) continue;
        snprintf(fp, sizeof fp, "%s/%s", lp, de->d_name);
        if (!fs_stat(fp, &isd, &sz) || isd) continue;
        snprintf(g_cents[g_ncents].name, sizeof g_cents[g_ncents].name, "%s", de->d_name);
        g_cents[g_ncents].is_dir = 0;
        g_cents[g_ncents].size = sz;
        g_ncents++;
    }
    closedir(d);
    qsort(g_cents, (size_t)g_ncents, sizeof(Ent), ent_cmp);
}

/* cuenta las caratulas de los 5 emuladores */
static void cov_counts(void)
{
    int i;
    for (i = 0; i < 5; i++) {
        char usr[160];
        snprintf(usr, sizeof usr, "/dev_hdd0/game/%s/USRDIR", k_emus[i].appid);
        if (!fs_isdir(usr)) { g_cov_have[i] = -1; continue; }
        cov_scan(i);
        g_cov_have[i] = g_ncents;
    }
}

static void cov_end(void)                    /* devuelve las marcas del explorador */
{
    if (!g_cov_send) return;
    memcpy(g_marks, g_cov_stash, sizeof(Mark) * (size_t)g_cov_stash_n);
    g_nmarks = g_cov_stash_n;
    g_cov_send = 0;
}

/* resultado para la pantalla final */
static int      g_res_send;         /* 1 = fui quien envio */
static int      g_res_cancel;       /* 0 terminado, CX_* si se cancelo; 100+ = cancelado por el amigo */
static char     g_res_why[96];

static int xfer_active(void) { return g_snd == 2 || g_snd == 3 || g_rcv == 2; }

static void xfer_reset_speed(void) { g_xt0 = g_xspd_t = now_ms(); g_xspd_b = 0; g_xspeed = 0; }
/* v1.0.1: medidas de velocidad para el log (cada 5 s durante una transferencia) */
static void diag_tick(void)
{
    uint32_t t = now_ms(), dt = t - g_dg_t;
    if (g_dg_t == 0) { g_dg_t = t; g_dg_b = g_xdone; return; }
    if (dt < 5000) return;
    {
        BStream *rr[BS_MAX];
        logf_("vel: %u KB/s | send %u veces, %u ms bloqueado, sin hueco %u | escribir disco %u ms | red %u ms | dibujo %u veces %u ms | buf env=%d rec=%d | datos=%d sin-cupo=%u desorden-max=%u",
              (unsigned)((g_xdone - g_dg_b) * 1000 / dt / 1024), (unsigned)g_dg_sends, (unsigned)g_dg_send_ms, (unsigned)g_dg_poll0,
              (unsigned)g_dg_write_ms, (unsigned)g_dg_net_ms, (unsigned)g_dg_draws, (unsigned)g_dg_draw_ms, g_buf_snd, g_buf_rcv,
              bs_ready(rr), (unsigned)g_dg_again, (unsigned)g_dg_skew);
    }
    if (g_ru_added) {
        logf_("udp: tasa=%u KB/s rtt=%d ms | nuevos=%u repetidos=%u (por tiempo %u) fuera-de-orden=%u descartados=%u errores-send=%u | en vuelo=%u paquetes",
              (unsigned)(g_ru.rate / 1024.0), (int)g_ru.srtt, (unsigned)g_ru.st_sent, (unsigned)g_ru.st_retx, (unsigned)g_ru.st_rto,
              (unsigned)g_ru.st_ooo, (unsigned)g_ru.st_drop, (unsigned)g_ru.st_serr, (unsigned)(g_ru.nxt - g_ru.una));
        g_ru.st_sent = g_ru.st_retx = g_ru.st_rto = g_ru.st_ooo = g_ru.st_drop = g_ru.st_serr = 0;
    }
    g_dg_t = t; g_dg_b = g_xdone;
    g_dg_send_ms = g_dg_poll0 = g_dg_sends = g_dg_write_ms = g_dg_draw_ms = g_dg_draws = g_dg_net_ms = 0;
    g_dg_again = g_dg_skew = 0;
}

static void xfer_speed_tick(void)
{
    uint32_t t = now_ms(), dt = t - g_xspd_t;
    if (dt >= 500) {
        double inst = (double)(g_xdone - g_xspd_b) * 1000.0 / (double)dt;
        g_xspeed = g_xspeed <= 0 ? inst : g_xspeed * 0.6 + inst * 0.4;
        g_xspd_t = t; g_xspd_b = g_xdone;
    }
}

static void xfer_close_file(int remove_part)
{
    if (g_xfp) { fclose(g_xfp); g_xfp = NULL; }
    if (remove_part && g_xpart[0]) { lremove(g_xpart); logf_("parcial borrado: %s", g_xpart); }
    g_xpart[0] = 0;
}

static int  g_scr_req = -1;                 /* pantalla a la que hay que pasar (la pone la red) */
enum { SC_MENU, SC_HOSTWAIT, SC_CODE, SC_HELLO, SC_HUB, SC_BROWSE, SC_SENDWAIT, SC_XFER, SC_RESULT, SC_OFFER, SC_DEST, SC_PICK,
       SC_CONFLICT, SC_COVERS, SC_MSG };

static void finish(int sender, int cancel, const char *why)
{
    g_res_send = sender;
    g_res_cancel = cancel;
    snprintf(g_res_why, sizeof g_res_why, "%s", why ? why : "");
    g_scr_req = SC_RESULT;
}

/* --- quien envia --- */
static void send_offer(void)
{
    static uint8_t pay[MAXPAY];
    size_t k = 12;
    int i, n = 0;
    g_xn = 0; g_xtotal = 0;
    for (i = 0; i < g_nmarks; i++) {
        int isd = 0;
        uint64_t sz = 0;
        const char *nm = base_name(g_marks[i].path);
        size_t nl = strlen(nm);
        if (!fs_stat(g_marks[i].path, &isd, &sz) || isd) { logf_("envio: %s ya no existe, lo salto", g_marks[i].path); continue; }
        if (k + 10 + nl > sizeof pay) break;
        memset(&g_xf[n], 0, sizeof g_xf[n]);
        snprintf(g_xf[n].path, sizeof g_xf[n].path, "%s", g_marks[i].path);
        snprintf(g_xf[n].name, sizeof g_xf[n].name, "%s", nm);
        g_xf[n].size = sz;
        put64(pay + k, sz); put16(pay + k + 8, (uint32_t)nl); memcpy(pay + k + 10, nm, nl);
        k += 10 + nl;
        g_xtotal += sz;
        n++;
    }
    g_xn = n;
    if (!n) return;
    put32(pay, (uint32_t)n); put64(pay + 4, g_xtotal);
    g_offer_id = (now_ms() ^ 0x5A17u) | 1u;
    if (tx_put(M_OFFER, 0, 0, g_offer_id, 0, pay, k)) {
        g_snd = 1;
        logf_("oferta %08x: %d archivos, %llu bytes", (unsigned)g_offer_id, n, (unsigned long long)g_xtotal);
    }
}

static void sender_cancel(int why_code, const char *why)
{
    tx_put(M_CANCEL, why_code, 0, g_offer_id, 0, NULL, 0);
    xfer_close_file(0);
    g_snd = 0;
    finish(1, why_code, why);
}

/* llena la cola de envio con el archivo actual */
static void sender_fill(void)
{
    while (g_snd == 2 && !g_lost && xroom()) {
        size_t n;
        if (!g_xfp) {
            uint8_t p8[8];
            while (g_xidx < g_xn && g_xf[g_xidx].skip) g_xidx++;
            if (g_xidx >= g_xn) {
                xput(M_DONE, 0, 0, g_offer_id, 0, NULL, 0);
                g_snd = 3;
                logf_("envio: todos los archivos en camino, esperando la confirmacion");
                return;
            }
            g_xfp = lfopen(g_xf[g_xidx].path, "rb");
            if (!g_xfp) { logf_("envio: no pude abrir %s (errno=%d)", g_xf[g_xidx].path, errno); sender_cancel(CX_READ, "NO PUDE LEER UN ARCHIVO"); return; }
            g_xcrc = 0xFFFFFFFFu; g_xfile_done = 0;
            put64(p8, g_xf[g_xidx].size);
            xput(M_FBEGIN, 0, 0, (uint32_t)g_xidx, g_offer_id, p8, 8);
            logf_("envio: empieza %s (%llu bytes)", g_xf[g_xidx].name, (unsigned long long)g_xf[g_xidx].size);
        }
        n = fread(g_iobuf, 1, CHUNK, g_xfp);
        if (n > 0) {
            g_xcrc = crc_upd(g_xcrc, g_iobuf, n);
#ifdef NOVA_HOST
            if (getenv("NOVA_CORRUPT") && g_xidx == atoi(getenv("NOVA_CORRUPT")) && g_xfile_done == 0) g_iobuf[0] ^= 0x55;   /* prueba: dano en el camino */
            if (getenv("NOVA_SLOW")) sleep_ms(atoi(getenv("NOVA_SLOW")));
#endif
            xput(M_DATA, 0, 0, g_offer_id, 0, g_iobuf, n);
            g_xfile_done += n; g_xdone += n;
        }
        if (n < CHUNK) {
            uint8_t p12[12];
            if (ferror(g_xfp)) { logf_("envio: error leyendo %s", g_xf[g_xidx].path); sender_cancel(CX_READ, "ERROR LEYENDO UN ARCHIVO (¿SE QUITÓ EL USB?)"); return; }
            fclose(g_xfp); g_xfp = NULL;
            put32(p12, ~g_xcrc); put64(p12 + 4, g_xfile_done);
            xput(M_FEND, 0, 0, (uint32_t)g_xidx, g_offer_id, p12, 12);
            logf_("envio: fin de %s crc=%08x bytes=%llu", g_xf[g_xidx].name, (unsigned)~g_xcrc, (unsigned long long)g_xfile_done);
            g_xidx++;
        }
    }
}

/* --- quien recibe --- */
static void receiver_cancel(int why_code, const char *why)
{
    tx_put(M_CANCEL, why_code, 0, g_offer_id, 0, NULL, 0);
    xfer_close_file(1);
    g_rcv = 0;
    finish(0, why_code, why);
}

static int  g_scr = SC_MENU;
static int  g_ret_scr = SC_HUB;              /* a donde volver despues de recibir */

static void on_offer(uint32_t id, const uint8_t *pay, uint32_t len)
{
    uint32_t n, i;
    size_t k = 12;
    if (len < 12) { lose("OFERTA NO VÁLIDA"); return; }
    if (g_snd || g_rcv) { tx_put(M_ANSWER, ANS_BUSY, 0, id, 0, NULL, 0); logf_("oferta %08x rechazada: ocupado", (unsigned)id); return; }
    n = get32(pay);
    if (n == 0 || n > MARK_MAX) { lose("OFERTA NO VÁLIDA"); return; }
    g_xn = 0; g_xtotal = 0;
    for (i = 0; i < n; i++) {
        uint32_t nl;
        char raw[NAME_MAX_ + 1];
        if (k + 10 > len) { lose("OFERTA NO VÁLIDA"); return; }
        nl = get16(pay + k + 8);
        if (nl == 0 || nl > NAME_MAX_ || k + 10 + nl > len) { lose("OFERTA NO VÁLIDA"); return; }
        memset(&g_xf[i], 0, sizeof g_xf[i]);
        g_xf[i].size = get64(pay + k);
        memcpy(raw, pay + k + 10, nl); raw[nl] = 0;
        safe_name(raw, g_xf[i].name, sizeof g_xf[i].name);
        g_xtotal += g_xf[i].size;
        k += 10 + nl;
    }
    g_xn = (int)n;
    g_cov_offer = 1;
    for (i = 0; i < n; i++) if (!cov_is_png(g_xf[i].name)) g_cov_offer = 0;
    g_offer_id = id;
    g_rcv = 1;
    if (!g_last_dest[0]) recv_dir(g_last_dest, sizeof g_last_dest);
    snprintf(g_rdest, sizeof g_rdest, "%s", g_last_dest);
    g_ret_scr = (g_scr == SC_RESULT || g_scr == SC_MSG || g_scr == SC_SENDWAIT) ? SC_HUB : g_scr;
    g_scr_req = SC_OFFER;
    logf_("oferta %08x recibida: %d archivos, %llu bytes", (unsigned)id, (int)n, (unsigned long long)g_xtotal);
}

static void receiver_fbegin(uint32_t idx, const uint8_t *pay, uint32_t len)
{
    (void)pay; (void)len;
    if (idx >= (uint32_t)g_xn || g_xf[idx].skip) { receiver_cancel(CX_WRITE, "DATOS NO VÁLIDOS DEL OTRO LADO"); return; }
    xfer_close_file(1);
    g_xidx = (int)idx;
    snprintf(g_xpart, sizeof g_xpart, "%s/nova_%u.part", g_rdest, (unsigned)idx);
    g_xfp = lfopen(g_xpart, "wb");
    if (!g_xfp) {
        logf_("recibo: no pude crear %s (errno=%d)", g_xpart, errno);
        g_xpart[0] = 0;
        receiver_cancel(CX_WRITE, "NO PUDE ESCRIBIR EN LA CARPETA DESTINO");
        return;
    }
    setvbuf(g_xfp, NULL, _IOFBF, 256 * 1024);
    g_xcrc = 0xFFFFFFFFu; g_xfile_done = 0;
    logf_("recibo: empieza %s (%llu bytes) -> %s", g_xf[idx].name, (unsigned long long)g_xf[idx].size, g_xpart);
}

static void receiver_data(const uint8_t *pay, uint32_t len)
{
    if (!g_xfp) { receiver_cancel(CX_WRITE, "DATOS NO VÁLIDOS DEL OTRO LADO"); return; }
    uint32_t tw = now_ms();
    size_t wr = fwrite(pay, 1, len, g_xfp);
    g_dg_write_ms += now_ms() - tw;
    if (wr != len) {
        logf_("recibo: fwrite fallo (errno=%d)", errno);
        receiver_cancel(CX_WRITE, "ERROR AL ESCRIBIR (¿DISCO LLENO?)");
        return;
    }
    g_xcrc = crc_upd(g_xcrc, pay, len);
    g_xfile_done += len; g_xdone += len;
}

static void receiver_fend(uint32_t idx, const uint8_t *pay, uint32_t len)
{
    uint32_t crc;
    uint64_t bytes;
    int ok, wr = 1;
    char fin[PATH_CAP];
    XFile *f;
    if (idx != (uint32_t)g_xidx || len < 12 || !g_xfp) { receiver_cancel(CX_WRITE, "DATOS NO VÁLIDOS DEL OTRO LADO"); return; }
    f = &g_xf[idx];
    crc = get32(pay); bytes = get64(pay + 4);
    if (fclose(g_xfp) != 0) wr = 0;
    g_xfp = NULL;
    ok = wr && crc == ~g_xcrc && bytes == g_xfile_done;
    logf_("recibo: fin de %s crc esperado=%08x calculado=%08x bytes=%llu/%llu -> %s", f->name, (unsigned)crc, (unsigned)~g_xcrc,
          (unsigned long long)g_xfile_done, (unsigned long long)bytes, ok ? "OK" : "DAÑADO");
    if (!ok) {
        lremove(g_xpart); g_xpart[0] = 0;
        f->result = wr ? FR_BADCRC : FR_WRITE;
    } else {
        snprintf(fin, sizeof fin, "%s/%s", g_rdest, f->name);
        if (fs_exists(fin)) {
            if (g_conflict_mode == 1 || !f->conflict) unique_path(g_rdest, f->name, fin, sizeof fin);   /* renombrar (o dos con el mismo nombre en un envio) */
            else lremove(fin);                                                                     /* reemplazar */
        }
        if (lrename(g_xpart, fin) != 0) {
            logf_("recibo: no pude renombrar %s -> %s (errno=%d)", g_xpart, fin, errno);
            lremove(g_xpart);
            f->result = FR_WRITE;
        } else {
            f->result = FR_OK;
            snprintf(f->saved, sizeof f->saved, "%s", base_name(fin));
        }
        g_xpart[0] = 0;
    }
    tx_put(M_FRESULT, f->result, 0, idx, g_offer_id, NULL, 0);
}

/* v1.5: une el UDP con el sistema de conexiones de datos (se llama desde net_service) */
static void ru_tick(void)
{
    ru_pump();
    if (g_ru.state == 2 && g_ru.usable && !g_ru.dead && !g_ru_added && bulk_ring_ok()) {
        BStream *s = bs_add(-1, 1);
        if (s) { s->udp = 1; g_ru_added = 1; logf_("UDP: conexion rapida lista (rtt=%d ms)", (int)g_ru.srtt); }
    }
    if (g_ru.dead) {
        int i;
        logf_("UDP: se corto (8 s sin paquetes) -> lo que siga va por la conexion normal");
        for (i = 0; i < BS_MAX; i++) if (g_bs[i].used && g_bs[i].udp) { g_bs[i].used = 0; g_bs[i].ident = 0; g_bs[i].udp = 0; }
        g_ru_added = 0;
        ru_end();
        g_ru.state = 3;
        if (g_snd == 2 || g_snd == 3) { if (g_xbulk) { g_xbulk = 0; sender_cancel(CX_USER, "SE CORTÓ LA CONEXIÓN RÁPIDA: VUELVE A ENVIAR"); } }
        else if (g_rcv == 2 && g_rx_bulk) { g_rx_bulk = 0; receiver_cancel(CX_USER, "SE CORTÓ LA CONEXIÓN RÁPIDA: PIDE QUE VUELVAN A ENVIAR"); }
    }
}

static void on_msg(const uint8_t *h, const uint8_t *pay, uint32_t len)
{
    int type = h[0], a = h[1];
    uint32_t v1 = get32(h + 4), v2 = get32(h + 8);
    switch (type) {
    case M_HELLO:
        if (v1 != PROTO_MAGIC) { lose("ESO NO ES NOVASYNC"); return; }
        if (v2 != PROTO_VER) { lose("VERSIONES DISTINTAS DE NOVASYNC"); return; }
        if (!g_peer_ok) { g_peer_ok = 1; logf_("saludo OK: conectado"); if (!g_is_host && g_streams_cfg > 0) g_bs_want = 1; }
        break;
    case M_PING:
        break;
    case M_BYE:
        lose("TU AMIGO SE DESCONECTÓ");
        break;
    case M_OFFER:
        on_offer(v1, pay, len);
        break;
    case M_ANSWER:
        if (g_snd != 1 || v1 != g_offer_id) break;
        if (a == ANS_ACCEPT) {
            int i;
            if (len != (uint32_t)g_xn) { sender_cancel(CX_USER, "RESPUESTA NO VÁLIDA"); break; }
            g_xtotal = 0;
            for (i = 0; i < g_xn; i++) { g_xf[i].skip = pay[i] ? 1 : 0; if (!g_xf[i].skip) g_xtotal += g_xf[i].size; }
            g_xidx = 0; g_xdone = 0; g_xfp = NULL;
            xfer_reset_speed();
            {
                BStream *rr[BS_MAX];
                int nb = bs_ready(rr);
                g_xbulk = nb > 0;
                logf_("envio: voy por %s", g_xbulk ? "las conexiones de datos" : "la conexion principal");
                if (g_xbulk) logf_("envio: %d conexiones de datos", nb);
            }
            g_snd = 2;
            g_scr_req = SC_XFER;
            logf_("oferta aceptada: %llu bytes a copiar", (unsigned long long)g_xtotal);
        } else {
            g_snd = 0;
            finish(1, 100 + (a == ANS_BUSY ? 2 : 1), a == ANS_BUSY ? "TU AMIGO ESTÁ OCUPADO (ENVIANDO O ELIGIENDO)" : "TU AMIGO RECHAZÓ EL ENVÍO");
        }
        break;
    case M_FBEGIN:
        if (g_rcv == 2 && v2 == g_offer_id) receiver_fbegin(v1, pay, len);
        break;
    case M_DATA:
        if (g_rcv == 2 && v1 == g_offer_id) receiver_data(pay, len);
        break;
    case M_FEND:
        if (g_rcv == 2 && v2 == g_offer_id) receiver_fend(v1, pay, len);
        break;
    case M_FRESULT:
        if ((g_snd == 2 || g_snd == 3) && v2 == g_offer_id && v1 < (uint32_t)g_xn) g_xf[v1].result = (uint8_t)a;
        break;
    case M_DONE:
        if (g_rcv == 2 && v1 == g_offer_id) {           /* quien recibe: ya llego todo */
            tx_put(M_DONE, 0, 0, g_offer_id, 0, NULL, 0);
            xfer_close_file(1);
            g_rcv = 0;
            finish(0, 0, NULL);
        } else if (g_snd == 3 && v1 == g_offer_id) {    /* quien envia: el otro confirmo todo */
            g_snd = 0;
            finish(1, 0, NULL);
        }
        break;
    case M_CANCEL:
        if (v1 != g_offer_id) break;
        if (g_snd) {
            xfer_close_file(0);
            g_snd = 0;
            finish(1, 100 + a, a == CX_WRITE ? "TU AMIGO NO PUDO ESCRIBIR (¿DISCO LLENO?)" : "TU AMIGO CANCELÓ");
        } else if (g_rcv) {
            xfer_close_file(1);
            g_rcv = 0;
            finish(0, 100 + a, a == CX_READ ? "TU AMIGO NO PUDO LEER UN ARCHIVO" : "TU AMIGO CANCELÓ EL ENVÍO");
        }
        break;
    default:
        break;
    }
}

/* atiende la red hasta 'budget_ms' */
static void net_service(int budget_ms)
{
    uint32_t t0 = now_ms();
    if (g_net < 0) return;
    for (;;) {
        int prog = 0;
        ru_tick();
        if (g_snd == 2) sender_fill();
        prog |= net_flush();
        prog |= bulk_flush();
        prog |= net_read();
        prog |= bulk_read();
        bulk_accept();
        ru_tick();
        if (g_lost || g_net < 0) break;
        if ((int)(now_ms() - t0) >= budget_ms) break;
        if (!prog) sleep_ms(1);
    }
    if (!g_lost && g_net >= 0) {
        uint32_t t = now_ms();
        if ((int)(t - g_last_tx) >= PING_MS && g_txt == g_txh) { tx_put(M_PING, 0, 0, 0, 0, NULL, 0); net_flush(); }
        if ((int)(t - g_last_rx) >= LOST_MS) lose("SIN RESPUESTA DE TU AMIGO (20 S)");
    }
    g_dg_net_ms += now_ms() - t0;
    if (xfer_active()) { xfer_speed_tick(); diag_tick(); } else g_dg_t = 0;
}

static void conn_start(int fd, uint32_t ip)
{
    int one = 1;
    g_net = fd;
    sock_bufs(fd);
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    g_peer_ip = ip; g_peer_ok = 0; g_lost = 0; g_lost_why[0] = 0;
    g_txh = g_txt = g_rxh = g_rxt = 0;
    bs_close_all();
    g_snd = g_rcv = 0;
    ru_begin();                                  /* v1.5: prueba la conexion rapida (UDP) */
    g_last_rx = g_last_tx = g_hello_t = now_ms();
    tx_put(M_HELLO, g_is_host, 0, PROTO_MAGIC, PROTO_VER, NULL, 0);
    net_flush();
    snprintf(g_peer_txt, sizeof g_peer_txt, "Conectado con %u.%u.%u.%u", IP4(ip));
    logf_("conexion lista con %u.%u.%u.%u (%s)", IP4(ip), g_is_host ? "soy host" : "soy cliente");
}

static void conn_close(int say_bye)
{
    if (g_net >= 0) {
        if (say_bye && !g_lost) { tx_put(M_BYE, 0, 0, 0, 0, NULL, 0); net_flush(); }
        closesocket(g_net);
        g_net = -1;
    }
    bs_close_all();
    ru_end();
    if (g_lfd >= 0) { closesocket(g_lfd); g_lfd = -1; }
    xfer_close_file(g_rcv == 2);
    g_snd = g_rcv = 0;
    g_peer_ok = 0;
    g_peer_txt[0] = 0;
    upnp_close();
}

/* ------------------------------------------------------------------ */
/* Pantallas                                                            */
/* ------------------------------------------------------------------ */
static int  g_msel;                          /* fila elegida en menus */
static int  g_osel = 1;                      /* pantalla de oferta: 0 destino, 1 aceptar, 2 rechazar */
static int  g_dsel;                          /* lista de destinos */
static Place g_dpl[10];
static int  g_ndpl;
static int  g_confirm;                       /* 1 = preguntando si cancela la transferencia */
static char g_msg1[96], g_msg2[128];
static int  g_msg_next = SC_MENU;
static uint32_t g_msg_col = HC_WHITE;
static int  g_code_d[10], g_code_pos, g_code_saved;
static char g_room_code[16], g_room_l2[64], g_room_l3[64];
static uint32_t g_room_col;
static char g_offer_warn[128];

static void go(int scr) { g_scr = scr; g_msel = 0; g_confirm = 0; if (g_cov_send && (scr == SC_MENU || scr == SC_HUB)) cov_end(); }

static void show_msg(const char *l1, const char *l2, uint32_t col, int next)
{
    snprintf(g_msg1, sizeof g_msg1, "%s", l1 ? l1 : "");
    snprintf(g_msg2, sizeof g_msg2, "%s", l2 ? l2 : "");
    g_msg_col = col; g_msg_next = next;
    go(SC_MSG);
}

/* pantalla simple mientras algo tarda (crear sala, conectar) */
static void draw_busy(const char *l1, const char *l2)
{
    hr_head(NULL);
    hr_panel(230, 250, 1050, 480);
    if (l1) hr_textc(640, 350, l1, FS_L, HC_WHITE);
    if (l2) hr_textc(640, 404, l2, FS_M, HC_DIM);
    present();
}

static void draw_menu_rows(const char *const *rows, int n, int sel, int x0, int y0, int w)
{
    int i;
    for (i = 0; i < n; i++) hr_row(x0, y0 + i * 66, w, 54, rows[i], NULL, i == sel, 0);
}

static void draw_menu(void)
{
    static const char *rows[3] = { "CREAR SALA (HOST)", "UNIRSE CON CÓDIGO", "SALIR AL XMB" };
    static const HHint hh[1] = { { "X", "ELEGIR", HC_BX } };
    hr_head("Copia archivos entre dos PS3");
    hr_panel(300, 220, 980, 470);
    draw_menu_rows(rows, 3, g_msel, 330, 248, 620);
    hr_textc(640, 540, "El que crea la sala le pasa su código al otro.", FS_S, HC_DIM);
    hr_textc(640, 572, "Los dos pueden enviar y recibir. Siempre se copia: tu archivo no se mueve.", FS_S, HC_DIM);
    hr_hints(hh, 1);
}

static void draw_hostwait(void)
{
    static const HHint hh[1] = { { "O", "CANCELAR", HC_BO } };
    char pc[24];
    int dots = (int)((now_ms() / 400) % 3), k;
    code_pretty(g_room_code, pc);
    hr_head("Crear sala (host)");
    hr_panel(230, 200, 1050, 610);
    hr_text(270, 252, "TU CÓDIGO DE SALA", FS_M, HC_DIM, 2);
    hr_text(270, 350, pc, FS_X, HC_AMBER, 4);
    hr_text(270, 410, "Dáselo a tu amigo", FS_L, HC_WHITE, 2);
    hr_text(270, 452, g_room_l3, FS_M, g_room_col, 2);
    hr_text(270, 486, g_room_l2, FS_S, HC_DIM, 2);
    hr_text(270, 560, "Esperando a tu amigo...", FS_L, HC_WHITE, 2);
    for (k = 0; k < 3; k++) hr_disc(790 + k * 34, 548, 10, k == dots ? HC_CYAN : 0xFF2A3266u);
    hr_hints(hh, 1);
}

static void draw_code(void)
{
    static const HHint hh[2] = { { "START", "CONECTAR", HC_BG }, { "O", "VOLVER", HC_BO } };
    char line[48];
    int adv = hr_tw("0", FS_X), tot = 10 * adv + 2 * 36, x0 = (HR_W - tot) / 2, k;
    hr_head("Unirse con código");
    hr_panel(230, 200, 1050, 600);
    hr_text(270, 252, "ESCRIBE EL CÓDIGO DE TU AMIGO", FS_M, HC_DIM, 2);
    for (k = 0; k < 10; k++) {
        char c1[2] = { (char)('0' + g_code_d[k]), 0 };
        int x = x0 + k * adv + (k >= 3 ? 36 : 0) + (k >= 6 ? 36 : 0);
        hr_text(x, 372, c1, FS_X, k == g_code_pos ? HC_AMBER : HC_WHITE, 4);
        if (k == g_code_pos) hr_rect(x + 4, 392, x + adv - 8, 402, HC_AMBER, 256);
    }
    snprintf(line, sizeof line, "Dígito %d de 10", g_code_pos + 1);
    hr_text(270, 460, line, FS_S, HC_DIM, 2);
    if (g_code_saved) hr_text(270, 500, "Último código usado: START para conectar", FS_S, HC_GREEN, 2);
    hr_text(270, 548, "ARRIBA/ABAJO cambia el dígito  ·  IZQ/DER mueve", FS_S, HC_DIM, 2);
    hr_hints(hh, 2);
}

static void draw_hello(void)
{
    hr_head(NULL);
    hr_panel(230, 250, 1050, 480);
    hr_textc(640, 350, "CONECTADO", FS_L, HC_WHITE);
    hr_textc(640, 404, "Saludando a la otra PS3...", FS_M, HC_DIM);
}

static void draw_hub(void)
{
    static const char *rows[3] = { "ENVIAR ARCHIVOS", "ENVIAR CARÁTULAS", "DESCONECTAR" };
    static const HHint hh[1] = { { "X", "ELEGIR", HC_BX } };
    char l[96];
    hr_head("Conectados");
    hr_panel(300, 200, 980, 600);
    snprintf(l, sizeof l, "Tu amigo: %u.%u.%u.%u", IP4(g_peer_ip));
    hr_textc(640, 252, l, FS_M, HC_GREEN);
    draw_menu_rows(rows, 3, g_msel, 330, 280, 620);
    hr_textc(640, 510, "Para RECIBIR no tienes que hacer nada:", FS_S, HC_DIM);
    hr_textc(640, 542, "cuando tu amigo te envíe algo, aparecerá un aviso", FS_S, HC_DIM);
    hr_textc(640, 574, "y elegirás dónde guardarlo antes de aceptar.", FS_S, HC_DIM);
    hr_hints(hh, 1);
}

#define BR_Y0   200
#define BR_ROWH 44
#define BR_ROWS 9

static void draw_folder_icon(int x, int y, uint32_t col)
{
    hr_rect(x, y + 4, x + 12, y + 8, col, 256);
    hr_rect(x, y + 8, x + 26, y + 26, col, 256);
}

static void draw_checkbox(int x, int y, int on)
{
    hr_frame_rect(x, y, x + 24, y + 24, 2, on ? HC_WHITE : HC_DIM);
    if (on) {
        int i;
        hr_rect(x + 4, y + 4, x + 20, y + 20, HC_GREEN, 256);
        for (i = 0; i < 5; i++) hr_rect(x + 6 + i, y + 11 + i, x + 8 + i, y + 13 + i, HC_SHAD, 256);
        for (i = 0; i < 8; i++) hr_rect(x + 10 + i, y + 15 - i, x + 12 + i, y + 17 - i, HC_SHAD, 256);
    }
}

/* explorador: pick = 1 si es para elegir carpeta destino */
static void draw_browse(int pick)
{
    static const HHint hs[5] = { { "X", "ABRIR", HC_BX }, { "\x01", "MARCAR", HC_BQ }, { "\x02", "MARCAR TODO", HC_BT },
                                 { "START", "ENVIAR", HC_BG }, { "O", "ATRÁS", HC_BO } };
    static const HHint hp[3] = { { "X", "ABRIR", HC_BX }, { "START", "ELEGIR ESTA CARPETA", HC_BG }, { "O", "ATRÁS", HC_BO } };
    char line[PATH_CAP + 64], t[300];
    int n = browse_count(), i, x0 = 70, w = HR_W - 140;
    hr_head(pick ? "Elegir carpeta destino" : "Enviar: marca los archivos");
    fit_px(g_cwd[0] ? g_cwd : "Elige un disco o un acceso rápido", FS_S, w, t, sizeof t);
    hr_text(x0, BR_Y0 - 10, t, FS_S, HC_CYAN, 2);
    hr_panel(x0 - 10, BR_Y0, x0 + w + 10, BR_Y0 + BR_ROWS * BR_ROWH + 16);
    if (g_bsel < g_btop) g_btop = g_bsel;
    if (g_bsel >= g_btop + BR_ROWS) g_btop = g_bsel - BR_ROWS + 1;
    if (n == 0) hr_textc(640, BR_Y0 + 120, g_cwd[0] ? "(carpeta vacía o no se pudo abrir)" : "(no hay discos)", FS_M, HC_MUTE);
    for (i = 0; i < BR_ROWS && g_btop + i < n; i++) {
        int k = g_btop + i, y = BR_Y0 + 8 + i * BR_ROWH, sel = k == g_bsel, base = y + 31;
        uint32_t col;
        if (sel) { hr_rect(x0, y, x0 + w, y + BR_ROWH - 4, HC_ACC, 256); hr_tri(x0 + 10, y + 20, 18, HC_WHITE); }
        if (!g_cwd[0]) {
            col = sel ? HC_WHITE : HC_DIM;
            draw_folder_icon(x0 + 36, y + 6, strncmp(g_rootp[k].path, "/dev_usb", 8) == 0 || !strcmp(g_rootp[k].path, "/dev_hdd0") ? HC_CYAN : HC_AMBER);
            fit_px(g_rootp[k].label, FS_M, w - 120, t, sizeof t);
            hr_text(x0 + 76, base, t, FS_M, col, 2);
            continue;
        }
        {
            Ent *e = &g_ents[k];
            char sz[24], lp[PATH_CAP];
            int dim = pick && !e->is_dir;
            col = sel ? HC_WHITE : (dim ? HC_MUTE : HC_DIM);
            if (e->is_dir) { draw_folder_icon(x0 + 36, y + 6, HC_AMBER); sz[0] = 0; }
            else {
                fmt_size(e->size, sz, sizeof sz);
                if (!pick) { snprintf(lp, sizeof lp, "%s/%s", g_cwd, e->name); draw_checkbox(x0 + 37, y + 7, mark_find(lp) >= 0); }
            }
            fit_px(e->name, FS_M, w - 120 - (sz[0] ? hr_tw(sz, FS_M) + 30 : 0), t, sizeof t);
            hr_text(x0 + 76, base, t, FS_M, col, 2);
            if (sz[0]) hr_text(x0 + w - 20 - hr_tw(sz, FS_M), base, sz, FS_M, col, 2);
        }
    }
    if (g_btop > 0) hr_arrow(x0 + w - 14, BR_Y0 + 14, 1);
    if (g_btop + BR_ROWS < n) hr_arrow(x0 + w - 14, BR_Y0 + BR_ROWS * BR_ROWH + 4, 0);
    if (!pick) {
        char tot[24];
        fmt_size(marks_total(), tot, sizeof tot);
        if (g_nmarks) snprintf(line, sizeof line, "Marcados: %d archivo%s (%s)%s", g_nmarks, g_nmarks == 1 ? "" : "s", tot,
                               g_nmarks >= MARK_MAX ? "  ·  máximo alcanzado" : "");
        else snprintf(line, sizeof line, "Nada marcado todavía");
        hr_text(x0, 640, line, FS_S, g_nmarks ? HC_GREEN : HC_MUTE, 2);
        if (g_list_trunc) hr_text(x0 + 760, 640, "(carpeta muy grande: lista cortada)", FS_S, HC_AMBER, 2);
        hr_hints(hs, 5);
    } else {
        hr_hints(hp, 3);
    }
}

static void draw_sendwait(void)
{
    static const HHint hh[1] = { { "O", "CANCELAR", HC_BO } };
    char l[96], tot[24];
    fmt_size(g_xtotal, tot, sizeof tot);
    hr_head("Enviar");
    hr_panel(230, 250, 1050, 520);
    snprintf(l, sizeof l, "%d archivo%s · %s", g_xn, g_xn == 1 ? "" : "s", tot);
    hr_textc(640, 330, "ESPERANDO QUE TU AMIGO ACEPTE", FS_L, HC_WHITE);
    hr_textc(640, 388, l, FS_M, HC_DIM);
    hr_textc(640, 440, "Tu amigo está eligiendo dónde guardarlo.", FS_S, HC_DIM);
    hr_hints(hh, 1);
}

static void fmt_eta(double secs, char *out, size_t cap)
{
    unsigned s = (unsigned)(secs + 0.5);
    if (secs < 0 || secs > 360000) { snprintf(out, cap, "--"); return; }
    if (s >= 3600) snprintf(out, cap, "%u:%02u:%02u", s / 3600, (s / 60) % 60, s % 60);
    else snprintf(out, cap, "%u:%02u", s / 60, s % 60);
}

static void draw_xfer(void)
{
    static const HHint hh[1] = { { "O", "CANCELAR", HC_BO } };
    static const HHint hc[2] = { { "X", "SÍ, CANCELAR", HC_BX }, { "O", "NO, SEGUIR", HC_BO } };
    char l[160], a[24], b[24], sp[24], eta[24], t[300];
    int sending = g_snd != 0, nfiles = 0, fileno = 0, i, pct;
    XFile *f = (g_xidx >= 0 && g_xidx < g_xn) ? &g_xf[g_xidx] : NULL;
    for (i = 0; i < g_xn; i++) if (!g_xf[i].skip) { nfiles++; if (i <= g_xidx) fileno++; }
    if (fileno == 0 && nfiles) fileno = 1;
    if (fileno > nfiles) fileno = nfiles;
    hr_head(sending ? "Enviando a tu amigo" : "Recibiendo de tu amigo");
    hr_panel(150, 190, 1130, 620);
    if (g_snd == 3) {
        hr_textc(640, 260, "Todo enviado. Tu amigo está verificando...", FS_M, HC_WHITE);
    } else {
        snprintf(l, sizeof l, "Archivo %d de %d", fileno, nfiles);
        hr_text(190, 240, l, FS_M, HC_DIM, 2);
        if (f) { fit_px(f->name, FS_L, 900, t, sizeof t); hr_text(190, 290, t, FS_L, HC_WHITE, 2); }
        hr_bar(190, 310, 1090, 330, g_xfile_done, f ? f->size : 0, HC_CYAN);
    }
    pct = g_xtotal ? (int)(g_xdone * 100 / g_xtotal) : 100;
    snprintf(l, sizeof l, "Total: %d%%", pct);
    hr_text(190, 392, l, FS_L, HC_WHITE, 2);
    hr_bar(190, 410, 1090, 450, g_xdone, g_xtotal, HC_ACC);
    fmt_size(g_xdone, a, sizeof a); fmt_size(g_xtotal, b, sizeof b);
    snprintf(l, sizeof l, "%s de %s", a, b);
    hr_text(190, 494, l, FS_M, HC_DIM, 2);
    if (g_xspeed > 0) {
        fmt_size((uint64_t)g_xspeed, sp, sizeof sp);
        fmt_eta((double)(g_xtotal - g_xdone) / g_xspeed, eta, sizeof eta);
        snprintf(l, sizeof l, "%s/s  ·  quedan %s", sp, eta);
    } else snprintf(l, sizeof l, "midiendo velocidad...");
    hr_text(1090 - hr_tw(l, FS_M), 494, l, FS_M, HC_DIM, 2);
    if (!sending) {
        fit_px(g_rdest, FS_S, 900, t, sizeof t);
        snprintf(l, sizeof l, "Destino: %s", t);
        hr_text(190, 560, l, FS_S, HC_MUTE, 2);
    } else hr_text(190, 560, "Se copia: tus archivos se quedan donde están.", FS_S, HC_MUTE, 2);
    if (g_ru_added) hr_text(1090 - hr_tw("Conexión rápida (UDP)", FS_S), 560, "Conexión rápida (UDP)", FS_S, HC_GREEN, 2);
    if (g_confirm) {
        hr_rect(330, 300, 950, 470, 0xFF0A0C24u, 250);
        hr_frame_rect(330, 300, 950, 470, 3, HC_RED);
        hr_textc(640, 372, "¿CANCELAR LA TRANSFERENCIA?", FS_L, HC_WHITE);
        hr_textc(640, 420, sending ? "Tu amigo se quedará solo con lo ya completo." : "El archivo a medias se borrará.", FS_S, HC_DIM);
        hr_hints(hc, 2);
    } else hr_hints(hh, 1);
}

static void draw_result(void)
{
    static const HHint hh[1] = { { "X", "CONTINUAR", HC_BX } };
    int ok = 0, bad = 0, skip = 0, pend = 0, i, y;
    char l[200], t[300];
    for (i = 0; i < g_xn; i++) {
        if (g_xf[i].skip) skip++;
        else if (g_xf[i].result == FR_OK) ok++;
        else if (g_xf[i].result) bad++;
        else pend++;
    }
    hr_head(g_res_send ? "Enviar" : "Recibir");
    hr_panel(150, 190, 1130, 620);
    if (g_res_cancel == 0 && bad == 0) hr_textc(640, 260, "¡LISTO!", FS_H, HC_GREEN);
    else if (g_res_cancel == 0) hr_textc(640, 260, "TERMINÓ CON ERRORES", FS_H, HC_AMBER);
    else if (g_res_cancel >= 101 && g_res_cancel <= 102 && g_res_send && ok == 0 && bad == 0) hr_textc(640, 260, "NO SE ENVIÓ", FS_H, HC_AMBER);
    else hr_textc(640, 260, "TRANSFERENCIA CANCELADA", FS_H, HC_RED);
    y = 320;
    if (g_res_why[0]) { hr_textc(640, y, g_res_why, FS_M, HC_WHITE); y += 44; }
    if (ok || g_res_cancel == 0) {
        snprintf(l, sizeof l, "%d archivo%s copiado%s y verificado%s (CRC32 correcto)", ok, ok == 1 ? "" : "s", ok == 1 ? "" : "s", ok == 1 ? "" : "s");
        hr_textc(640, y, l, FS_M, ok ? HC_GREEN : HC_DIM); y += 40;
    }
    if (skip) { snprintf(l, sizeof l, "%d omitido%s (ya existía%s)", skip, skip == 1 ? "" : "s", skip == 1 ? "" : "n"); hr_textc(640, y, l, FS_M, HC_DIM); y += 40; }
    if (bad) {
        int shown = 0;
        snprintf(l, sizeof l, "%d llegó dañado o no se pudo guardar, y se borró:", bad);
        hr_textc(640, y, l, FS_M, HC_RED); y += 36;
        for (i = 0; i < g_xn && shown < 3; i++)
            if (!g_xf[i].skip && g_xf[i].result && g_xf[i].result != FR_OK) {
                fit_px(g_xf[i].name, FS_S, 860, t, sizeof t);
                hr_textc(640, y, t, FS_S, HC_DIM); y += 30; shown++;
            }
    }
    if (g_res_cancel && pend && ok) { snprintf(l, sizeof l, "Los archivos completos que ya llegaron sí se guardaron."); hr_textc(640, y, l, FS_S, HC_DIM); y += 32; }
    if (!g_res_send && ok) {
        int renamed = 0;
        for (i = 0; i < g_xn; i++) if (g_xf[i].result == FR_OK && strcmp(g_xf[i].saved, g_xf[i].name)) renamed++;
        fit_px(g_rdest, FS_S, 860, t, sizeof t);
        snprintf(l, sizeof l, "Guardado en: %s", t);
        hr_textc(640, 580, l, FS_S, HC_CYAN);
        if (renamed) { snprintf(l, sizeof l, "%d guardado%s con otro nombre, por ejemplo \"archivo (2)\"", renamed, renamed == 1 ? "" : "s"); hr_textc(640, 548, l, FS_S, HC_DIM); }
    }
    hr_hints(hh, 1);
}

static void draw_covers(void)
{
    static const HHint hh[2] = { { "X", "ENVIAR", HC_BX }, { "O", "VOLVER", HC_BO } };
    int i;
    char l[96];
    hr_head("Carátulas");
    hr_panel(230, 190, 1050, 600);
    for (i = 0; i < 5; i++) {
        const char *nm = k_emus[i].label + (strncmp(k_emus[i].label, "ROMs de ", 8) ? 0 : 8);
        int have = g_cov_have[i], left = have - g_cov_sent[i];
        const char *r;
        if (have < 0) r = "no instalado";
        else if (have == 0) r = "sin carátulas";
        else if (g_cov_sent[i] > 0 && left > 0) { snprintf(l, sizeof l, "%d por enviar", left); r = l; }
        else if (g_cov_sent[i] > 0) r = "enviadas";
        else { snprintf(l, sizeof l, "%d carátula%s", have, have == 1 ? "" : "s"); r = l; }
        hr_row(250, 210 + i * 62, 780, 50, nm, r, i == g_msel, have <= 0);
    }
    hr_textc(640, 548, "Se envían todas las carátulas del emulador que elijas.", FS_S, HC_DIM);
    hr_textc(640, 578, "Tu amigo elige en qué carpeta guardarlas al aceptar.", FS_S, HC_DIM);
    hr_hints(hh, 2);
}

static void draw_offer(void)
{
    static const HHint hh[2] = { { "X", "ELEGIR", HC_BX }, { "O", "RECHAZAR", HC_BO } };
    char l[200], t[300], tot[24], fr[24];
    int i, y = 300;
    uint64_t fs;
    fmt_size(g_xtotal, tot, sizeof tot);
    hr_head("Tu amigo quiere enviarte archivos");
    hr_panel(150, 180, 1130, 640);
    snprintf(l, sizeof l, "%d archivo%s · %s", g_xn, g_xn == 1 ? "" : "s", tot);
    hr_text(190, 230, l, FS_L, HC_WHITE, 2);
    for (i = 0; i < g_xn && i < 4; i++) {
        char sz[24];
        fmt_size(g_xf[i].size, sz, sizeof sz);
        fit_px(g_xf[i].name, FS_S, 760, t, sizeof t);
        hr_text(210, 270 + i * 30, t, FS_S, HC_DIM, 2);
        hr_text(1090 - hr_tw(sz, FS_S), 270 + i * 30, sz, FS_S, HC_DIM, 2);
    }
    if (g_xn > 4) { snprintf(l, sizeof l, "... y %d más", g_xn - 4); hr_text(210, 270 + 4 * 30, l, FS_S, HC_MUTE, 2); }
    y = 420;
    fit_px(g_rdest, FS_S, 760, t, sizeof t);
    snprintf(l, sizeof l, "Destino: %s", t);
    hr_row(180, y, 920, 50, "CAMBIAR DESTINO", NULL, g_osel == 0, 0);
    hr_text(190, y + 82, l, FS_S, HC_CYAN, 2);
    fs = fs_free(g_rdest);
    if (fs == UINT64_MAX) snprintf(l, sizeof l, "Espacio libre: no se pudo leer");
    else { fmt_size(fs, fr, sizeof fr); snprintf(l, sizeof l, "Espacio libre: %s", fr); }
    hr_text(190, y + 112, l, FS_S, fs != UINT64_MAX && fs < g_xtotal + (1u << 20) ? HC_RED : HC_DIM, 2);
    hr_row(180, y + 128, 450, 50, "ACEPTAR", NULL, g_osel == 1, 0);
    hr_row(650, y + 128, 450, 50, "RECHAZAR", NULL, g_osel == 2, 0);
    if (g_offer_warn[0]) hr_textc(640, 628, g_offer_warn, FS_S, HC_RED);
    else if (g_cov_offer) hr_textc(640, 620, "Son carátulas: en CAMBIAR DESTINO elige la carpeta del emulador", FS_S, HC_CYAN);
    hr_hints(hh, 2);
}

static void draw_dest(void)
{
    static const HHint hh[2] = { { "X", "ELEGIR", HC_BX }, { "O", "VOLVER", HC_BO } };
    int i, pitch = g_ndpl > 7 ? 52 : 60, rh = g_ndpl > 7 ? 44 : 50;     /* v1.6: con 5 emuladores son 8 filas */
    hr_head("¿Dónde lo guardas?");
    hr_panel(230, 190, 1050, 190 + g_ndpl * pitch + 30);
    for (i = 0; i < g_ndpl; i++) {
        const char *r = !g_dpl[i].ok ? "no instalado" : (!strcmp(g_dpl[i].path, g_rdest) ? "actual" : NULL);
        hr_row(250, 205 + i * pitch, 780, rh, g_dpl[i].label, r, i == g_dsel, !g_dpl[i].ok);
    }
    hr_hints(hh, 2);
}

static void draw_conflict(void)
{
    static const char *rows[4] = { "REEMPLAZAR los que ya están", "RENOMBRAR: guardar como \"nombre (2)\"", "OMITIR: no copiar esos", "VOLVER" };
    static const HHint hh[1] = { { "X", "ELEGIR", HC_BX } };
    char l[160], t[300];
    int i, n = 0, shown = 0;
    for (i = 0; i < g_xn; i++) if (g_xf[i].conflict) n++;
    hr_head("Algunos archivos ya existen");
    hr_panel(200, 180, 1080, 640);
    snprintf(l, sizeof l, "%d archivo%s ya existe%s en la carpeta destino:", n, n == 1 ? "" : "s", n == 1 ? "" : "n");
    hr_text(240, 230, l, FS_M, HC_WHITE, 2);
    for (i = 0; i < g_xn && shown < 3; i++)
        if (g_xf[i].conflict) { fit_px(g_xf[i].name, FS_S, 780, t, sizeof t); hr_text(260, 268 + shown * 30, t, FS_S, HC_DIM, 2); shown++; }
    if (n > 3) { snprintf(l, sizeof l, "... y %d más", n - 3); hr_text(260, 268 + 3 * 30, l, FS_S, HC_MUTE, 2); }
    draw_menu_rows(rows, 4, g_msel, 230, 384, 820);
    hr_hints(hh, 1);
}

static void draw_msg(void)
{
    static const HHint hh[1] = { { "X", "CONTINUAR", HC_BX } };
    hr_head(NULL);
    hr_panel(200, 250, 1080, 500);
    hr_textc(640, 350, g_msg1, FS_L, g_msg_col);
    if (g_msg2[0]) hr_textc(640, 410, g_msg2, FS_M, HC_DIM);
    hr_hints(hh, 1);
}

static void draw(void)
{
    switch (g_scr) {
    case SC_MENU:     draw_menu(); break;
    case SC_HOSTWAIT: draw_hostwait(); break;
    case SC_CODE:     draw_code(); break;
    case SC_HELLO:    draw_hello(); break;
    case SC_HUB:      draw_hub(); break;
    case SC_BROWSE:   draw_browse(0); break;
    case SC_PICK:     draw_browse(1); break;
    case SC_SENDWAIT: draw_sendwait(); break;
    case SC_XFER:     draw_xfer(); break;
    case SC_RESULT:   draw_result(); break;
    case SC_OFFER:    draw_offer(); break;
    case SC_DEST:     draw_dest(); break;
    case SC_CONFLICT: draw_conflict(); break;
    case SC_COVERS:   draw_covers(); break;
    default:          draw_msg(); break;
    }
}

/* ------------------------------------------------------------------ */
/* Acciones                                                             */
/* ------------------------------------------------------------------ */
static void start_host(void)
{
    uint32_t ip = 0;
    int got = 0, mism = 0;
    Upnp up;
    net_ensure();
    memset(&up, 0, sizeof up);
    g_is_host = 1;
    if (g_upnp_on) {
        draw_busy("CREANDO SALA...", "Abriendo el puerto (UPnP)");
        upnp_open(g_port, &up);
        if (!g_running) return;
    } else logf_("upnp: apagado (config.txt)");
    draw_busy("CREANDO SALA...", "Buscando tu IP pública");
    if (g_cfg_public_ip[0] && parse_ip(g_cfg_public_ip, &ip)) got = 1;
    else if (get_public_ip(&ip)) got = 1;
    else logf_("ipify: no pude obtener la IP publica");
    if (!got && up.public_ip && !ip_privada(up.public_ip)) { ip = up.public_ip; got = 1; logf_("uso la IP WAN del router"); }
    if (!got) { upnp_close(); show_msg("NO PUDE OBTENER TU IP PÚBLICA", "Revisa la conexión a internet de la PS3", HC_RED, SC_MENU); return; }
    if (up.public_ip && up.public_ip != ip) mism = 1;
    code_encode(ip, g_room_code);
    g_lfd = tcp_listen(g_port);
    if (g_lfd < 0) { upnp_close(); show_msg("NO PUDE ABRIR EL PUERTO", NULL, HC_RED, SC_MENU); return; }
    snprintf(g_room_l2, sizeof g_room_l2, "Puerto TCP %d", g_port);
    g_room_col = HC_AMBER;
    if (!g_upnp_on)                                    snprintf(g_room_l3, sizeof g_room_l3, "UPnP apagado: abre el puerto a mano");
    else if (!up.router)                               snprintf(g_room_l3, sizeof g_room_l3, "Sin UPnP: abre el puerto a mano en el router");
    else if (up.public_ip && ip_privada(up.public_ip)) snprintf(g_room_l3, sizeof g_room_l3, "El router no tiene IP pública (CGNAT)");
    else if (mism)                                     snprintf(g_room_l3, sizeof g_room_l3, "Router e internet: IP distinta");
    else if (up.opened)                              { snprintf(g_room_l3, sizeof g_room_l3, "UPnP: puerto abierto"); g_room_col = HC_GREEN; }
    else                                               snprintf(g_room_l3, sizeof g_room_l3, "UPnP rechazado: abre el puerto a mano");
    logf_("sala creada: ip=%u.%u.%u.%u puerto=%d codigo=%s (%s)", IP4(ip), g_port, g_room_code, g_room_l3);
    go(SC_HOSTWAIT);
}

static void poll_accept(void)
{
    if (g_lfd < 0) return;
    if (fd_wait(g_lfd, POLLIN, 0) > 0) {
        struct sockaddr_in pa;
        socklen_t pl = sizeof pa;
        int c;
        memset(&pa, 0, sizeof pa);
        c = accept(g_lfd, (struct sockaddr *)&pa, &pl);
        if (c >= 0) {
            if (g_streams_cfg <= 0) { closesocket(g_lfd); g_lfd = -1; }     /* v1.1: con conexiones de datos el socket de escucha sigue abierto */
            conn_start(c, ntohl(pa.sin_addr.s_addr));
            go(SC_HELLO);
        } else logf_("accept fallo (errno=%d)", errno);
    }
}

/* v1.1, cliente: abre las conexiones de datos hacia el host (una tras otra; si una falla, se sigue con las que hay) */
static void bulk_connect_all(void)
{
    int i, ok = 0;
    if (g_is_host || g_streams_cfg <= 0 || g_net < 0 || !bulk_ring_ok()) return;
    draw_busy("PREPARANDO CONEXIONES...", "Solo la primera vez");
    for (i = 0; i < g_streams_cfg && i < BS_MAX; i++) {
        int fd, one = 1;
        BStream *s;
        uint8_t *h;
        g_pre_kb = g_sockbuf_kb; fd = tcp_connect(g_peer_ip, g_port, 4000); g_pre_kb = 0;
        if (fd < 0) { logf_("conexiones de datos: la %d fallo; sigo con %d", i + 1, ok); break; }
        sock_bufs(fd);
        logf_("conexion de datos %d: buffer snd=%d rcv=%d", i + 1, g_buf_snd, g_buf_rcv);
        setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        sock_nonblock(fd, 1);
        s = bs_add(fd, 1);
        if (!s) { closesocket(fd); break; }
        h = s->tx;
        h[0] = M_STREAM; h[1] = 0; put16(h + 2, 0); put32(h + 4, PROTO_MAGIC); put32(h + 8, (uint32_t)i); put32(h + 12, 0);
        s->tt = HDR;
        bs_flush(s);
        ok++;
    }
    logf_("conexiones de datos: %d listas (de %d pedidas)", ok, g_streams_cfg);
}

static void enter_code_screen(void)
{
    int i;
    memset(g_code_d, 0, sizeof g_code_d);
    g_code_pos = 0; g_code_saved = 0;
    if (strlen(g_last_code) == 10) { for (i = 0; i < 10; i++) g_code_d[i] = g_last_code[i] - '0'; g_code_saved = 1; }
    go(SC_CODE);
}

static void do_connect(void)
{
    char code[16], l2[48];
    uint32_t ip;
    int i, fd;
    for (i = 0; i < 10; i++) code[i] = (char)('0' + g_code_d[i]);
    code[10] = 0;
    if (!code_decode(code, &ip)) { show_msg("CÓDIGO NO VÁLIDO", "Revisa los 10 dígitos", HC_RED, SC_CODE); return; }
    if (strcmp(g_last_code, code) != 0) { snprintf(g_last_code, sizeof g_last_code, "%s", code); code_save(); logf_("codigo guardado en nova.txt"); }
    net_ensure();
    g_is_host = 0;
    snprintf(l2, sizeof l2, "%u.%u.%u.%u : %d", IP4(ip), g_port);
    draw_busy("CONECTANDO...", l2);
    g_pre_kb = g_sockbuf_kb;
    fd = tcp_connect(ip, g_port, 10000);
    g_pre_kb = 0;
    if (fd < 0) {
        show_msg(g_conn_kind == 1 ? "SIN RESPUESTA DE TU AMIGO (10 S)" : "TU AMIGO NO ACEPTÓ LA CONEXIÓN",
                 "¿Creó la sala? ¿El código es el de hoy?", HC_RED, SC_CODE);
        return;
    }
    logf_("connect OK en %u ms", (unsigned)g_conn_ms);
    conn_start(fd, ip);
    go(SC_HELLO);
}

/* quien recibe: ACEPTAR (con o sin conflictos ya resueltos) */
static void offer_accept_final(void)
{
    uint8_t act[MARK_MAX];
    uint64_t need = 0, fs;
    int i;
    for (i = 0; i < g_xn; i++) {
        g_xf[i].skip = (uint8_t)(g_xf[i].conflict && g_conflict_mode == 2);
        g_xf[i].result = 0; g_xf[i].saved[0] = 0;
        act[i] = g_xf[i].skip;
        if (!g_xf[i].skip) need += g_xf[i].size;
    }
    fs = fs_free(g_rdest);
    if (fs != UINT64_MAX && fs < need + (1u << 20)) {
        char a[24], b[24];
        fmt_size(need, a, sizeof a); fmt_size(fs, b, sizeof b);
        snprintf(g_offer_warn, sizeof g_offer_warn, "NO HAY ESPACIO: se necesitan %s y hay %s libres", a, b);
        go(SC_OFFER); g_osel = 0;
        return;
    }
    snprintf(g_last_dest, sizeof g_last_dest, "%s", g_rdest);
    g_xtotal = need; g_xdone = 0; g_xidx = 0; g_xfile_done = 0; g_xpart[0] = 0;
    for (i = 0; i < g_xn && g_xf[i].skip; i++) {}
    g_xidx = i < g_xn ? i : 0;
    xfer_reset_speed();
    g_rx_bulk = 0;
    if (tx_put(M_ANSWER, ANS_ACCEPT, 0, g_offer_id, 0, act, (size_t)g_xn)) {
        g_rcv = 2;
        logf_("oferta %08x aceptada -> %s (%llu bytes, modo conflicto %d)", (unsigned)g_offer_id, g_rdest, (unsigned long long)need, g_conflict_mode);
        go(SC_XFER);
    }
}

static void offer_accept(void)
{
    int i, conflicts = 0;
    g_offer_warn[0] = 0;
    if (!mkdir_p(g_rdest)) { snprintf(g_offer_warn, sizeof g_offer_warn, "No pude usar esa carpeta: elige otra"); return; }
    for (i = 0; i < g_xn; i++) {
        char p[PATH_CAP];
        snprintf(p, sizeof p, "%s/%s", g_rdest, g_xf[i].name);
        g_xf[i].conflict = (uint8_t)fs_exists(p);
        conflicts += g_xf[i].conflict;
    }
    g_conflict_mode = 0;
    if (conflicts) { go(SC_CONFLICT); return; }
    offer_accept_final();
}

static void offer_reject(void)
{
    tx_put(M_ANSWER, ANS_REJECT, 0, g_offer_id, 0, NULL, 0);
    g_rcv = 0;
    logf_("oferta %08x rechazada", (unsigned)g_offer_id);
    go(g_ret_scr);
}

static void browse_enter(void)
{
    if (!g_cwd[0]) {
        if (g_bsel < g_nrootp) {
            mkdir_p(g_rootp[g_bsel].path);
            browse_load(g_rootp[g_bsel].path, NULL);
        }
        return;
    }
    if (g_bsel < g_nents && g_ents[g_bsel].is_dir) {
        char p[PATH_CAP];
        snprintf(p, sizeof p, "%s/%s", g_cwd, g_ents[g_bsel].name);
        browse_load(p, NULL);
    }
}

/* ------------------------------------------------------------------ */
/* Entrada por pantalla                                                 */
/* ------------------------------------------------------------------ */
static void list_move(uint32_t e, int *sel, int n, int page)
{
    if (n <= 0) { *sel = 0; return; }
    if (e & UI_UP)    *sel = *sel > 0 ? *sel - 1 : n - 1;
    if (e & UI_DOWN)  *sel = *sel < n - 1 ? *sel + 1 : 0;
    if (page && (e & UI_LEFT))  { *sel -= page; if (*sel < 0) *sel = 0; }
    if (page && (e & UI_RIGHT)) { *sel += page; if (*sel > n - 1) *sel = n - 1; }
}

static void handle(uint32_t e)
{
    if (!e) return;
    switch (g_scr) {
    case SC_MENU:
        list_move(e, &g_msel, 3, 0);
        if (e & UI_OK) {
            if (g_msel == 0) start_host();
            else if (g_msel == 1) enter_code_screen();
            else g_running = 0;
        }
        break;
    case SC_HOSTWAIT:
        if (e & UI_CANCEL) { conn_close(0); go(SC_MENU); }
        break;
    case SC_CODE:
        if (e & UI_UP)    { g_code_d[g_code_pos] = (g_code_d[g_code_pos] + 1) % 10; g_code_saved = 0; }
        if (e & UI_DOWN)  { g_code_d[g_code_pos] = (g_code_d[g_code_pos] + 9) % 10; g_code_saved = 0; }
        if (e & UI_LEFT)  { if (g_code_pos > 0) g_code_pos--; }
        if (e & (UI_RIGHT | UI_OK)) { if (g_code_pos < 9) g_code_pos++; }
        if (e & UI_CANCEL) go(SC_MENU);
        else if (e & UI_START) do_connect();
        break;
    case SC_HELLO:
        if (e & UI_CANCEL) { conn_close(1); go(SC_MENU); }
        break;
    case SC_HUB:
        list_move(e, &g_msel, 3, 0);
        if (e & UI_OK) {
            if (g_msel == 0) { if (!g_cwd[0]) browse_load("", NULL); else browse_load(g_cwd, NULL); go(SC_BROWSE); }
            else if (g_msel == 1) { cov_counts(); go(SC_COVERS); }
            else { conn_close(1); go(SC_MENU); }
        }
        break;
    case SC_COVERS:
        list_move(e, &g_msel, 5, 0);
        if (e & UI_CANCEL) { go(SC_HUB); g_msel = 1; }
        else if (e & UI_OK) {
            int emu = g_msel, i, n = 0;
            if (g_cov_have[emu] > 0 && g_cov_have[emu] > g_cov_sent[emu]) {
                char lp[PATH_CAP], fp[PATH_CAP];
                cov_scan(emu);
                cov_dir(emu, lp, sizeof lp);
                memcpy(g_cov_stash, g_marks, sizeof(Mark) * (size_t)g_nmarks);
                g_cov_stash_n = g_nmarks;
                g_nmarks = 0;
                for (i = g_cov_sent[emu]; i < g_ncents && n < MARK_MAX; i++, n++) {
                    snprintf(fp, sizeof fp, "%s/%s", lp, g_cents[i].name);
                    snprintf(g_marks[g_nmarks].path, sizeof g_marks[g_nmarks].path, "%s", fp);
                    g_marks[g_nmarks].size = g_cents[i].size;
                    g_nmarks++;
                }
                g_cov_send = 1; g_cov_emu = emu;
                send_offer();
                if (g_snd == 1) { logf_("caratulas: envio de %s (%d desde la %d)", k_emus[emu].appid, g_nmarks, g_cov_sent[emu] + 1); go(SC_SENDWAIT); }
                else { cov_end(); show_msg("NO SE PUDO ENVIAR", "No encontré las carátulas", HC_RED, SC_COVERS); }
            }
        }
        break;
    case SC_BROWSE:
    case SC_PICK: {
        int pick = g_scr == SC_PICK, n = browse_count();
        list_move(e, &g_bsel, n, BR_ROWS);
        if (e & UI_OK) {
            if (!pick && g_cwd[0] && g_bsel < g_nents && !g_ents[g_bsel].is_dir) {
                char p[PATH_CAP];
                snprintf(p, sizeof p, "%s/%s", g_cwd, g_ents[g_bsel].name);
                mark_toggle(p, g_ents[g_bsel].size, -1);
            } else browse_enter();
        } else if ((e & UI_SQUARE) && !pick && g_cwd[0] && g_bsel < g_nents && !g_ents[g_bsel].is_dir) {
            char p[PATH_CAP];
            snprintf(p, sizeof p, "%s/%s", g_cwd, g_ents[g_bsel].name);
            mark_toggle(p, g_ents[g_bsel].size, -1);
            if (g_bsel < n - 1) g_bsel++;                 /* marcar varios seguidos es mas rapido */
        } else if ((e & UI_TRI) && !pick && g_cwd[0]) {
            int i, all = 1, any = 0;
            char p[PATH_CAP];
            for (i = 0; i < g_nents; i++) if (!g_ents[i].is_dir) { any = 1; snprintf(p, sizeof p, "%s/%s", g_cwd, g_ents[i].name); if (mark_find(p) < 0) all = 0; }
            for (i = 0; any && i < g_nents; i++) if (!g_ents[i].is_dir) { snprintf(p, sizeof p, "%s/%s", g_cwd, g_ents[i].name); mark_toggle(p, g_ents[i].size, all ? 0 : 1); }
        } else if (e & UI_START) {
            if (pick) {
                if (g_cwd[0]) { snprintf(g_rdest, sizeof g_rdest, "%s", g_cwd); g_offer_warn[0] = 0; go(SC_OFFER); g_osel = 1; }
            } else if (g_nmarks) {
                send_offer();
                if (g_snd == 1) go(SC_SENDWAIT);
                else show_msg("NO SE PUDO ENVIAR", "Los archivos marcados ya no están", HC_RED, SC_BROWSE);
            }
        } else if (e & UI_CANCEL) {
            if (g_cwd[0]) browse_up();
            else go(pick ? SC_DEST : SC_HUB);
        }
        break;
    }
    case SC_SENDWAIT:
        if (e & UI_CANCEL) {
            tx_put(M_CANCEL, CX_USER, 0, g_offer_id, 0, NULL, 0); g_snd = 0;
            if (g_cov_send) { cov_end(); cov_counts(); go(SC_COVERS); g_msel = g_cov_emu; } else go(SC_BROWSE);
        }
        break;
    case SC_XFER:
        if (g_confirm) {
            if (e & UI_OK) {
                g_confirm = 0;
                if (g_snd) sender_cancel(CX_USER, "CANCELASTE EL ENVÍO");
                else if (g_rcv) receiver_cancel(CX_USER, "CANCELASTE LA RECEPCIÓN");
            } else if (e & UI_CANCEL) g_confirm = 0;
        } else if (e & UI_CANCEL) g_confirm = 1;
        break;
    case SC_RESULT:
        if (e & (UI_OK | UI_CANCEL)) {
            if (g_res_send && g_cov_send) {                    /* v1.7: termino un envio de caratulas */
                int i, ok = 0, em = g_cov_emu;
                for (i = 0; i < g_xn; i++) if (g_xf[i].result == FR_OK) ok++;
                if (ok == g_xn) g_cov_sent[em] += ok;          /* solo si salieron todas se sigue con las siguientes */
                cov_end(); cov_counts();
                go(SC_COVERS); g_msel = em;
            } else if (g_res_send) {
                int i;
                for (i = 0; i < g_xn; i++) if (g_xf[i].result == FR_OK) { int k = mark_find(g_xf[i].path); if (k >= 0) g_marks[k] = g_marks[--g_nmarks]; }
                go(SC_BROWSE);
            } else go(g_ret_scr == SC_RESULT || g_ret_scr == SC_XFER ? SC_HUB : g_ret_scr);
        }
        break;
    case SC_OFFER:
        if (e & UI_UP)   g_osel = 0;
        if (e & UI_DOWN) { if (g_osel == 0) g_osel = 1; }
        if (e & UI_LEFT)  { if (g_osel == 2) g_osel = 1; }
        if (e & UI_RIGHT) { if (g_osel == 1) g_osel = 2; }
        if (e & UI_CANCEL) offer_reject();
        else if (e & UI_OK) {
            if (g_osel == 0) { g_ndpl = g_cov_offer ? places_dest_cov(g_dpl) : places_dest(g_dpl); g_dsel = 0; go(SC_DEST); }
            else if (g_osel == 1) offer_accept();
            else offer_reject();
        }
        break;
    case SC_DEST:
        list_move(e, &g_dsel, g_ndpl, 0);
        if (e & UI_CANCEL) { go(SC_OFFER); g_osel = 0; }
        else if (e & UI_OK) {
            if (!g_dpl[g_dsel].ok) break;
            if (g_dpl[g_dsel].other) { browse_load("", NULL); go(SC_PICK); }
            else { snprintf(g_rdest, sizeof g_rdest, "%s", g_dpl[g_dsel].path); g_offer_warn[0] = 0; go(SC_OFFER); g_osel = 1; }
        }
        break;
    case SC_CONFLICT:
        list_move(e, &g_msel, 4, 0);
        if (e & UI_CANCEL) { go(SC_OFFER); g_osel = 1; }
        else if (e & UI_OK) {
            if (g_msel == 3) { go(SC_OFFER); g_osel = 1; }
            else { g_conflict_mode = g_msel; offer_accept_final(); }
        }
        break;
    default:
        if (e & (UI_OK | UI_CANCEL)) go(g_msg_next);
        break;
    }
}

#ifdef NOVA_HOST
/* condiciones del guion de pruebas (mayusculas): esperar a una pantalla */
static int ui_script_cond(char c)
{
    switch (c) {
    case 'C': return g_scr == SC_HUB;                 /* conectados */
    case 'H': return g_scr == SC_HOSTWAIT;            /* sala creada */
    case 'W': return g_scr == SC_OFFER;               /* llego una oferta */
    case 'S': return g_scr == SC_SENDWAIT;            /* esperando respuesta */
    case 'X': return g_scr == SC_XFER;                /* transfiriendo */
    case 'R': return g_scr == SC_RESULT;              /* pantalla final */
    case 'M': return g_scr == SC_MENU;
    case 'G': return g_scr == SC_MSG;
    case 'B': return g_scr == SC_BROWSE;
    case 'V': return g_scr == SC_COVERS;              /* pantalla de caratulas */
    case 'Z': sleep_ms(500); return 1;                /* pausa de medio segundo */
    default:  return 1;
    }
}
#endif

/* ------------------------------------------------------------------ */
/* Bucle principal                                                      */
/* ------------------------------------------------------------------ */
static void app_prepare(const char *argv0)
{
    char p[400], q[400];
#ifdef NOVA_HOST
    if (getenv("NOVA_ROOT")) snprintf(g_root, sizeof g_root, "%s", getenv("NOVA_ROOT"));
    if (getenv("NOVA_PORT")) g_port = atoi(getenv("NOVA_PORT"));
    if (getenv("NOVA_SCRIPT")) { g_ui_script = getenv("NOVA_SCRIPT"); g_ui_has_script = 1; }
    (void)argv0;
    mkdir_p(g_dir);
#else
    if (argv0) {
        const char *s = strrchr(argv0, '/');
        if (s && s > argv0) {
            size_t n = (size_t)(s - argv0);
            if (n < sizeof g_dir) { memcpy(g_dir, argv0, n); g_dir[n] = 0; }
        }
    }
#endif
    snprintf(p, sizeof p, "%s/nova.log", g_dir);
    snprintf(q, sizeof q, "%s/nova.old.log", g_dir);
    lremove(q);
    lrename(p, q);
    g_log = lfopen(p, "w");
    logf_("NovaSync %s - dir=%s", APP_VER, g_dir);
    crc_init();
    cfg_load();
    code_load();
}

static int app_main(void)
{
    uint32_t last_draw = 0;
    logf_("diag: arranque, preparando fuente y fondo");
    hr_init();
    logf_("diag: fuente y fondo listos");
    ui_prime();
    logf_("diag: entrando al bucle principal");
    while (g_running) {
        uint32_t e, t;
        int busy;
        pump();
        if (g_lfd >= 0 && g_scr == SC_HOSTWAIT) poll_accept();
        if (g_net >= 0) net_service(xfer_active() ? 30 : 2);
        if (g_bs_want && g_net >= 0 && !g_lost) { g_bs_want = 0; bulk_connect_all(); }
        if (g_net >= 0 && g_lost) {
            char why[96];
            int was = xfer_active();
            snprintf(why, sizeof why, "%s", g_lost_why);
            conn_close(0);
            show_msg(why, was ? "La transferencia quedó incompleta (lo completo sí se guardó)" : "Vuelve a crear la sala o a unirte", HC_RED, SC_MENU);
        }
        if (g_scr == SC_HELLO && g_peer_ok) go(SC_HUB);
        else if (g_scr == SC_HELLO && (int)(now_ms() - g_hello_t) > 10000) {
            conn_close(0);
            show_msg("LA OTRA PS3 NO RESPONDIÓ", "¿Tiene abierto NovaSync?", HC_RED, SC_MENU);
        }
        if (g_scr_req >= 0) {
            int r = g_scr_req;
            g_scr_req = -1;
            if (r == SC_OFFER) { g_osel = 1; g_offer_warn[0] = 0; g_scr = SC_OFFER; g_confirm = 0; }
            else go(r);
        }
        e = ui_edges();
        handle(e);
        busy = xfer_active();
        t = now_ms();
        if ((int)(t - last_draw) >= (busy ? 100 : 16)) {
            draw();
            present();
            last_draw = t;
            if (busy) { g_dg_draws++; g_dg_draw_ms += now_ms() - t; }
        } else if (!busy && g_net < 0) sleep_ms(2);
    }
    conn_close(1);
    logf_("salida");
    if (g_log) fclose(g_log);
    return 0;
}

#ifdef NOVA_PS3
int main(int argc, const char *argv[])
{
    app_prepare(argc > 0 ? argv[0] : NULL);
    sysModuleLoad(SYSMODULE_FS);
    ioPadInit(7);
    platform_init();
    return app_main();
}
#else
int main(int argc, char **argv)
{
    app_prepare(argc > 0 ? argv[0] : NULL);
    return app_main();
}
#endif
