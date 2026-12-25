/* settings.c -- the settings of a run (docs/spec §10.3, §16.6), its output, and how it ends.
   A setting never changes the program, the class checking or the result: presentation (--out, --n, --verdict, --strict) and resource bounds
   (--steps, --timeout).  Exit statuses: 0 a result, 1 a failure, 2 a usage error, 4 a halted run. */
#include "cimo.h"
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <signal.h>
#include <sys/time.h>
#include <unistd.h>

/* ------------------------------------------------------------------ the standard output: one buffer, which the clock can write out */
static char out_buf[1 << 16];
static volatile sig_atomic_t out_n;
static void write_all(int fd, const char *s, size_t n) {
  while (n) {
    ssize_t k = write(fd, s, n);
    if (k < 0 && errno == EINTR) continue;
    if (k <= 0) return;
    s += k; n -= (size_t)k;
  }
}
void out_flush(void) { int n = out_n; out_n = 0; write_all(1, out_buf, (size_t)n); }
void out_write(const char *s, int n) {
  static int tty = -1;
  if (tty < 0) tty = isatty(1);
  while (n > 0) {
    int k = (int)sizeof out_buf - out_n;
    if (k > n) k = n;
    memcpy(out_buf + out_n, s, (size_t)k);
    out_n += k; s += k; n -= k;
    if (out_n == (int)sizeof out_buf) out_flush();
  }
  if (tty) out_flush();                      /* a text without an end is seen while it is made */
}

/* ------------------------------------------------------------------ the settings */
static int natural(const char *x, int64_t max, int64_t *out) {
  const char *t = strip(x);
  int64_t v = 0;
  if (!*t) return 0;
  for (; *t; t++) {
    if (*t < '0' || *t > '9') return 0;
    v = v > (max - (*t - '0')) / 10 ? max : v * 10 + (*t - '0');
  }
  *out = v;
  return 1;
}
char *parse_settings(L *args, Settings *s, L **rest) {
  L *files = NULL;
  s->out = NULL; s->n = -1; s->verdict = s->strict = 0; s->steps = -1; s->timeout = -1;
  for (L *a = args; a; a = a->t) {
    const char *o = (const char *)a->h, *what = NULL;
    if (!strcmp(o, "--verdict")) { s->verdict = 1; continue; }
    if (!strcmp(o, "--strict")) { s->strict = 1; continue; }
    if (!strcmp(o, "--out")) what = "one of bin, spec, hum, text";
    else if (!strcmp(o, "--n") || !strcmp(o, "--steps")) what = "a natural number";
    else if (!strcmp(o, "--timeout")) what = "a number of seconds";
    else if (!strcmp(o, "--trace")) what = "a file";
    if (!what) { files = cons((void *)o, files); continue; }
    a = a->t;
    char *bad = xfmt("%s takes %s", o, what);
    if (!a) return bad;
    const char *x = (const char *)a->h;
    int64_t k;
    if (!strcmp(o, "--trace")) return "--trace: this implementation writes no traces (it reads them: run FILE); Rustimo writes them";
    if (!strcmp(o, "--out")) {
      for (int i = 0; MODES[i]; i++) if (!strcmp(MODES[i], x)) s->out = MODES[i];
      if (!s->out || strcmp(s->out, x)) return bad;
    } else if (!strcmp(o, "--timeout")) {
      char *t = strip(x), *end;
      double v = strtod(t, &end);
      if (!*t || *end || strpbrk(t, "xX") || !isfinite(v) || v < 0) return bad;
      s->timeout = v;
    } else if (!natural(x, !strcmp(o, "--n") ? INT_MAX : INT64_MAX, &k)) return bad;
    else if (!strcmp(o, "--n")) s->n = (int)k;
    else s->steps = k;
  }
  *rest = lrev(files);
  return NULL;
}

/* ------------------------------------------------------------------ the time bound, and the end of a run */
static char halt_text[128];
static size_t halt_n;
static void halt(int sig) {
  (void)sig;
  write_all(1, out_buf, (size_t)out_n);
  write_all(2, halt_text, halt_n);
  _exit(4);
}
void start_clock(double seconds) {
  if (seconds < 0) return;
  char num[40];
  for (int k = 1; k <= 17; k++) { snprintf(num, sizeof num, "%.*g", k, seconds); if (strtod(num, NULL) == seconds) break; }
  if (seconds == floor(seconds) && seconds < 1e15) snprintf(num, sizeof num, "%.0f", seconds);
  halt_n = (size_t)snprintf(halt_text, sizeof halt_text, "halted: the time bound of %s s was reached; the run has no result\n", num);
  if (seconds > 1e9) return;
  if (seconds < 1e-6) halt(0);
  signal(SIGALRM, halt);
  struct itimerval t = { { 0, 0 }, { (time_t)seconds, (suseconds_t)((seconds - floor(seconds)) * 1e6) } };
  setitimer(ITIMER_REAL, &t, NULL);
}
int finish(Settings *s, int kind, const char *msg, int unsure) {
  const char *certified = kind == E_UNDEFINED ? "undefined" : unsure ? "U" : "T";
  out_flush();
  switch (kind) {
    case 0: case E_UNDEFINED:
      if (s->verdict) fprintf(stderr, "certified: %s\n", certified);
      if (!s->strict || !strcmp(certified, "T")) return 0;
      fprintf(stderr, "uncertified\n");
      return 1;
    case E_PLACEHOLDER: case E_REFUSED: fprintf(stderr, "%s\n", msg); return 1;
    case E_PRINT: case E_DEMAND: fprintf(stderr, "error: %s\n", msg); return 1;
    case E_HALTED: fprintf(stderr, "halted: %s\n", msg); return 4;
    default: raise_err(kind, msg);
  }
}
