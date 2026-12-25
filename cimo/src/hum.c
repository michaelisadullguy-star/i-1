/* hum.c -- the HUMAN notation of i-1 and doc 2 (counterpart of pymo/hum.py). */
#include "cimo.h"

/* ------------------------------------------------------------------ doc 2 */
static Doc2 *doc2_make(L *entries) {
  Doc2 *d = NEW(Doc2);
  d->entries = entries; d->by_hum = hnew();
  for (L *l = entries; l; l = l->t) {
    Entry *e = (Entry *)l->h;
    hset(d->by_hum, e->hum, cons(e, (L *)hget(d->by_hum, e->hum)));
  }
  for (int i = 0; i < d->by_hum->n; i++) d->by_hum->vals[i] = lrev((L *)d->by_hum->vals[i]);
  return d;
}
Doc2 *doc2_parse(const char *text) {
  L *es = NULL;
  for (L *l = split_on(text, "\n"); l; l = l->t) {
    char *ln1 = strip((const char *)l->h);
    if (!*ln1 || starts_with(ln1, "⍝")) continue;
    int c = find_sub(ln1, " ⍝ ", 0);
    char *ln = c >= 0 ? ssub(ln1, 0, c) : ln1;
    int k = find_sub(ln, " := ", 0);
    if (k < 0) parse_err(xfmt("doc2: bad line %s", py_repr(ln)));
    char *hd = ssub(ln, 0, k), *rest = ln + k + 4;
    int j = rfind_sub(rest, " ; ");
    char *rhs = j >= 0 ? ssub(rest, 0, j) : "";
    L *role = split_ws(j >= 0 ? rest + j + 3 : rest);
    if (!role) parse_err("Prelude.head: empty list");
    Entry *e = NEW(Entry);
    e->hum = strip(hd);
    L *rl = NULL;
    for (L *x = split_on(rhs, " | "); x; x = x->t) rl = cons(strip((const char *)x->h), rl);
    e->rhs = lrev(rl);
    e->role = (const char *)role->h;
    if (role->t) {
      char *endp; const char *ps = (const char *)role->t->h;
      long v = strtol(ps, &endp, 10);
      if (*ps && !*endp) { e->has_prec = 1; e->prec = (int)v; }
    }
    es = cons(e, es);
  }
  return doc2_make(lrev(es));
}
Entry *doc2_find(Doc2 *d, const char *hum, const char **roles) {
  for (L *l = (L *)hget(d->by_hum, hum); l; l = l->t) {
    Entry *e = (Entry *)l->h;
    for (const char **r = roles; *r; r++) if (!strcmp(*r, e->role)) return e;
  }
  return NULL;
}
int all_bin_chars(const char *s) { for (; *s; s++) if (*s != '0' && *s != '1' && *s != '.') return 0; return 1; }
Hash *overload_table(Doc2 *d) {
  Hash *m = hnew();
  for (L *l = d->entries; l; l = l->t) {
    Entry *e = (Entry *)l->h;
    if (!strcmp(e->role, "class") || !strcmp(e->role, "literal") || !strcmp(e->role, "syntax")) continue;
    char *key = !strcmp(e->role, "prefix") ? scat("hum:prefix ", e->hum) : scat("hum:", e->hum);
    L *v = NULL;
    for (L *x = e->rhs; x; x = x->t) { const char *s = (const char *)x->h; if (!(*s && all_bin_chars(s))) v = cons((void *)s, v); }
    hset(m, key, lrev(v));
  }
  return m;
}
Doc2 *doc2_remap(Doc2 *d, Doc1 *d1) {
  L *es = NULL;
  for (L *l = d->entries; l; l = l->t) {
    Entry *e = (Entry *)l->h, *n = NEW(Entry);
    *n = *e;
    L *r = NULL;
    for (L *x = e->rhs; x; x = x->t) {
      const char *s = (const char *)x->h;
      const char *m = is_bin_sym(s) ? (const char *)hget(d1->b2s, s) : NULL;
      r = cons((void *)(m ? m : s), r);
    }
    n->rhs = lrev(r);
    es = cons(n, es);
  }
  return doc2_make(lrev(es));
}

/* ------------------------------------------------------------------ lexer */
enum { H_NUM = 1, H_STR, H_CHR, H_ID, H_OP };
static HTok *mkh(int kind, const char *s, int c) { HTok *t = NEW(HTok); t->kind = kind; t->s = s; t->c = c; return t; }
static HTok *mkstr(int *cs, int n) { HTok *t = mkh(H_STR, encode_range(cs, 0, n), 0); t->cs = cs; t->n = n; return t; }
char *show_htok(HTok *t) {
  switch (t->kind) {
    case H_NUM: return xfmt("('NUM', %s)", py_repr(t->s));
    case H_STR: return xfmt("('STR', %s)", py_repr(t->s));
    case H_CHR: return xfmt("('CHR', %d)", t->c);
    case H_ID: return xfmt("('ID', %s)", py_repr(t->s));
    default: return xfmt("('OP', %s)", py_repr(t->s));
  }
}
static int is_digit(int c) { return c >= '0' && c <= '9'; }
static int is_letter(int c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }
/* the code points of a quoted literal whose body starts at start; NULL if it is unterminated */
static int *quoted(int *cs, int n, int start, int q, int *np, int *next) {
  int end = start;
  while (end < n && cs[end] != q) {
    if (cs[end] == '\\' && (end + 1 >= n || cs[end + 1] == '\n')) return NULL;
    end += cs[end] == '\\' ? 2 : 1;
  }
  if (end >= n) return NULL;
  int *out = NEWN(int, end - start), k = 0;
  for (int i = start; i < end;) if (cs[i] == '\\') out[k++] = escaped(cs, end, i + 1, &i); else out[k++] = cs[i++];
  *np = k; *next = end + 1;
  return out;
}
L *lex_hum(const char *line0) {
  int n0; int *cs = decode(line0, &n0);
  int n = n0;
  while (n > 0 && cp_is_ws(cs[n - 1])) n--;
  int i = 0;
  L *out = NULL;
  for (;;) {
    while (i < n && cp_is_ws(cs[i])) i++;
    if (i >= n) return lrev(out);
    int c = cs[i];
    if (is_digit(c)) {
      int j = i;
      while (j < n && is_digit(cs[j])) j++;
      char *ip = encode_range(cs, i, j);
      if (j + 1 < n && cs[j] == '.' && is_digit(cs[j + 1])) {
        int k = j + 1;
        while (k < n && is_digit(cs[k])) k++;
        out = cons(mkh(H_NUM, xfmt("%s.%s", ip, encode_range(cs, j + 1, k)), 0), out);
        i = k;
      } else { out = cons(mkh(H_NUM, ip, 0), out); i = j; }
      continue;
    }
    if (c == '"' || c == '\'') {
      int next, un, *u = quoted(cs, n, i + 1, c, &un, &next);
      if (u && (c == '"' || un <= 1)) { out = cons(c == '"' ? mkstr(u, un) : mkh(H_CHR, NULL, un ? u[0] : NO_CHAR), out); i = next; continue; }
    }
    if (c == '\\') {
      int j = i + 1;
      while (j < n && is_letter(cs[j])) j++;
      if (j > i + 1) { out = cons(mkh(H_ID, scat("\\", encode_range(cs, i + 1, j)), 0), out); i = j; continue; }
    }
    if (is_letter(c) || c == '_') {
      int j = i;
      while (j < n && (is_letter(cs[j]) || cs[j] == '_' || is_digit(cs[j]))) j++;
      out = cons(mkh(H_ID, encode_range(cs, i, j), 0), out);
      i = j;
      continue;
    }
    char *rest = encode_range(cs, i, i + 3 < n ? i + 3 : n);
    static const char *ops[] = { "|->", "/!=", ":=", "->", "==", "/=", "!=", "!?", "?!", "<=", ">=", "++", "||", NULL };
    const char *found = NULL;
    for (int k = 0; ops[k]; k++) if (starts_with(rest, ops[k])) { found = ops[k]; break; }
    if (found && !strcmp(found, "?!")) parse_err("human notation: ?! is reserved; the assertion of a forgotten value is written  !(?x)");
    if (found) { out = cons(mkh(H_OP, found, 0), out); i += (int)strlen(found); continue; }
    if (c < 128 && strchr("-+*/^(),[]{}|?!<>.=", c)) { out = cons(mkh(H_OP, xfmt("%c", c), 0), out); i++; continue; }
    parse_err(xfmt("human notation: cannot read %s", py_repr(encode_range(cs, i, i + 12 < n ? i + 12 : n))));
  }
}
/* the length of a line up to its comment (`--` outside a literal); the brackets that it opens less those that it closes are added to depth */
static int without_comment(const char *s, int *depth) {
  int i = 0;
  for (; s[i]; i++) {
    if (s[i] == '"' || s[i] == '\'') {
      int j = i + 1;
      while (s[j] && s[j] != s[i]) j += s[j] == '\\' && s[j + 1] ? 2 : 1;
      if (s[j]) i = j;
    } else if (s[i] == '-' && s[i + 1] == '-') return i;
    else if (strchr("([{", s[i])) ++*depth;
    else if (strchr(")]}", s[i])) --*depth;
  }
  return i;
}
/* a logical line ends at a newline outside parentheses; `--` starts a comment */
static L *hum_logical_lines(const char *text) {
  L *out = NULL;
  Buf *cur = bnew();
  int depth = 0;
  for (L *l = split_on(text, "\n"); l; l = l->t) {
    const char *ln = (const char *)l->h;
    baddc(cur, ' '); badd(cur, ssub(ln, 0, without_comment(ln, &depth)));
    if (depth <= 0) {
      char *s = strip(bstr(cur));
      if (*s) out = cons(s, out);
      cur = bnew(); depth = 0;
    }
  }
  char *s = strip(bstr(cur));
  if (*s) out = cons(s, out);
  return lrev(out);
}

/* ------------------------------------------------------------------ parser */
Hum *mk_hum(Doc2 *d) {
  Hum *h = NEW(Hum);
  h->doc = d; h->infix = hnew(); h->prefix = hnew(); h->classes = hnew();
  for (L *l = d->entries; l; l = l->t) {
    Entry *e = (Entry *)l->h;
    if (!strcmp(e->role, "infixl") || !strcmp(e->role, "infixr") || !strcmp(e->role, "infix")) hset(h->infix, e->hum, e);
    if (!strcmp(e->role, "prefix")) hset(h->prefix, e->hum, e);
  }
  return h;
}
static void oob(void) { parse_err("list index out of range"); }
static int is_op(HTok *t, const char *o) { return t->kind == H_OP && !strcmp(t->s, o); }
static int is_id_s(HTok *t, const char *o) { return t->kind == H_ID && !strcmp(t->s, o); }
static const char *CLASS_ROLE[] = { "class", NULL }, *LITERAL_ROLE[] = { "literal", NULL }, *VALUE_ROLE[] = { "value", NULL };

static int op_at(L *r, const char *o) { return r && is_op((HTok *)r->h, o); }
static int id_at(L *r, const char *o) { return r && is_id_s((HTok *)r->h, o); }
static const char *tok_text(HTok *t) { return t->kind == H_CHR ? cp_string(t->c) : t->s; }

/* ---- static parameters of classes (docs/spec Definition 14.10): numbers, their sums, differences, products and powers, computed by the reader */
#define STATIC_ERR "a static parameter is a number or a list of numbers that are written out"
static Big *static_power(L *ts, L **rest) {
  if (!ts || ((HTok *)ts->h)->kind != H_NUM || strchr(((HTok *)ts->h)->s, '.')) parse_err(STATIC_ERR);
  Big *n = big_parse_dec(((HTok *)ts->h)->s);
  L *r = ts->t;
  if (op_at(r, "^")) {
    int64_t k;
    if (!big_to_i64(static_power(r->t, &r), &k) || k > 100000) parse_err("the exponent in a static parameter is too large");
    Big *b = n; n = big_one();
    for (; k; k >>= 1) { if (k & 1) n = big_mul(n, b); if (k > 1) b = big_mul(b, b); }
  }
  *rest = r;
  return n;
}
static Big *static_product(L *ts, L **rest) {
  L *r; Big *n = static_power(ts, &r);
  while (op_at(r, "*")) n = big_mul(n, static_power(r->t, &r));
  *rest = r;
  return n;
}
static Big *static_sum(L *ts, L **rest) {
  int neg = op_at(ts, "-");
  L *r; Big *n = static_product(neg ? ts->t : ts, &r);
  if (neg) n = big_neg(n);
  while (op_at(r, "+") || op_at(r, "-")) {
    int minus = op_at(r, "-");
    Big *m = static_product(r->t, &r);
    n = minus ? big_sub(n, m) : big_add(n, m);
  }
  *rest = r;
  return n;
}
/* the code of a list (Big*) of integers: the blocks pf(w) of their codes, one after the other (docs/spec Definition 2.8) */
static char *list_code(L *ns) {
  Buf *out = bnew();
  for (; ns; ns = ns->t) {
    char *w = big_numeral_text((Big *)ns->h);
    unsigned len = (unsigned)strlen(w) + 1;
    int bits = 0;
    while (len >> bits) bits++;
    for (int i = 1; i < bits; i++) baddc(out, '1');
    baddc(out, '0');
    for (int i = bits - 2; i >= 0; i--) baddc(out, (len >> i) & 1 ? '1' : '0');
    badd(out, w);
  }
  return out->n ? bstr(out) : "0";
}
/* the product of two polynomials modulo p and a monic f of degree n */
static void gf_mul(const int64_t *a, const int64_t *b, const int64_t *f, int n, int64_t p, int64_t *out) {
  int64_t c[128] = { 0 };
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) c[i + j] = (int64_t)((c[i + j] + (__int128)a[i] * b[j]) % p);
  for (int k = 2 * n - 2; k >= n; k--) for (int j = 0; j < n; j++) c[k - n + j] = (int64_t)(((c[k - n + j] - (__int128)c[k] * f[j]) % p + p) % p);
  memcpy(out, c, sizeof(int64_t) * (size_t)n);
}
/* is the class of X modulo f to the power e the class of 1? */
static int gf_order_divides(const int64_t *f, int n, int64_t p, int64_t e) {
  int64_t r[64] = { 1 }, b[64] = { 0 };
  if (n == 1) b[0] = (p - f[0]) % p; else b[1] = 1;
  for (; e; e >>= 1) { if (e & 1) gf_mul(r, b, f, n, p, r); gf_mul(b, b, f, n, p, b); }
  if (r[0] != 1) return 0;
  for (int i = 1; i < n; i++) if (r[i]) return 0;
  return 1;
}
/* the default modulus of GF(p, n): the first monic primitive polynomial of degree n in the order of the number Σ aⱼ pʲ of its coefficients
   (docs/spec Example 14.13 (iv)) */
static L *default_modulus(Big *pb, Big *nb) {
  int64_t p = 0, n = 0;
  int ok = pb && big_to_i64(pb, &p) && big_to_i64(nb, &n) && p >= 2 && n >= 1 && n <= 64;
  __int128 size = 1;
  for (int64_t i = 0; ok && i < n; i++) { size *= p; if (size > 1000000000000LL) ok = 0; }
  if (!ok) parse_err("GF(p, n) finds its modulus for a prime p and a degree n with p^n up to 10^12; else write the polynomial, lowest degree first");
  for (int64_t d = 2; d * d <= p; d++) if (p % d == 0) parse_err(xfmt("GF(%lld, %lld): %lld is not a prime", (long long)p, (long long)n, (long long)p));
  int64_t order = (int64_t)size - 1, primes[64], m = order;
  int np = 0;
  for (int64_t d = 2; d * d <= m; d++) if (m % d == 0) { primes[np++] = d; while (m % d == 0) m /= d; }
  if (m > 1) primes[np++] = m;
  for (int64_t j = 1; j <= order; j++) {
    int64_t f[64] = { 0 }, q = j;
    for (int i = 0; i < n; i++) { f[i] = q % p; q /= p; }
    int found = f[0] && gf_order_divides(f, (int)n, p, order);
    for (int i = 0; i < np && found; i++) if (gf_order_divides(f, (int)n, p, order / primes[i])) found = 0;
    if (found) {
      L *out = l1(big_one());
      for (int i = (int)n - 1; i >= 0; i--) out = cons(big_of_i64(f[i]), out);
      return out;
    }
  }
  parse_err(xfmt("GF(%lld, %lld): no primitive polynomial was found", (long long)p, (long long)n));
}
/* the coefficients (Big*) reduced modulo p, without zeros at the end */
static L *reduced(L *items, Big *p) {
  if (big_is_zero(p)) p = big_one();
  L *rev = NULL;
  for (L *x = items; x; x = x->t) { Big *q, *r; big_divrem((Big *)x->h, p, &q, &r); rev = cons(big_is_neg(r) ? big_add(r, p) : r, rev); }
  while (rev && big_is_zero((Big *)rev->h)) rev = rev->t;
  return lrev(rev);
}

static Ty *class_expr(Hum *h, L *ts, L **rest);
static Ty *class_in(Hum *h, L *ts, L *scope, L **rest);
static Ty *set_label(Hum *h, L *ts, L *scope, L **rest);
/* the arguments of a class: classes, numbers, and lists of numbers; ts starts behind the parenthesis */
static L *class_args(Hum *h, const char *name, L *ts, L **rest) {
  L *out = NULL, *r = ts;                    /* out: the last argument first */
  int gf = !strcmp(name, "GF");
  for (;;) {
    if (!r) oob();
    Big *p = gf && out ? natural_of_numeral(((Ty *)lnth(out, llen(out) - 1))->name) : NULL;
    if (((HTok *)r->h)->kind == H_NUM) {
      Big *n = static_sum(r, &r);
      if (big_is_neg(n)) parse_err("a static parameter is a natural number, or a list of integers");
      out = cons(kk(gf && llen(out) == 1 ? list_code(default_modulus(p, n)) : big_numeral_text(n)), out);      /* GF(p, n) with a degree n: the default modulus */
    } else if (op_at(r, "[")) {
      L *items = NULL;
      r = r->t;
      if (!op_at(r, "]")) for (;;) {
        items = cons(static_sum(r, &r), items);
        if (!r) oob();
        if (op_at(r, ",")) { r = r->t; continue; }
        if (!op_at(r, "]")) parse_err(STATIC_ERR);
        break;
      }
      r = r->t;
      items = lrev(items);
      out = cons(kk(list_code(p ? reduced(items, p) : items)), out);       /* a polynomial over Zmod(p) */
    } else out = cons(class_expr(h, r, &r), out);
    if (!r) oob();
    if (op_at(r, ",")) { r = r->t; continue; }
    if (!op_at(r, ")")) parse_err("missing ) in class");
    *rest = r->t;
    return lrev(out);
  }
}
/* the class in parentheses at ts; NULL when it is none */
static Ty *class_inside(Hum *h, L *ts, L *scope, L **rest) {
  Handler hd;
  if (TRY(hd)) { L *r; Ty *c = class_in(h, ts, scope, &r); ENDTRY(hd); *rest = r; return op_at(r, ")") ? c : NULL; }
  if (cur_err.kind != E_PARSE) raise_err(cur_err.kind, cur_err.msg);
  return NULL;
}
static Ty *class_atom(Hum *h, L *ts, L *scope, L **rest) {
  if (!ts) oob();
  HTok *t = (HTok *)ts->h;
  if (is_op(t, "(")) {
    L *r; Ty *c = class_inside(h, ts->t, scope, &r);
    if (c) { *rest = r->t; return c; }
    return set_label(h, ts, scope, rest);
  }
  if (is_op(t, "{") || is_op(t, "[") || (t->kind == H_ID && lmem_str(t->s, scope))) return set_label(h, ts, scope, rest);
  if (t->kind != H_ID) parse_err(scat("class expected, found ", show_htok(t)));
  int applied = op_at(ts->t, "(");
  Entry *e = doc2_find(h->doc, t->s, CLASS_ROLE);
  if (!e && !hhas(h->classes, t->s)) return set_label(h, ts, scope, rest);
  const char *name = e ? (const char *)lnth(e->rhs, applied ? llen(e->rhs) - 1 : 0) : t->s;       /* Poly alone is the class ℚ[i][x], Poly(C) the polynomials over C */
  *rest = ts->t;
  if (is_class_var(name)) return ty_v(name);
  return ty_k(name, applied ? class_args(h, name, ts->t->t, rest) : NULL);
}
static Ty *class_expr(Hum *h, L *ts, L **rest) { return class_in(h, ts, NULL, rest); }
/* a class where the names of the scope are values */
static Ty *class_in(Hum *h, L *ts, L *scope, L **rest) {
  L *r; Ty *l = class_atom(h, ts, scope, &r);
  if (r && is_op((HTok *)r->h, "->")) {
    L *r2; Ty *rt = class_in(h, r->t, scope, &r2);
    *rest = r2;
    return ty_k("→", l2(l, rt));
  }
  *rest = r;
  return l;
}
static Term *number(const char *text) {
  const char *dot = strchr(text, '.');
  if (!dot) return t_num(big_numeral_text(big_parse_dec(text)));
  char *a = ssub(text, 0, (int)(dot - text)); const char *b = dot + 1;
  Big *den = big_pow10((int)strlen(b));
  return app_s("hum:/", l2(t_num(big_numeral_text(big_parse_dec(scat(a, b)))), t_num(big_numeral_text(den))));
}
static const char *op_key(HTok *t) { return (t->kind == H_OP || t->kind == H_ID) ? t->s : NULL; }
static Term *hum_expr(Hum *h, L *ts, int minprec, L *scope, L **rest);
static Term *atom(Hum *h, L *ts, L *scope, L **rest);
/* e in C, or e in S with the label of the class of the elements of the set S with its guard (docs/spec Definition 7.1) */
static Term *labelled(Ty *c, Term *e) { Term *s = label_set(c); return s ? app_s("hum:label", l3(t_str(label_text(c)), s, e)) : t_asc(e, c); }
static Param *mkparam(const char *n, Ty *c) { Param *p = NEW(Param); p->name = n; p->ty = c; return p; }
/* the text of the tokens from a up to b, as it is printed in a set-builder that is given by a guard */
static char *source_text(L *a, L *b) {
  Buf *out = bnew();
  int tight = 1, after_op = 1;                /* tight: no blank in front of the next token */
  for (L *l = a; l && l != b; l = l->t) {
    HTok *t = (HTok *)l->h;
    int op = t->kind == H_OP;
    const char *w = t->kind == H_CHR ? pp_term(t_chr(t->c)) : t->s;
    if (t->kind == H_STR) { Buf *q = bnew(); baddc(q, '"'); for (int i = 0; i < t->n; i++) badd(q, char_text('"', t->cs[i])); baddc(q, '"'); w = bstr(q); }
    int call = op && !strcmp(w, "(") && !after_op;
    int closes = op && (!strcmp(w, ")") || !strcmp(w, "]") || !strcmp(w, "}") || !strcmp(w, ",") || !strcmp(w, "^"));
    if (!(tight || call || closes)) baddc(out, ' ');
    badd(out, w);
    static const char *opens[] = { "(", "[", "{", "^", "?", "!", "!?" };
    tight = 0;
    for (int i = 0; i < 7 && op; i++) if (!strcmp(opens[i], w)) tight = 1;
    after_op = op;
  }
  return bstr(out);
}
/* a set in the place of a class */
static Ty *set_label(Hum *h, L *ts, L *scope, L **rest) {
  L *r; Term *s = atom(h, ts, scope, &r);
  *rest = r;
  return label_class(source_text(ts, r), s);
}
static L *call_args(Hum *h, L *ts, L *scope, L **rest) {
  L *out = NULL, *r = ts;
  for (;;) {
    L *r1; Term *a = hum_expr(h, r, 0, scope, &r1);
    out = cons(a, out);
    if (!r1) oob();
    HTok *x = (HTok *)r1->h;
    if (is_op(x, ",")) r = r1->t;
    else if (is_op(x, ")")) { *rest = r1->t; return lrev(out); }
    else parse_err("missing ) in call");
  }
}
/* expressions separated by commas */
static L *hum_items(Hum *h, L *r, L *scope, L **rest) {
  L *items = NULL;
  for (;;) {
    L *rr; Term *a = hum_expr(h, r, 0, scope, &rr);
    items = cons(a, items);
    if (rr && is_op((HTok *)rr->h, ",")) r = rr->t; else { *rest = rr; return lrev(items); }
  }
}
static Term *hum_list(L *items) {
  Term *e = t_var("hum:nil");
  for (L *a = lrev(items); a; a = a->t) e = app_s("hum:cons", l2(a->h, e));
  return e;
}
/* { x in D | φ }, the x of D at which the statement φ is true, is  [{(sym "x") in D}] setb(x, φ);  { a, b, … }  is  enum([a, b, …]);
   { a |-> b, … }  is  mapping([a |-> b, …]) */
/* the scope is the list of the names that a term is read under, the innermost first.  A name that a declaration or a set-builder makes a symbol, not a
   value, is in it as ?x in front of x.  Where x has a value,  x |-> e  is an entry of a mapping with the key x, not a function */
static L *with_symbol(L *scope, const char *x) { return cons(scat("?", x), cons((void *)x, scope)); }
static int has_value(L *scope, const char *x) {
  for (; scope; scope = scope->t) {
    const char *n = (const char *)scope->h;
    if (!strcmp(n, x)) return 1;
    if (*n == '?' && !strcmp(n + 1, x)) return 0;
  }
  return 0;
}
static Term *braces(Hum *h, L *ts, L *scope, L **rest) {
  L *r; Term *set;
  if (ts && ((HTok *)ts->h)->kind == H_ID && id_at(ts->t, "in")) {
    const char *x = ((HTok *)ts->h)->s;
    Ty *c = class_in(h, ts->t->t, scope, &r);
    if (!op_at(r, "|")) parse_err(xfmt("write  { %s in <Class> | statement }  for a set,  [{(sym \"%s\") in <Class>}] statement  for an embedded declaration", x, x));
    L *from = r->t;
    Term *body = hum_expr(h, from, 0, with_symbol(scope, x), &r);
    set = t_embed(l1(mkparam(x, c)), app_s("hum:setb", l3(t_var(x), body, t_str(source_text(from, r)))));
  } else {
    L *items = NULL;
    r = ts;
    if (r && !op_at(r, "}")) items = hum_items(h, ts, scope, &r);
    int maplets = 0;
    for (L *a = items; a; a = a->t) { Term *t = (Term *)a->h; maplets += t->tag == T_APP && t->f->tag == T_VAR && !strcmp(t->f->s, "hum:maplet"); }
    if (op_at(r, "}") && maplets && maplets < llen(items)) parse_err("a mapping lists maplets  a |-> b  only, a set lists elements only");
    set = app_s(maplets ? "hum:mapping" : "hum:enum", l1(hum_list(items)));
  }
  if (!op_at(r, "}")) parse_err("missing } in a set");
  *rest = r->t;
  return set;
}
/* forall x in S within b . φ,  exists x in S . φ : the quantifiers over a set, a list or a class, with a binder (docs/spec §16.4); ts starts at x */
static Term *quantifier(Hum *h, const char *q, L *ts, L *scope, L **rest) {
  const char *x = ((HTok *)ts->h)->s;
  L *r; Term *within = NULL;
  Ty *c = class_in(h, ts->t->t, scope, &r);
  Term *set = label_set(c);
  if (id_at(r, "within")) within = hum_expr(h, r->t, 0, scope, &r);
  if (!op_at(r, ".")) parse_err(xfmt("write  %s %s in <set or class> . statement", q, x));
  Term *body = hum_expr(h, r->t, 0, cons((void *)x, scope), rest);
  if (set) c = NULL; else set = t_asc(t_var("everyᴷ"), ty_k("Dset", l1(c)));
  return app_s(scat("hum:", q), cons(t_lam(l1(mkparam(x, c)), body), cons(set, within ? l1(within) : NULL)));
}
static Term *atom(Hum *h, L *ts, L *scope, L **rest) {
  if (!ts) oob();
  HTok *t = (HTok *)ts->h;
  switch (t->kind) {
    case H_NUM: *rest = ts->t; return number(t->s);
    case H_STR: *rest = ts->t; return text_term(t->cs, t->n, "hum:nil", "hum:cons");
    case H_CHR: *rest = ts->t; return t_chr(t->c);
    case H_OP:
      if (!strcmp(t->s, "[")) {
        L *r0 = ts->t, *items = NULL, *r1;
        if (r0 && is_op((HTok *)r0->h, "]")) r1 = r0;
        else items = hum_items(h, r0, scope, &r1);
        if (!r1) oob();
        if (is_op((HTok *)r1->h, "]")) { *rest = r1->t; return hum_list(items); }
        parse_err("missing ] in list");
      }
      if (!strcmp(t->s, "{")) return braces(h, ts->t, scope, rest);
      if (!strcmp(t->s, "(")) {
        L *r1; Term *e = hum_expr(h, ts->t, 0, scope, &r1);
        if (!r1) oob();
        HTok *x = (HTok *)r1->h;
        if (is_op(x, ")")) { *rest = r1->t; return e; }
        parse_err("missing )");
      }
      parse_err(scat("unexpected ", show_htok(t)));
    default: {   /* H_ID */
      const char *name = t->s;
      L *r = ts->t;
      int starts_paren = r && is_op((HTok *)r->h, "(");
      if (!lmem_str(name, scope) && !starts_paren) {
        Entry *lit = doc2_find(h->doc, name, LITERAL_ROLE);
        if (lit) { *rest = r; return t_num((const char *)lit->rhs->h); }
      }
      Term *hd = (lmem_str(name, scope) || !doc2_find(h->doc, name, VALUE_ROLE)) ? t_var(name) : t_var(scat("hum:", name));
      if (r && ((HTok *)r->h)->kind == H_STR) { *rest = r->t; return t_app(hd, l1(t_str(((HTok *)r->h)->s))); }   /* sym "x", unknown "x" */
      if (r && is_op((HTok *)r->h, "(")) {
        if (r->t && is_op((HTok *)r->t->h, ")")) { *rest = r->t->t; return t_app(hd, NULL); }
        L *r2; L *args = call_args(h, r->t, scope, &r2);
        *rest = r2;
        return t_app(hd, args);
      }
      *rest = r;
      return hd;
    }
  }
}
/* [{(sym "x") in D, sym "y", …}] φ: a binder in front of a statement, as far to the right as a λ reaches.  Its operand is a syntactic list of
   names, each the expression of an independent declaration; a name without a class has the universal domain Code. */
static const char *embed_name(L **ts) {
  L *r = *ts;
  if (!(r && is_id_s((HTok *)r->h, "sym") && r->t && ((HTok *)r->t->h)->kind == H_STR)) parse_err("an embedded declaration lists names: [{(sym \"x\") in D, sym \"y\"}] statement");
  *ts = r->t->t;
  return ((HTok *)r->t->h)->s;
}
static Term *embedded(Hum *h, L *ts, L *scope, L **rest) {
  L *names = NULL, *r = ts;
  for (;;) {
    Param *p = NEW(Param);
    if (r && is_op((HTok *)r->h, "(")) {
      r = r->t;
      p->name = embed_name(&r);
      if (!(r && is_op((HTok *)r->h, ")") && r->t && is_id_s((HTok *)r->t->h, "in"))) parse_err(xfmt("write  (sym \"%s\") in <Class>  in an embedded declaration", p->name));
      L *r2; p->ty = class_in(h, r->t->t, scope, &r2); r = r2;
    } else { p->name = embed_name(&r); p->ty = kk("Code"); }
    names = cons(p, names);
    if (r && is_op((HTok *)r->h, ",")) r = r->t; else break;
  }
  if (!(r && is_op((HTok *)r->h, "}") && r->t && is_op((HTok *)r->t->h, "]"))) parse_err("missing }] in an embedded declaration");
  r = r->t->t;
  if (!r) parse_err("an embedded declaration stands in front of a statement");
  for (L *p = names; p; p = p->t) scope = with_symbol(scope, ((Param *)p->h)->name);
  return t_embed(lrev(names), hum_expr(h, r, 0, scope, rest));
}
static Term *hum_expr(Hum *h, L *ts, int minprec, L *scope, L **rest) {
  if (!ts) oob();
  if (is_op((HTok *)ts->h, "[") && ts->t && is_op((HTok *)ts->t->h, "{")) {     /* a declaration when a name  sym "x"  follows, else a list of sets */
    L *n = ts->t->t;
    if (n && is_op((HTok *)n->h, "(")) n = n->t;
    if (n && is_id_s((HTok *)n->h, "sym") && n->t && ((HTok *)n->t->h)->kind == H_STR) return embedded(h, ts->t->t, scope, rest);
  }
  HTok *t0 = (HTok *)ts->h;
  if ((is_id_s(t0, "forall") || is_id_s(t0, "exists")) && ts->t && ((HTok *)ts->t->h)->kind == H_ID && id_at(ts->t->t, "in") && !lmem_str(t0->s, scope))
    return quantifier(h, t0->s, ts->t, scope, rest);
  /* lambda:  x in Class |-> body */
  if (t0->kind == H_ID && id_at(ts->t, "in")) {
    L *r1; Ty *c = class_in(h, ts->t->t, scope, &r1);
    if (op_at(r1, "|->")) {
      if (has_value(scope, t0->s))             /* the name has a value here, so this is a key expression, not a binder */
        return app_s("hum:maplet", l2(labelled(c, t_var(t0->s)), hum_expr(h, r1->t, 0, scope, rest)));
      return t_lam(l1(mkparam(t0->s, c)), hum_expr(h, r1->t, 0, cons((void *)t0->s, scope), rest));
    }
  }
  const char *key = op_key(t0);
  Term *left; L *r;
  if (key && hget(h->prefix, key) && !(t0->kind == H_ID && lmem_str(key, scope))) {
    Entry *pe = (Entry *)hget(h->prefix, key);
    L *r1; Term *arg = hum_expr(h, ts->t, pe->has_prec ? pe->prec : 0, scope, &r1);
    left = app_s(scat("hum:prefix ", key), l1(arg)); r = r1;
  } else left = atom(h, ts, scope, &r);
  for (;;) {
    const char *op = r ? op_key((HTok *)r->h) : NULL;
    Entry *ie = op ? (Entry *)hget(h->infix, op) : NULL;
    int prec = ie ? (ie->has_prec ? ie->prec : 0) : 0;
    if (ie) {
      if (prec < minprec) { *rest = r; return left; }
      L *r1; Term *right = hum_expr(h, r->t, strcmp(ie->role, "infixr") ? prec + 1 : prec, scope, &r1);
      left = app_s(scat("hum:", op), l2(left, right));
      r = r1;
    } else if (minprec == 0 && id_at(r, "in")) {      /* e in C, e in S: an ascription, below every operator */
      left = labelled(class_in(h, r->t, scope, &r), left);
    } else if (minprec == 0 && op_at(r, "|->")) return app_s("hum:maplet", l2(left, hum_expr(h, r->t, 0, scope, rest)));
    else { *rest = r; return left; }
  }
}
Term *hum_expr_top(Hum *h, L *ts, L *scope, L **rest) { return hum_expr(h, ts, 0, scope, rest); }

/* statements */
const char *spec_name(Hum *h, const char *name) {
  Entry *e = doc2_find(h->doc, name, VALUE_ROLE);
  if (e && llen(e->rhs) == 1 && !all_bin_chars((const char *)e->rhs->h)) return (const char *)e->rhs->h;
  return name;
}
Term *type_to_term(Ty *t) {
  if (t->tag == TY_V) return t_var(t->name);
  if (t->tag == TY_F) return t_var("⊥");
  if (!t->args) return t_var(t->name);
  L *a = NULL;
  for (L *x = t->args; x; x = x->t) a = cons(type_to_term((Ty *)x->h), a);
  return t_app(t_var(t->name), lrev(a));
}
/* ---- the declaration of a class: shorthand for a declaration of the class, its record, and the functions between it and what it is made of */
static const char *new_class(Hum *h, L *ts) {
  HTok *t = (HTok *)ts->h;
  if (t->kind == H_ID && !doc2_find(h->doc, t->s, CLASS_ROLE) && !hhas(h->classes, t->s)) return t->s;
  parse_err(xfmt("name occupied: %s is already a class", tok_text(t)));
}
static const char *class_vars[] = { "α", "β", "γ" };
/* the parameters (a, b, …) of a class, renamed to the class variables: the tokens after them, and their number */
static L *class_params(L *r, int *count) {
  static const char *names[] = { "alpha", "beta", "gamma" };
  Hash *m = hnew();
  if (op_at(r, "(")) {
    r = r->t;
    for (;;) {
      if (!r || !r->t || ((HTok *)r->h)->kind != H_ID || !(op_at(r->t, ",") || op_at(r->t, ")")) || m->n == 3 || hhas(m, ((HTok *)r->h)->s))
        parse_err("the parameters of a class are up to three different names:  data Bin(a) = Leaf | Node(Bin(a), a, Bin(a))");
      hset(m, ((HTok *)r->h)->s, (void *)names[m->n]);
      int last = op_at(r->t, ")");
      r = r->t->t;
      if (last) break;
    }
  }
  *count = m->n;
  L *out = NULL;
  for (; r; r = r->t) { HTok *t = (HTok *)r->h; const char *v = t->kind == H_ID ? (const char *)hget(m, t->s) : NULL; out = cons(v ? mkh(H_ID, v, 0) : t, out); }
  return lrev(out);
}
static Ty *arrows(L *ps, Ty *r) { for (L *p = lrev(ps); p; p = p->t) r = ty_k("→", l2(p->h, r)); return r; }
static Term *list_term(L *xs) { Term *e = t_var("⊘"); for (L *x = lrev(xs); x; x = x->t) e = app_s("∷", l2(x->h, e)); return e; }
static const char *record_name(const char *c) { return xfmt("𝔎‹%s›", c); }
static Term *num_term(int k) { return t_num(int_numeral_text(k)); }
static Term *rec_term(Ty *c) { return t_asc(t_var("𝔎"), c); }
static Ty *rec_class(Ty *c) { return ty_k("𝔎", l1(c)); }
static L *repeat(void *x, int n) { L *l = NULL; while (n-- > 0) l = cons(x, l); return l; }
/* does a class of the group occur in c? */
static int inside(Hash *group, Ty *c) {
  if (c->tag != TY_K) return 0;
  if (hhas(group, c->name)) return 1;
  for (L *a = c->args; a; a = a->t) if (inside(group, (Ty *)a->h)) return 1;
  return 0;
}
static int own_class(Hash *group, Ty *c) {
  if (c->tag != TY_K || !hhas(group, c->name)) return 0;
  for (L *a = c->args; a; a = a->t) if (inside(group, (Ty *)a->h)) return 0;
  return 1;
}
typedef struct Con { const char *name; L *fields; } Con;
typedef struct Data { const char *name; Ty *cls; L *ps, *vs, *cons; } Data;      /* ps: the classes of its records; vs: its variables; cons: Con* */
/* data T(a, …) = K₀(A, …) | K₁(…) | …  and further declarations after  and */
static L *data_statement(Hum *h, L *ts) {
  L *parts = NULL, *cur = NULL, *datas = NULL;
  for (L *l = ts; l; l = l->t) if (is_id_s((HTok *)l->h, "and")) { parts = cons(lrev(cur), parts); cur = NULL; } else cur = cons(l->h, cur);
  parts = lrev(cons(lrev(cur), parts));
  Hash *group = hnew();
  for (L *p = parts; p; p = p->t) { if (!p->h) parse_err("data <Class> = <constructor> | …"); hset(group, new_class(h, (L *)p->h), group); }
  for (int i = 0; i < group->n; i++) hset(h->classes, group->keys[i], h);
  for (L *p = parts; p; p = p->t) {
    Data *d = NEW(Data);
    int k;
    L *r = class_params(((L *)p->h)->t, &k), *cs = NULL;
    Hash *seen = hnew();
    d->name = ((HTok *)((L *)p->h)->h)->s;
    if (!op_at(r, "=")) parse_err(xfmt("missing = in the declaration of the class %s", d->name));
    for (int i = k - 1; i >= 0; i--) { d->vs = cons(ty_v(class_vars[i]), d->vs); d->ps = cons(rec_class((Ty *)d->vs->h), d->ps); }
    d->cls = ty_k(d->name, d->vs);
    r = r->t;
    for (;;) {
      if (!r || ((HTok *)r->h)->kind != H_ID) parse_err(xfmt("a constructor of %s is a name", d->name));
      Con *c = NEW(Con);
      const char *kn = ((HTok *)r->h)->s;
      r = r->t;
      if (hhas(seen, spec_name(h, kn))) parse_err(xfmt("name occupied: the constructor %s is declared twice", kn));
      if (op_at(r, "(")) c->fields = class_args(h, d->name, r->t, &r);
      for (L *f = c->fields; f; f = f->t) {
        Ty *x = (Ty *)f->h;
        if (!(own_class(group, x) || !inside(group, x) || (x->tag == TY_K && (!strcmp(x->name, "𝔏") || !strcmp(x->name, "Set")) && llen(x->args) == 1 && own_class(group, (Ty *)x->args->h))))
          parse_err(xfmt("%s: a field of %s is the class itself, a List or a Set of it, or a class that does not mention it: a deeper use goes through a class of its own", d->name, kn));
      }
      c->name = spec_name(h, kn);
      hset(seen, c->name, seen);
      cs = cons(c, cs);
      if (!r) break;
      if (!op_at(r, "|")) parse_err(scat("unexpected ", show_htok((HTok *)r->h)));
      r = r->t;
    }
    d->cons = lrev(cs);
    datas = cons(d, datas);
  }
  datas = lrev(datas);
  Hash *full = hnew();                       /* inhabited: some constructor needs only values of inhabited classes */
  for (int more = 1; more;) {
    more = 0;
    for (L *x = datas; x; x = x->t) {
      Data *d = (Data *)x->h;
      if (hhas(full, d->name)) continue;
      for (L *c = d->cons; c; c = c->t) {
        int all = 1;
        for (L *f = ((Con *)c->h)->fields; f; f = f->t) { Ty *t = (Ty *)f->h; if (t->tag == TY_K && hhas(group, t->name) && !hhas(full, t->name)) all = 0; }
        if (all) { hset(full, d->name, full); more = 1; break; }
      }
    }
  }
  for (L *x = datas; x; x = x->t) if (!hhas(full, ((Data *)x->h)->name))
    parse_err(xfmt("the class %s has no value: every constructor needs a value of the class itself", ((Data *)x->h)->name));
  L *out = NULL, *leaves = NULL;
#define ADD(s) (out = cons(s, out))
  for (L *x = datas; x; x = x->t) { Data *d = (Data *)x->h; ADD(s_decl(d->name, arrows(repeat(kk("𝒦"), llen(d->ps)), kk("𝒦")))); }
  for (L *x = datas; x; x = x->t) {
    Data *d = (Data *)x->h;
    ADD(s_decl(record_name(d->name), arrows(d->ps, rec_class(d->cls))));
    ADD(s_fact(app_s("⊩", l1(t_var(record_name(d->name))))));
    for (L *c = d->cons; c; c = c->t) for (L *f = ((Con *)c->h)->fields; f; f = f->t) if (!inside(group, (Ty *)f->h)) leaves = cons(app_s("fdᴷ", l1(rec_term((Ty *)f->h))), leaves);
  }
  Term *leaf_list = list_term(lrev(leaves));
  for (L *x = datas; x; x = x->t) {
    Data *d = (Data *)x->h;
    L *names = NULL, *cs = NULL;
    for (L *v = d->vs; v; v = v->t) names = cons(app_s("nmᴷ", l1(rec_term((Ty *)v->h))), names);
    for (L *c = d->cons; c; c = c->t) {
      L *fs = NULL;
      for (L *f = ((Con *)c->h)->fields; f; f = f->t) fs = cons(app_s("fdᴷ", l1(rec_term((Ty *)f->h))), fs);
      cs = cons(app_s("⊗", l2(t_str(((Con *)c->h)->name), list_term(lrev(fs)))), cs);
    }
    ADD(s_def(record_name(d->name), NULL, app_s("dataᴷ", l3(app_s("nmᴰ′", l2(t_str(d->name), list_term(lrev(names)))), leaf_list, list_term(lrev(cs))))));
    int many = llen(d->cons) > 1, i = 0;
    for (L *cl = d->cons; cl; cl = cl->t, i++) {
      Con *c = (Con *)cl->h;
      L *xs = NULL, *codes = NULL;
      int j = 0;
      for (L *f = c->fields; f; f = f->t) { char *v = xfmt("x%d", ++j); xs = cons(v, xs); codes = cons(app_s("enᴷ", l1(t_var(v))), codes); }
      ADD(s_decl(c->name, arrows(lappend(d->ps, c->fields), d->cls)));
      ADD(s_def(c->name, lrev(xs), app_s(many ? "knᴰ" : "roᴰ", l2(num_term(i), list_term(lrev(codes))))));
      if (many) {
        const char *is = scat("is_", c->name);
        ADD(s_decl(is, arrows(l1(d->cls), kk("𝔹"))));
        ADD(s_def(is, l1("x"), app_s("isᴰ", l2(num_term(i), t_var("x")))));
      }
      j = 0;
      for (L *f = c->fields; f; f = f->t, j++) {
        const char *part = xfmt("%s_%d", c->name, j + 1);
        L *as = l2(num_term(j), t_var("x"));
        ADD(s_decl(part, arrows(lappend(d->ps, l1(d->cls)), (Ty *)f->h)));
        ADD(s_def(part, l1("x"), app_s(many ? "pjᴰ" : "prᴰ", cons(rec_term((Ty *)f->h), many ? cons(num_term(i), as) : as))));
      }
    }
  }
  return lrev(out);
}
/* class C from D := r: the values of D with the representation r */
static L *class_statement(Hum *h, L *ts) {
  if (!ts) parse_err("class <Class> from <Class> := <record>");
  const char *name = new_class(h, ts);
  int k;
  L *r = class_params(ts->t, &k), *out = NULL;
  if (!id_at(r, "from")) parse_err(xfmt("a class is made from another one:  class %s from <Class> := <record>", name));
  Ty *base = class_expr(h, r->t, &r);
  if (!op_at(r, ":=")) parse_err("missing :=");
  hset(h->classes, name, h);
  Term *body = hum_expr(h, r->t, 0, NULL, &r);
  if (r) parse_err(scat("unexpected ", show_htok((HTok *)r->h)));
  L *vs = NULL, *ps = NULL, *names = NULL;
  for (int i = k - 1; i >= 0; i--) { Ty *v = ty_v(class_vars[i]); vs = cons(v, vs); ps = cons(rec_class(v), ps); names = cons(app_s("nmᴷ", l1(rec_term(v))), names); }
  Ty *cls = ty_k(name, vs);
  const char *rec = record_name(name), *own = xfmt("ℭ‹%s›", name), *to = scat("to_", name), *from = scat("from_", name);
  Term *label = app_s("nmᴰ′", l2(t_str(name), list_term(names)));
  Term *made = k ? t_asc(t_var(own), rec_class(base)) : t_var(own);      /* the class says which record is meant, when the declaration has parameters */
  ADD(s_decl(name, arrows(repeat(kk("𝒦"), k), kk("𝒦"))));
  ADD(s_decl(own, arrows(ps, rec_class(base)))); ADD(s_def(own, NULL, body));
  ADD(s_decl(rec, arrows(ps, rec_class(cls)))); ADD(s_fact(app_s("⊩", l1(t_var(rec)))));
  ADD(s_def(rec, NULL, app_s("rnᴰ", l3(t_str(name), label, made))));
  ADD(s_decl(to, arrows(lappend(ps, l1(base)), cls))); ADD(s_def(to, l1("x"), app_s("toᴰ", l3(label, made, t_var("x")))));
  ADD(s_decl(from, arrows(lappend(ps, l1(cls)), base))); ADD(s_def(from, l1("x"), app_s("asᴰ", l1(t_var("x")))));
#undef ADD
  return lrev(out);
}
static L *hum_statement(Hum *h, const char *line) {
  L *ts = lex_hum(line);
  if (ts && ts->t && ((HTok *)ts->t->h)->kind == H_ID && !id_at(ts->t, "in")) {
    if (id_at(ts, "data")) return data_statement(h, ts->t);
    if (id_at(ts, "class")) return class_statement(h, ts->t);
  }
  int k = -1, i = 0;
  for (L *l = ts; l; l = l->t, i++) if (is_id_s((HTok *)l->h, "subseteq")) { k = i; break; }
  if (k >= 0) {
    L *ra, *rb;
    Ty *a = class_expr(h, ltake(k, ts), &ra);
    Ty *b = class_expr(h, ldrop(k + 1, ts), &rb);
    if (ra || rb) parse_err("assertion failed");
    return l1(s_fact(app_s("⊆", l2(type_to_term(a), type_to_term(b)))));
  }
  if (ts && ((HTok *)ts->h)->kind == H_ID) {
    const char *name = ((HTok *)ts->h)->s;
    L *r0 = ts->t, *params = NULL, *r1 = r0;
    if (r0 && is_op((HTok *)r0->h, "(")) {
      L *r = r0->t;
      for (;;) {
        if (!r) oob();
        if (is_op((HTok *)r->h, ")")) { r1 = r->t; break; }
        params = cons((void *)tok_text((HTok *)r->h), params);
        r = r->t;
        if (r && is_op((HTok *)r->h, ",")) r = r->t;
      }
      params = lrev(params);
    }
    if (r1 && is_id_s((HTok *)r1->h, "in")) {
      L *r3; Ty *cls = class_expr(h, r1->t, &r3);
      if (!r3) {
        if (params) parse_err(xfmt("%s: a declaration without := takes no parameters", name));
        return l1(s_decl(spec_name(h, name), cls));
      }
      if (is_op((HTok *)r3->h, ":=")) {
        L *r5; Term *body = hum_expr(h, r3->t, 0, params, &r5);
        const char *sp = spec_name(h, name);
        if (r5) parse_err(scat("unexpected ", show_htok((HTok *)r5->h)));
        return l2(s_decl(sp, cls), s_def(sp, params, body));
      }
      parse_err("missing :=");
    }
    parse_err(xfmt("declare the class first:  %s in <Class> := …", name));
  }
  parse_err(xfmt("statement must start with a name: %s", py_repr(line)));
}
L *hum_statements(Hum *h, const char *text) {
  L *out = NULL;
  for (L *l = hum_logical_lines(text); l; l = l->t)
    for (L *s = hum_statement(h, (const char *)l->h); s; s = s->t) out = cons(s->h, out);
  return lrev(out);
}
