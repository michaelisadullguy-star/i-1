/* output.c -- printing values: the output side of the three notations, and the `main` entry point (counterpart of pymo/output.py).
   A value is printed as a NORMAL-FORM TERM in the chosen notation.  Nothing is computed on the host: the normal forms are computed IN THE LANGUAGE
   (⊜, showq / showc, decimals, the printer of the record of the class); the host walks the value as its declared class describes it, reads digit
   strings and turns code points into characters.  main is printed in one of four output notations (docs/spec Definition 7.9): text, the text
   itself, for a main of a class of texts; bin, the code of the value; spec and hum, the value as a normal-form term, and a newline. */
#include "cimo.h"

const char *MODES[] = { "bin", "spec", "hum", "text", NULL };
static const char *UNDETERMINED =
  "undetermined: this truth value is neither proved nor refuted — a statement that depends on its free parameters, or a relation on ℝ[i] that no rule decides (declare it Prop to print its simplest form instead of a Bool)";

static Machine *mach(Printer *pr) { return pr->p->machine; }
static Checker *chk(Printer *pr) { return pr->p->checker; }
static int is_hum(Printer *pr) { return !strcmp(pr->mode, "hum"); }
static char *esc(int q, const char *s) {
  int n; int *cs = decode(s, &n);
  Buf *b = bnew();
  for (int i = 0; i < n; i++) {
    int c = cs[i];
    if (c == '\\') badd(b, "\\\\");
    else if (c == '\n') badd(b, "\\n");
    else if (c == '\t') badd(b, "\\t");
    else if (c == q) { baddc(b, '\\'); baddcp(b, c); }
    else baddcp(b, c);
  }
  return bstr(b);
}
/* a list / string cell: a V_CONS or V_NIL value; ⍰ (an undetermined Boolean inside the text) is reported, never printed as text */
static Val *cell_of(Printer *pr, Th *v) {
  Val *c = m_cell_or_nil(mach(pr), v);
  if (c->tag != V_CONS && c->tag != V_NIL) print_err(UNDETERMINED);
  return c;
}
static int boolean_of(Printer *pr, Th *v) {
  Machine *m = mach(pr);
  Th *a[2] = { m_vt(m), m_vf(m) };
  Val *r = m_apply_whnf(m, v, a, 2);
  if (r->tag == V_T) return 1;
  if (r->tag == V_F) return 0;
  print_err(UNDETERMINED);
}
static Th *call(Printer *pr, const char *f, Th **args, int n) { return m_call_g(mach(pr), f, args, n); }
static int surrogate(int k) { return k >= 0xD800 && k <= 0xDFFF; }
/* a 𝕮 value -> code point */
static int char_of(Printer *pr, Th *v) {
  int k = machine_char(mach(pr), v);
  return k < 0 || k == NO_CHAR || surrogate(k) ? 0xFFFD : k;
}
/* a character of a text that is written as UTF-8: a surrogate has no encoding (docs/spec Definition 7.9) */
static void char_out(Printer *pr, Th *v, Writer write) {
  int k = machine_char(mach(pr), v);
  if (k == NO_CHAR) return;
  if (surrogate(k)) print_err(xfmt("the code point U+%04X is a surrogate: it has no UTF-8 encoding, so this text cannot be written", k));
  if (!k) { write("", 1); return; }
  char *t = cp_string(k < 0 ? 0xFFFD : k);
  write(t, (int)strlen(t));
}
/* a character inside a literal; a surrogate is written \u{D800} */
static char *char_lit(Printer *pr, int q, Th *v) {
  int k = machine_char(mach(pr), v);
  return k == '\t' ? "\\t" : char_text(q, k < 0 ? 0xFFFD : k);
}
static char *string_lit(Printer *pr, Th *v) {
  Buf *b = bnew();
  baddc(b, '"');
  for (Val *c = cell_of(pr, v); c->tag == V_CONS; c = cell_of(pr, c->b)) badd(b, char_lit(pr, '"', c->a));
  baddc(b, '"');
  return bstr(b);
}
/* a field of the record of a class (lib/class.imo: enᴷ, prᴷ, …) */
static Th *field(Printer *pr, const char *f, Ty *cls) {
  Handler h;
  Term *rec = NULL;
  if (TRY(h)) { rec = record_of(chk(pr), cls); ENDTRY(h); }
  else { if (cur_err.kind == E_CLASS) print_err(cur_err.msg); raise_err(cur_err.kind, cur_err.msg); }
  return machine_term(mach(pr), app_s(f, l1(rec)));
}
/* the code of a value (docs/spec Definition 7.9, mode bin); of a stream, the code of the element n */
static char *digits_str(Printer *pr, Th *v);
static char *code_of(Printer *pr, Th *v, Ty *raw) {
  Ty *cls = norm(chk(pr), raw);
  if (ty_is_k(cls, "𝔖")) return code_of(pr, m_stream_nth(mach(pr), v, pr->n), (Ty *)cls->args->h);
  return digits_str(pr, m_app(mach(pr), field(pr, "enᴷ", cls), &v, 1));
}
char *text_of(Printer *pr, Th *v) {
  Buf *b = bnew();
  Val *cell = cell_of(pr, v);
  while (cell->tag == V_CONS) { baddcp(b, char_of(pr, cell->a)); cell = cell_of(pr, cell->b); }
  return bstr(b);
}
static char *digits_str(Printer *pr, Th *v) { return numeral(m_to_list(mach(pr), v)); }
static int is_class(Printer *pr, Ty *cls, const char *name) { return leq(chk(pr), cls, kk(name)) && leq(chk(pr), kk(name), cls); }
static Term *strip_quotes(Term *t) {
  switch (t->tag) {
    case T_QUOTE: return strip_quotes(t->body);
    case T_APP: { L *a = NULL; for (L *x = t->args; x; x = x->t) a = cons(strip_quotes((Term *)x->h), a); return t_app(strip_quotes(t->f), lrev(a)); }
    case T_LAM: return t_lam(t->ps, strip_quotes(t->body));
    default: return t;
  }
}

/* ------------------------------------------------------------------ the Speller: the human spelling of the code of a statement */
enum { ND_N, ND_S, ND_A, ND_L, ND_V };
typedef struct Node { int tag; Th *a, *b; } Node;
typedef struct Piece { char *text; int prec; const char *kind; } Piece;
static const char *formula_args[] = { "∧", "∨", "¬", "⇒", "⇔", "∧Ω", "∨Ω", "¬Ω", "⇒Ω", "⇔Ω", "prop", "decide", "code_rd", NULL };
static const char *spell_transparent[] = { "⇡", "prop", "decide", "code_rd", NULL };
static int in_arr(const char *s, const char **a) { for (; *a; a++) if (!strcmp(s, *a)) return 1; return 0; }
static char *par(Piece p, int need, const char *avoid) {
  if (p.prec < need || (avoid && !strcmp(p.kind, avoid))) return xfmt("(%s)", p.text);
  return p.text;
}
static const char *no_statement = "undetermined: this verdict is neither proved nor refuted, and it has no simplest form that could be printed as a statement (declare it Verdict to print it)";
static Node node_of(Printer *pr, Th *v) {
  Machine *m = mach(pr);
  Handler h;
  Val *r = NULL;
  Node nd = { 0, NULL, NULL };
  if (TRY(h)) { r = m_apply_whnf(m, v, m_code_cbs(m), 5); ENDTRY(h); }
  else {
    if (cur_err.kind == E_DEMAND || cur_err.kind == E_PLACEHOLDER || cur_err.kind >= E_REFUSED) raise_err(cur_err.kind, cur_err.msg);
    print_err(no_statement);
  }
  switch (r->tag) {
    case V_CN: nd.tag = ND_N; nd.a = r->a; break;
    case V_CS: nd.tag = ND_S; nd.a = r->a; break;
    case V_CA: nd.tag = ND_A; nd.a = r->a; nd.b = r->b; break;
    case V_CL: nd.tag = ND_L; nd.a = r->a; break;
    case V_CV: nd.tag = ND_V; nd.a = r->a; break;
    default: print_err(no_statement);
  }
  return nd;
}
/* stands for the bound name of the i-th open set-builder in a text that is not finished */
static int hole_cp(int i) { return 0xE000 + i; }
/* is x one of the words of the text? */
static int has_word(const char *text, const char *x) {
  int n, *c = decode(text, &n);
  Buf *w = bnew();
  for (int i = 0; i <= n; i++) {
    int k = i < n ? c[i] : ' ';
    if ((k >= '0' && k <= '9') || (k >= 'A' && k <= 'Z') || (k >= 'a' && k <= 'z') || k == '_' || (k >= 0x80 && !(k >= 0xE000 && k < 0xE100))) baddcp(w, k);
    else { if (!strcmp(bstr(w), x)) return 1; w = bnew(); }
  }
  return 0;
}
/* the term with the symbol b for the symbol a, for the pairs (a, b) of m */
static Term *rename_term(L *m, Term *t) {
  switch (t->tag) {
    case T_VAR: for (; m; m = m->t) if (!strcmp((const char *)((L *)m->h)->h, t->s)) return t_var((const char *)((L *)m->h)->t->h); return t;
    case T_APP: { L *a = NULL; for (L *x = t->args; x; x = x->t) a = cons(rename_term(m, (Term *)x->h), a); return t_app(rename_term(m, t->f), lrev(a)); }
    case T_LAM: return t_lam(t->ps, rename_term(m, t->body));
    default: return t;
  }
}
static const char *symbol_name(Printer *pr, Th *c) {
  Digits ds = trim_digits(m_to_list(mach(pr), c));
  char *b = xfmt(".%s.", numeral(ds));
  const char *n = (const char *)hget(pr->p->doc1->b2s, b);
  if (!n) print_err(xfmt("a statement mentions the symbol code %s, which neither doc 1 nor this program names", b));
  return n;
}
/* reverse doc 2: the first entry that has the spec symbol on its right */
static Entry *rev_entry(Printer *pr, const char *spec) {
  for (L *l = pr->p->doc2->entries; l; l = l->t) {
    Entry *e = (Entry *)l->h;
    if ((!strcmp(e->role, "value") || !strcmp(e->role, "infixl") || !strcmp(e->role, "infixr") || !strcmp(e->role, "infix") || !strcmp(e->role, "prefix")) && lmem_str(spec, e->rhs)) return e;
  }
  return NULL;
}
/* the text of a symbol of the program: its name, or for x‹D› the name x — when the text is read again, a name that nothing else has */
static const char *own(Printer *pr, const char *name) {
  if (is_hum(pr)) return c_hum_name(chk(pr), name);
  const char *x = base_name(name);
  if (!strcmp(x, name)) return x;
  for (L *l = pr->aliases; l; l = l->t) if (!strcmp((const char *)((L *)l->h)->h, name)) return (const char *)((L *)l->h)->t->h;
  for (int k = llen(pr->aliases);; k++) {
    char *a = xfmt("%s_%d", x, k);
    int taken = hhas(chk(pr)->sigs, a);
    for (L *l = pr->aliases; l; l = l->t) if (!strcmp((const char *)((L *)l->h)->t->h, a)) taken = 1;
    if (taken) continue;
    pr->aliases = lappend(pr->aliases, l1(l2((void *)name, a)));
    return a;
  }
}
static Piece mkpiece(char *text, int prec, const char *kind) { Piece p = { text, prec, kind }; return p; }
static Piece number_piece(Printer *pr, Th *q) {
  Handler h;
  char *t = NULL;
  if (TRY(h)) { t = text_of(pr, call(pr, "showc", &q, 1)); ENDTRY(h); }
  else {
    if (cur_err.kind == E_EVAL) print_err("a statement holds a value that is not a number where a number is expected");
    raise_err(cur_err.kind, cur_err.msg);
  }
  int p = (contains_sub(t, " + ") || contains_sub(t, " - ")) ? 6 : (ends_with(t, "i") || strchr(t, '/')) ? 7 : starts_with(t, "-") ? 8 : 10;
  return mkpiece(t, p, "num");
}
static Piece go(Printer *pr, Th *v, int formula);
static L *list_loop(Printer *pr, Th *rest, L *acc) {
  Th *cur = rest;
  for (;;) {
    Node n = node_of(pr, cur);
    if (n.tag == ND_S) { if (!strcmp(symbol_name(pr, n.a), "⊘")) return acc; print_err("a list code that does not end in ⊘"); }
    if (n.tag != ND_A) print_err("a list code that does not end in ⊘");
    Node n2 = node_of(pr, n.a);
    if (n2.tag != ND_A) print_err("a list code that does not end in ⊘");
    Node n3 = node_of(pr, n2.a);
    if (n3.tag != ND_S || strcmp(symbol_name(pr, n3.a), "∷")) print_err("a list code that does not end in ⊘");
    acc = lappend(acc, l1(go(pr, n2.b, 0).text));
    cur = n.b;
  }
}
/* the human spelling of a class (reverse doc 2; the last name when there are several: \\CC, not \\R) */
static const char *hum_class(Printer *pr, Ty *c) {
  if (c->tag != TY_K) return show_type(c);
  const char *name = c->name;
  if (!c->args && is_static(name)) { Big *n = natural_of_numeral(name); if (n) return big_to_dec(n); }
  for (L *l = pr->p->doc2->entries; l; l = l->t) {
    Entry *e = (Entry *)l->h;
    if (!strcmp(e->role, "class") && llen(e->rhs) == 1 && !strcmp((const char *)e->rhs->h, c->name)) name = e->hum;
  }
  if (!c->args) return name;
  L *as = NULL;
  for (L *a = c->args; a; a = a->t) as = cons((void *)hum_class(pr, (Ty *)a->h), as);
  return xfmt("%s(%s)", name, sjoin(lrev(as), ", "));
}
/* { x in D | φ }: the bound name is x, or x_2, x_3, … (a name that nothing else in φ has) when φ mentions another x */
static char *builder(Printer *pr, Th *sym, Th *phi) {
  Node n = node_of(pr, sym), b = node_of(pr, phi);
  if (n.tag != ND_S || b.tag != ND_L) print_err("a set-builder without a symbol");
  const char *s = symbol_name(pr, n.a), *base = base_name(s), *x = base;
  L *around = pr->opened, *sg = sigs_of(chk(pr), s);
  Ty *d = sg ? (Ty *)sg->h : ty_f();
  pr->opened = lappend(around, l1((void *)s));
  const char *t = go(pr, b.a, 1).text;
  pr->opened = around;
  int len, *cps = decode(t, &len), i = 0;
  if (!is_hum(pr)) for (L *l = around; l; l = l->t, i++) if (!strcmp((const char *)l->h, s))
    for (int j = 0; j < len; j++) if (cps[j] == hole_cp(i))
      print_err(xfmt("a set-builder about %s mentions the %s of the one around it: it has no spec term", base, base));
  for (int k = 1; has_word(t, x); x = xfmt("%s_%d", base, k)) {
    k++;
    while (strpbrk(xfmt("%d", k), "01") || hhas(chk(pr)->sigs, xfmt("%s_%d", base, k))) k++;
  }
  pr->renamed = cons(l2((void *)binder_name(x, d), (void *)s), pr->renamed);
  Buf *out = bnew();
  for (int j = 0; j < len; j++) if (cps[j] == hole_cp(llen(around))) badd(out, x); else baddcp(out, cps[j]);
  return xfmt("{%s in %s | %s}", x, hum_class(pr, d), bstr(out));
}
static Th *literal(Printer *pr, Th *v) {
  Node n = node_of(pr, v);
  if (n.tag != ND_N) print_err("a literal of a statement without its class");
  return n.a;
}
/* a function x |-> e of the class c: the texts of its domain, of its variable and of its value; NULL when v is no λ or its class is not known */
static char *in_piece(char **f) { return xfmt("%s in %s |-> %s", f[1], f[0], f[2]); }
/* the node of a code; of a known value with its term, (known S t), the node of the term t */
static Node written_node(Printer *pr, Th *v) {
  Node n = node_of(pr, v);
  if (n.tag != ND_A) return n;
  Node f = node_of(pr, n.a);
  if (f.tag != ND_A) return n;
  Node g = node_of(pr, f.a);
  return g.tag == ND_S && !strcmp(symbol_name(pr, g.a), "known") ? node_of(pr, n.b) : n;
}
static char **function_text(Printer *pr, Th *v, Ty *c) {
  if (c) c = norm(chk(pr), c);
  if (!c || !ty_is_k(c, "→") || llen(c->args) != 2 || has_var((Ty *)c->args->h)) return NULL;
  Node n = written_node(pr, v);
  if (n.tag != ND_L) return NULL;
  Ty *r = norm(chk(pr), (Ty *)c->args->t->h);
  L *around = pr->opened;
  pr->opened = lappend(around, l1((void *)""));
  char **inner = function_text(pr, n.a, r);
  char *t = inner ? in_piece(inner) : go(pr, n.a, ty_eq(r, prop_ty) || ty_eq(r, bool_ty) || ty_is_k(r, "Verdict")).text;
  pr->opened = around;
  static const char *names[] = { "x", "y", "z", "u", "v", "w" };
  const char *x = NULL;
  for (int i = 0; i < 6 && !x; i++) if (!has_word(t, names[i]) && !hhas(chk(pr)->sigs, names[i])) x = names[i];
  for (int k = 2; !x; k++) {
    char *y = xfmt("x_%d", k);
    if (!strpbrk(y, "01") && !has_word(t, y) && !hhas(chk(pr)->sigs, y)) x = y;
  }
  int len, *cps = decode(t, &len);
  Buf *out = bnew();
  for (int j = 0; j < len; j++) if (cps[j] == hole_cp(llen(around))) badd(out, x); else baddcp(out, cps[j]);
  char **f = NEWN(char *, 3);
  f[0] = (char *)hum_class(pr, (Ty *)c->args->h); f[1] = (char *)x; f[2] = bstr(out);
  return f;
}
/* the set of a quantifier with a budget; NULL for a whole class */
static char *set_text(Printer *pr, Th *v) {
  Node n = written_node(pr, v);
  return n.tag == ND_S && !strcmp(symbol_name(pr, n.a), "everyᴷ") ? NULL : go(pr, v, 0).text;
}
static Piece app_piece(Printer *pr, const char *name, Th **args, int k, int formula) {
  if (!strcmp(name, "datum") && k == 2) {    /* a literal: the record of its class prints the value */
    Th *as[3];
    as[0] = literal(pr, args[0]); as[1] = machine_term(mach(pr), t_var("⊤")); as[2] = literal(pr, args[1]);
    return mkpiece(text_of(pr, call(pr, "pr_gd", as, 3)), 10, "atom");
  }
  if ((!strcmp(name, "known") || !strcmp(name, "named")) && k == 2) return go(pr, args[1], formula);
  L *classes = (L *)hget(chk(pr)->taken, name);
  if (is_free(chk(pr), name)) { Ty *r; ty_chain((Ty *)sigs_of(chk(pr), name)->h, &classes, &r); }
  if (!is_free(chk(pr), name)) name = base_name(name);      /* the name of a function at one class, h‹C›, is h; the records in front of its arguments are not written */
  int recs = records_of(chk(pr), name, k);
  args += recs; k -= recs;
  for (int i = 0; i < recs && classes; i++) classes = classes->t;
  if ((!strcmp(name, "⊤") || !strcmp(name, "⊥")) && k == 0) return mkpiece(!strcmp(name, "⊤") ? "true" : "false", 10, "atom");
  if (in_arr(name, spell_transparent) && k == 1) return go(pr, args[0], formula && strcmp(name, "⇡"));
  if (!strcmp(name, "⊘") && k == 0) return mkpiece("[]", 10, "atom");
  if (!strcmp(name, "∷") && k == 2) {
    char *first = go(pr, args[0], 0).text;
    L *items = list_loop(pr, args[1], l1(first));
    return mkpiece(xfmt("[%s]", sjoin(items, ", ")), 10, "atom");
  }
  if ((!strcmp(name, "∨") || !strcmp(name, "∨Ω")) && k == 2) {
    Piece a = go(pr, args[0], 1), b = go(pr, args[1], 1);
    return mkpiece(xfmt("%s or %s", par(a, 3, "and"), par(b, 2, "and")), 2, "or");
  }
  if ((!strcmp(name, "∧") || !strcmp(name, "∧Ω")) && k == 2) {
    Piece a = go(pr, args[0], 1), b = go(pr, args[1], 1);
    return mkpiece(xfmt("%s and %s", par(a, 4, NULL), par(b, 3, NULL)), 3, "and");
  }
  if ((!strcmp(name, "¬") || !strcmp(name, "¬Ω")) && k == 1) {
    Piece a = go(pr, args[0], 1);
    return mkpiece(xfmt("not %s", par(a, 4, NULL)), 4, "not");
  }
  if (is_quantify(name) && k == 2) {         /* {x in D | φ} -> forall x in D . φ */
    char *t = builder(pr, args[0], args[1]), *bar = strstr(t, " | ");
    return mkpiece(xfmt("%s%s . %s", !strcmp(name, "∀Ω") ? "forall " : "exists ", ssub(t, 1, (int)(bar - t) - 1), ssub(bar, 3, (int)strlen(bar) - 4)), 0, "quantifier");
  }
  if (!strcmp(name, "setb") && k == 2) return mkpiece(builder(pr, args[0], args[1]), 10, "atom");
  if (is_enum_op(name) && k == 1) {
    char *t = go(pr, args[0], 0).text;
    if (starts_with(t, "[")) return mkpiece(xfmt("{%s}", ssub(t, 1, (int)strlen(t) - 2)), 10, "atom");
  }
  int sub = in_arr(name, formula_args);
  Entry *entry = rev_entry(pr, name);
  const char *h = entry ? entry->hum : own(pr, name), *role = entry ? entry->role : "value";
  int prec = entry && entry->has_prec ? entry->prec : 0;
  if ((!strcmp(role, "infixl") || !strcmp(role, "infixr") || !strcmp(role, "infix")) && k == 2) {
    Piece a = go(pr, args[0], sub), b = go(pr, args[1], sub);
    int ln, rn;
    if (!strcmp(h, "^")) { ln = 10; rn = prec; }
    else if (!strcmp(role, "infixl")) { ln = prec; rn = (!strcmp(h, "+") || !strcmp(h, "*")) ? prec : prec + 1; }
    else if (!strcmp(role, "infixr")) { ln = prec + 1; rn = prec; }
    else { ln = prec + 1; rn = prec + 1; }
    const char *sep = (!strcmp(h, "*") || !strcmp(h, "/") || !strcmp(h, "^")) ? h : xfmt(" %s ", h);
    return mkpiece(xfmt("%s%s%s", par(a, ln, NULL), sep, par(b, rn, NULL)), prec, "op");
  }
  if (!strcmp(role, "prefix") && k == 1) {
    Piece a = go(pr, args[0], sub);
    char *x0 = par(a, prec, NULL);
    char *x = (!strcmp(h, "-") && starts_with(x0, "-")) ? xfmt("(%s)", a.text) : x0;
    int fa; { int n; int *cs = decode(h, &n); fa = n > 0 && ((cs[0] >= 'a' && cs[0] <= 'z') || (cs[0] >= 'A' && cs[0] <= 'Z') || cs[0] > 127); }
    return mkpiece(fa ? xfmt("%s %s", h, x) : xfmt("%s%s", h, x), prec, "op");
  }
  if (k == 0 && !strcmp(role, "value")) return mkpiece((char *)h, 10, "atom");
  if ((!strcmp(h, "forall") || !strcmp(h, "exists")) && (k == 2 || k == 3) && classes) {      /* a quantifier, without or with a budget */
    char **f = function_text(pr, args[0], (Ty *)classes->h);
    if (f) { char *d = set_text(pr, args[1]); return mkpiece(xfmt("%s %s in %s%s . %s", h, f[1], d ? d : f[0], k == 3 ? scat(" within ", go(pr, args[2], 0).text) : "", f[2]), 0, "quantifier"); }
  }
  if (strcmp(role, "value")) print_err(xfmt("%s applied to %d argument(s) has no human spelling", h, k));
  L *as = NULL;
  for (int i = 0; i < k; i++) {              /* a λ is written with the class of its variable */
    char **f = function_text(pr, args[i], classes ? (Ty *)classes->h : NULL);
    as = cons(f ? in_piece(f) : go(pr, args[i], sub).text, as);
    if (classes) classes = classes->t;
  }
  return mkpiece(xfmt("%s(%s)", h, sjoin(lrev(as), ", ")), 10, "atom");
}
static Piece go(Printer *pr, Th *v, int formula) {
  Node n = node_of(pr, v);
  if (n.tag == ND_N) {
    if (formula) {
      Machine *m = mach(pr);
      Th *a[2] = { m_vt(m), m_vf(m) };
      Val *r = m_apply_whnf(m, n.a, a, 2);
      if (r->tag == V_T) return mkpiece("true", 10, "atom");
      if (r->tag == V_F) return mkpiece("false", 10, "atom");
      print_err(UNDETERMINED);
    }
    return number_piece(pr, n.a);
  }
  if (n.tag == ND_S) return app_piece(pr, symbol_name(pr, n.a), NULL, 0, formula);
  if (n.tag == ND_A) {
    L *args = l1(n.b);   /* collected from the outside in: the last argument first */
    Node cur = node_of(pr, n.a);
    for (;;) {
      if (cur.tag == ND_A) { args = cons(cur.b, args); cur = node_of(pr, cur.a); }
      else if (cur.tag == ND_S) {
        const char *nm = symbol_name(pr, cur.a);
        int k = llen(args);
        Th **av = NEWN(Th *, k);
        int i = 0;
        for (L *l = args; l; l = l->t) av[i++] = (Th *)l->h;
        return app_piece(pr, nm, av, k, formula);
      } else print_err("a statement applies something that is not a symbol (a λ): it has no human spelling");
    }
  }
  int64_t k, im;
  if (n.tag == ND_V && val_digits_small(m_to_list(mach(pr), n.a), &k, &im) && k >= 1 && k <= llen(pr->opened)) {
    Buf *b = bnew();                         /* the name a set-builder binds: chosen by builder */
    baddcp(b, hole_cp(llen(pr->opened) - (int)k));
    return mkpiece(bstr(b), 10, "atom");
  }
  print_err("a statement contains a λ or a bound variable: it has no human spelling yet");
}
static char *spell(Printer *pr, Th *v) { return go(pr, v, 1).text; }

/* does the class c contain a class of definition sets? */
static int has_set(Ty *c) {
  if (c->tag != TY_K) return 0;
  if (!strcmp(c->name, "Dset") || !strcmp(c->name, "Sets")) return 1;
  for (L *a = c->args; a; a = a->t) if (has_set((Ty *)a->h)) return 1;
  return 0;
}
/* the spec term of a human statement, read in the program's context (free parameters declared): the checker chooses ≐ or ≐ᴿ, inserts ⇡ and prop, and
   marks statements — the marks are dropped, the term is what a reader of the output reads back */
static char *reread(Printer *pr, const char *text, Ty *want) {
  Checker *c = chk(pr);
  Handler h;
  Term *term = NULL;
  L *scope = NULL, *env = NULL;            /* the names of the symbols x‹D› in the text stand for these symbols */
  for (L *l = pr->aliases; l; l = l->t) {
    EnvEnt *e = NEW(EnvEnt); e->name = (const char *)((L *)l->h)->t->h; e->sym = (const char *)((L *)l->h)->h;
    scope = cons((void *)e->name, scope); env = cons(e, env);
  }
  if (TRY(h)) {
    L *ts = lex_hum(text), *rest;
    term = hum_expr_top(pr->p->hum, ts, scope, &rest);
    if (rest) parse_err(scat("unexpected ", show_htok((HTok *)rest->h)));
    ENDTRY(h);
  } else {
    if (cur_err.kind == E_PARSE) print_err(xfmt("the statement %s cannot be read in the human notation (%s)", py_repr(text), cur_err.msg));
    raise_err(cur_err.kind, cur_err.msg);
  }
  TyTerm r;
  Handler h2;
  char *emsg = NULL;
  volatile int ok = 0;
  if (TRY(h2)) { r = synthw(c, NULL, elaborate(c, env, term), want && has_set(want) ? want : NULL); ENDTRY(h2); ok = 1; }
  else { if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg); emsg = cur_err.msg; }
  if (!ok) print_err(xfmt("the statement %s does not read back in this program: %s", py_repr(text), emsg));
  Term *fitted = want ? fit(c, r.term, r.ty, want) : r.term;
  if (!fitted) print_err(xfmt("%s reads back as a %s, not as a %s", py_repr(text), show_type(r.ty), ty_eq(want, prop_ty) ? "statement" : show_type(want)));
  return pp_term(rename_term(pr->renamed, strip_quotes(fitted)));
}
static char *statement_text(Printer *pr, Th *v, Ty *cls) {
  pr->aliases = pr->opened = pr->renamed = NULL;
  char *text = spell(pr, v);
  if (cls && ty_eq(cls, prop_ty) && !strcmp(text, "undetermined")) print_err(no_statement);      /* the verdict `undetermined` is a value and not a statement */
  return is_hum(pr) ? text : reread(pr, text, cls);
}
/* the text of a value, or of a failure, with the statements in it: lib/struct.imo writes the code of each between two marks, U+E0F0 and U+E0F1 */
static const char *OPEN_MARK = "\xEE\x83\xB0", *CLOSE_MARK = "\xEE\x83\xB1";
static char *spelled(Printer *pr, char *text) {
  Buf *b = bnew();
  char *m;
  while ((m = strstr(text, OPEN_MARK))) {
    char *e = strstr(m, CLOSE_MARK);
    if (!e) break;
    badd(b, ssub(text, 0, (int)(m - text)));
    Th *code = machine_term(mach(pr), app_s("◀", l1(t_num(ssub(m, 3, (int)(e - m) - 3)))));
    badd(b, statement_text(pr, m_app(mach(pr), field(pr, "deᴷ", prop_ty), &code, 1), NULL));
    text = e + 3;
  }
  badd(b, text);
  return bstr(b);
}
static char *number_text(Printer *pr, Th *v, Ty *cls) {
  Machine *m = mach(pr);
  if (is_hum(pr)) return text_of(pr, call(pr, leq(chk(pr), cls, kk("ℚ")) ? "showq" : "showc", &v, 1));
  Th *canon = call(pr, "⊜", &v, 1), *z, *mm;
  m_to_pair(m, canon, &z, &mm);
  char *zt = digits_str(pr, z), *mt = digits_str(pr, mm);
  return !strcmp(mt, "1") ? zt : xfmt("(÷ %s %s)", zt, mt);
}
/* the normal-form term of v (of class cls) in spec or hum notation (bin is spelled from spec) */
static char *term_of(Printer *pr, Th *v, Ty *raw) {
  Checker *c = chk(pr);
  Machine *m = mach(pr);
  int hum = is_hum(pr);
  Ty *cls = norm(c, raw);
  if (cls->tag != TY_K) print_err(xfmt("cannot print a value whose class is not known (%s)", show_type(raw)));
  const char *hd = cls->name;
  L *args = cls->args;
  if (!strcmp(hd, "Rel")) return term_of(pr, v, (Ty *)args->h);      /* the same value, relative to the assumptions of a formal system */
  if (!strcmp(hd, CODED)) return statement_text(pr, v, ty_k("Cls", args));
  if (ty_eq(cls, prop_ty) || !strcmp(hd, "Cls")) return statement_text(pr, v, cls);      /* a set is the code of its set term */
  if (ty_is_k(cls, "Param")) {              /* a formal name prints as the identifier it spells (bin has only the term) */
    char *s = text_of(pr, v);
    return strcmp(pr->mode, "bin") ? s : xfmt("(sym \"%s\")", esc('"', s));
  }
  if (is_class(pr, raw, "𝕊") || (!strcmp(hd, "𝔏") && args && ty_eq(norm(c, (Ty *)args->h), kk("𝕮")))) return string_lit(pr, v);
  if (leq(c, raw, kk("𝕮"))) return xfmt("'%s'", char_lit(pr, '\'', v));
  if (leq(c, raw, num_ty) && !ty_is_k(cls, "Code")) return number_text(pr, v, raw);      /* (a raw code prints as itself, docs/spec Definition 6.5: its record below) */
  if (!strcmp(hd, "𝔹")) { int b = boolean_of(pr, v); return hum ? (b ? "true" : "false") : (b ? "⊤" : "⊥"); }
  if (!strcmp(hd, "𝔒")) {
    int k = m_to_ord(m, v);
    static const char *hn[] = { "less", "same", "greater" }, *sn[] = { "⋖", "≖", "⋗" };
    return (char *)(hum ? hn : sn)[k < 2 ? k : 2];
  }
  if (!strcmp(hd, "𝔏")) {
    Ty *el = (Ty *)args->h;
    cell_of(pr, v);
    if (ty_eq(norm(c, el), bool_ty) && !hum) return xfmt("(◀ %s)", digits_str(pr, v));
    L *items = NULL;
    Val *cell = cell_of(pr, v);
    while (cell->tag == V_CONS) { items = cons(term_of(pr, cell->a, el), items); cell = cell_of(pr, cell->b); }
    if (hum) return xfmt("[%s]", sjoin(lrev(items), ", "));
    char *out = "⊘";
    for (L *x = items; x; x = x->t) out = xfmt("(∷ %s %s)", (char *)x->h, out);
    return out;
  }
  if (!strcmp(hd, "𝔓")) {
    Th *a, *b;
    m_to_pair(m, v, &a, &b);
    char *x = term_of(pr, a, (Ty *)args->h), *y = term_of(pr, b, (Ty *)args->t->h);
    return hum ? xfmt("pair(%s, %s)", x, y) : xfmt("(⊗ %s %s)", x, y);
  }
  if (!strcmp(hd, "𝔗")) {
    Th *tag, *body;
    m_to_pair(m, v, &tag, &body);
    if (m_to_bool(m, tag)) {
      Th *a, *b;
      m_to_pair(m, body, &a, &b);
      char *x = term_of(pr, a, cls), *y = term_of(pr, b, cls);
      return hum ? xfmt("node(%s, %s)", x, y) : xfmt("(❁ %s %s)", x, y);
    }
    char *x = term_of(pr, body, (Ty *)args->h);
    return hum ? xfmt("leaf(%s)", x) : xfmt("(❀ %s)", x);
  }
  if (!strcmp(hd, "𝔖")) return term_of(pr, m_stream_nth(m, v, pr->n), (Ty *)args->h);
  if (!strcmp(hd, "→") || !strcmp(hd, "𝔄")) print_err(xfmt("a value of class %s has no normal form to print (it is a function)", show_type(raw)));
  int set = !hum && has_set(cls);            /* a set keeps the human text of its condition */
  Th *a[2] = { machine_global(m, hum || set ? "⊤" : "⊥"), v };
  char *text = spelled(pr, text_of(pr, m_app(m, field(pr, "prᴷ", cls), a, 2)));      /* every other class prints as its record says */
  if (!set) return text;
  pr->aliases = pr->opened = pr->renamed = NULL;
  return reread(pr, text, cls);
}
/* the language value of a small natural number, built from its digits (the reader's numeral expansion) */
static Th *lit(Printer *pr, int k) {
  Machine *m = mach(pr);
  Digits one = { 1, (unsigned char *)"\1" };
  Th *a[2] = { m_list_value(m, to_digits_i64(k, 0)), m_list_value(m, one) };
  return m_call_g(m, "⊗", a, 2);
}
/* the remark printed after a stream element (none in bin: the binary notation has no comments) */
static char *comment(Printer *pr, Th *v, Ty *cls0) {
  Checker *c = chk(pr);
  Machine *m = mach(pr);
  Ty *cls = norm(c, cls0);
  if (cls->tag == TY_K && !strcmp(cls->name, "𝔖") && llen(cls->args) == 1 && strcmp(pr->mode, "bin")) {
    Ty *el = (Ty *)cls->args->h;
    const char *mark = is_hum(pr) ? "--" : "⍝";
    char *approx = "";
    if (leq(c, el, num_ty)) {
      Th *x = m_stream_nth(m, v, pr->n);
      Th *re_v = call(pr, "ℜ", &x, 1);
      Th *a1[2] = { re_v, lit(pr, 12) };
      char *re = text_of(pr, call(pr, "decimals", a1, 2));
      Th *im = call(pr, "ℑ", &x, 1);
      Th *a2[2] = { im, lit(pr, 0) };
      Th *eq0 = call(pr, "≐", a2, 2);
      if (!m_to_bool(m, eq0)) {
        Th *a3[2] = { im, lit(pr, 12) };
        char *imt = text_of(pr, call(pr, "decimals", a3, 2));
        const char *stripped = imt; while (*stripped == '-') stripped++;
        approx = xfmt(", ≈ %s %s %s i", re, starts_with(imt, "-") ? "-" : "+", stripped);
      } else approx = xfmt(", ≈ %s", re);
    }
    return xfmt("   %s element %d of the stream%s", mark, pr->n, approx);
  }
  return "";
}
char *show_value(Printer *pr, Th *v, Ty *cls) {
  if (!strcmp(pr->mode, "bin")) return code_of(pr, v, cls);
  char *t = term_of(pr, v, cls);
  return scat(t, comment(pr, v, cls));
}

/* ------------------------------------------------------------------ main */
static const char *output_mode(Program *p, const char *override_, const char *name) {
  if (override_) return override_;
  if (p->out_mode) return p->out_mode;
  L *sg = sigs_of(p->checker, name);
  if (sg && is_text_class(p->checker, (Ty *)sg->h)) return "text";
  const char *m = (const char *)hget(p->notation_of, name);
  return m ? m : "spec";
}
static const char *run_main_inner(Program *p, const char *mode0, int n, Writer write) {
  Checker *c = p->checker;
  L *sg = sigs_of(c, "main");
  if (!sg) print_err("this program has no main:  define  main ∶ <class>  (spec),  main in <Class> := …  (hum)");
  Ty *cls = (Ty *)sg->h;
  const char *mode = output_mode(p, mode0, "main");
  int text = !strcmp(mode, "text"), one = leq(c, cls, kk("𝕮"));
  set_index(p, n >= 0 ? n : 10);
  if (text && !one && !leq(c, cls, kk("𝕊"))) print_err(xfmt("--out text prints a text; main is of class %s, which is not a class of texts", show_type(cls)));
  Th *v = program_val(p, "main");
  Printer pr = { p, mode, n >= 0 ? n : 10, NULL, NULL, NULL };
  if (text) {                                /* the text itself, as UTF-8; an infinite one prints as long as it lasts */
    if (one) char_out(&pr, v, write);
    else for (Val *cell = cell_of(&pr, v); cell->tag == V_CONS; cell = cell_of(&pr, cell->b)) char_out(&pr, cell->a, write);
    return mode;
  }
  char *t = scat(show_value(&pr, v, cls), "\n");
  write(t, (int)strlen(t));
  return mode;
}
/* evaluate `main` and write its output; returns the output notation used.  A free parameter whose value is demanded is
   reported (E_PRINT), as an undetermined truth value is; a placeholder ends the run (E_PLACEHOLDER). */
const char *run_main(Program *p, const char *mode0, int n, Writer write) {
  Handler h;
  const char *r = NULL;
  if (TRY(h)) { r = run_main_inner(p, mode0, n, write); ENDTRY(h); return r; }
  if (cur_err.kind == E_DEMAND) print_err(cur_err.msg);
  if (cur_err.kind == E_REFUSED && strstr(cur_err.msg, OPEN_MARK)) {      /* the reason mentions a statement */
    Printer pr = { 0 };
    pr.p = p; pr.mode = "hum"; pr.n = n >= 0 ? n : 10;
    raise_err(E_REFUSED, spelled(&pr, cur_err.msg));
  }
  raise_err(cur_err.kind, cur_err.msg);
}
