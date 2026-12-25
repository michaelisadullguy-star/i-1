/* classes.c -- the class checker of i-1 (counterpart of pymo/classes.py).
   The language has no types.  A class is a SET OF MATHEMATICS together with a representation of its elements by codes: the fields ℂ, ℝ, ℚ(i), ℚ, the
   rings ℤ[i] and ℤ, the naturals ℕ, and the sets that are built from them.  A declaration  x ∶ C  is the statement x ∈ C.  The checker proves the
   memberships that follow from the declarations; a membership in a set that is given by a condition is checked at the value (docs/foundation.md).
   Rules: every symbol must be DECLARED before it is defined or used; classes are terms; a symbol may carry several declarations (overloads);
   facts (⊆ A B) subclass, (≣ A B) class equation, (↪ f) coercion; lambda binders must be annotated; numerals get the smallest class containing
   their value; 'trusted' files (the prelude) have their signatures recorded but their bodies are NOT checked.  A class error is raised with
   class_err (E_CLASS); the exceptions of the host are the other kinds.
   Declarations of a program (docs/predicates.md §2; the rules are those of pymo/classes.py): every declaration has a definition;
   x ≔ (sym "x")  makes x a FREE PARAMETER,  x ≔ (unknown "x")  a placeholder; an embedded declaration and an ascribed name ((sym "x") in D)
   build the symbol σ(x, D), written x‹D›; the errors are  name mismatch  and  name occupied. */
#include "cimo.h"

const char *rel_r[] = { "≐ᴿ", "≠ᴿ", "≺ᴿ", "⩽ᴿ", "≻ᴿ", "⩾ᴿ", NULL };
static const char *conn_o[][2] = { { "∧Ω", "∧" }, { "∨Ω", "∨" }, { "¬Ω", "¬" }, { "⇒Ω", "⇒" }, { "⇔Ω", "⇔" } };
int is_conn_o(const char *n) { for (int i = 0; i < 5; i++) if (!strcmp(conn_o[i][0], n)) return 1; return 0; }
const char *conn_o_real(const char *n) { for (int i = 0; i < 5; i++) if (!strcmp(conn_o[i][0], n)) return conn_o[i][1]; return n; }
static int one_of(const char *n, const char **l) { for (; *l; l++) if (!strcmp(*l, n)) return 1; return 0; }
int is_enum_op(const char *n) { return !strcmp(n, "enum") || !strcmp(n, "enumᴿ"); }
int is_set_rel(const char *n) { static const char *rels[] = { "∈ᶜ", "≐ᶜ", "≠ᶜ", "⊆ᶜ", NULL }; return one_of(n, rels); }
int is_set_op(const char *n) {
  static const char *sets[] = { "setb", "enum", "enumᴿ", "∪ᶜ", "∩ᶜ", "∖ᶜ", "∁ᶜ", NULL };
  return one_of(n, sets) || is_set_rel(n);
}
int is_quantify(const char *n) { return !strcmp(n, "∀Ω") || !strcmp(n, "∃Ω"); }
/* the quantifiers of the reader and of the library: their λ takes its class from the set it ranges over */
static const char *quant[] = { "hum:forall", "hum:exists", "∀ₗ", "∃ₗ", "∀ⱽ", "∃ⱽ", "∀ₛ", "∃ₛ", "∀ᵦ", "∃ᵦ", "∀ₘ", "∃ₘ", NULL };
#define STATIC_KIND "𝒩"                  /* the kind of a static parameter of a class: a closed numeral, the 5 of Zmod(5) (docs/spec Definition 14.10) */
#define FREE_CLASS "𝟏"                   /* the class of the values whose class is forgotten */
/* the classes whose values have no literal in a statement: functions, sets that are given by programs, sequences, statements, values without a class */
static const char *no_literal[] = { "→", "𝔖", "𝔗", "Cls", "Dset", CODED, "Rel", "𝟏", "Any", "Stream", "LList", "Theorem", "Ω", "𝔔", "𝔎", "𝕽", "𝒩", NULL };
static const char *set_words[] = { "union", "inter", "setminus", "==", "/=", "<=", "<", NULL };      /* the operations and the relations of two sets */
static Ty *set_of(Ty *d) { return ty_k("Cls", l1(d)); }
static Ty *list_of(Ty *d) { return ty_k("𝔏", l1(d)); }
static int coercion_cost(const char *name) { return !strcmp(name, "decide") || !strcmp(name, "decideⱽ") || !strcmp(name, "truthⱽ") ? 2 : 1; }
static const struct { const char *name; int code; } domains[] = { { "𝔹", 7 }, { "ℕ", 6 }, { "ℤ", 5 }, { "ℚ", 3 }, { "ℤ[i]", 4 }, { "ℚ[i]", 2 }, { "ℝ", 1 }, { "ℝ[i]", 0 }, { NULL, 0 } };
Ty *prop_ty, *bool_ty, *num_ty;
#define ARROW "→"
enum { M_POS, M_NEG, M_EQ };
static int flip(int m) { return m == M_POS ? M_NEG : m == M_NEG ? M_POS : M_EQ; }

/* class variable -> class, small and persistent (a non-NULL pointer is a substitution; NULL is "no match") */
typedef struct SEnt { const char *name; Ty *ty; } SEnt;
typedef struct Subst { L *ents; } Subst;
static Ty *subst_get(Subst *s, const char *n) { for (L *l = s->ents; l; l = l->t) if (!strcmp(((SEnt *)l->h)->name, n)) return ((SEnt *)l->h)->ty; return NULL; }
static Subst *subst_insert(Subst *s, const char *n, Ty *t) {
  Subst *r = NEW(Subst);
  SEnt *e = NEW(SEnt); e->name = n; e->ty = t;
  int found = 0;
  for (L *l = s->ents; l; l = l->t) if (!strcmp(((SEnt *)l->h)->name, n)) found = 1;
  if (!found) { r->ents = lappend(s->ents, l1(e)); return r; }
  L *out = NULL;
  for (L *l = s->ents; l; l = l->t) out = cons(!strcmp(((SEnt *)l->h)->name, n) ? e : l->h, out);
  r->ents = lrev(out);
  return r;
}
static Subst *subst_empty(void) { return NEW(Subst); }

void ty_chain(Ty *t, L **ps, Ty **r) {
  L *acc = NULL;
  while (t->tag == TY_K && !strcmp(t->name, ARROW) && llen(t->args) == 2) { acc = cons(t->args->h, acc); t = (Ty *)t->args->t->h; }
  *ps = lrev(acc); *r = t;
}
static Ty *mk_chain(L *ps, Ty *r) {
  L *rev = lrev(ps);
  for (; rev; rev = rev->t) r = ty_k(ARROW, l2(rev->h, r));
  return r;
}
static int flex_eq(Ty *x, Ty *y) {
  if (ty_eq(x, y) || x->tag == TY_F || y->tag == TY_F) return 1;
  if (x->tag == TY_K && y->tag == TY_K) {
    if (strcmp(x->name, y->name) || llen(x->args) != llen(y->args)) return 0;
    for (L *a = x->args, *b = y->args; a; a = a->t, b = b->t) if (!flex_eq((Ty *)a->h, (Ty *)b->h)) return 0;
    return 1;
  }
  return 0;
}
int has_var(Ty *t) {
  if (t->tag == TY_V) return 1;
  if (t->tag == TY_F) return 0;
  for (L *a = t->args; a; a = a->t) if (has_var((Ty *)a->h)) return 1;
  return 0;
}
static Ty *apply_subst(Ty *t, Subst *s, int flex) {
  if (t->tag == TY_V) { Ty *r = subst_get(s, t->name); return r ? r : (flex ? ty_f() : t); }
  if (t->tag == TY_F) return t;
  L *a = NULL;
  for (L *x = t->args; x; x = x->t) a = cons(apply_subst((Ty *)x->h, s, flex), a);
  return ty_k(t->name, lrev(a));
}

/* the records that the checker fills in: the representation 𝔎 C of a class (lib/class.imo), the operations 𝕽 C of a ring or field on it */
static int is_record_class(Ty *c) { return c->tag == TY_K && (!strcmp(c->name, "𝔎") || !strcmp(c->name, "𝕽")) && llen(c->args) == 1; }
/* The leading parameters of class 𝔎 C in a declaration are filled in by the checker: a function f ∶ 𝔎 α → α → … is applied to values only, and
   gets the record of their class (recognizer, encoder, decoder, equality, printer) in front of them.  They, and the rest */
static L *implicit(Ty *t, Ty **rest) {
  L *cs = NULL;
  while (ty_is_k(t, ARROW) && llen(t->args) == 2 && is_record_class((Ty *)t->args->h)) { cs = cons(t->args->h, cs); t = (Ty *)t->args->t->h; }
  *rest = t;
  return lrev(cs);
}
/* what is left of a chain of arrows after n arguments; NULL if it has fewer */
static Ty *result_after(Ty *t, int n) {
  L *ps; Ty *r;
  ty_chain(t, &ps, &r);
  return n <= llen(ps) ? mk_chain(ldrop(n, ps), r) : NULL;
}
/* does the class of no value (the elements of []) occur in a class? */
static int has_empty(Ty *t) {
  if (t->tag != TY_K) return t->tag == TY_F;
  for (L *a = t->args; a; a = a->t) if (has_empty((Ty *)a->h)) return 1;
  return 0;
}
/* has every class variable of a pattern got its value?  (the values may be class variables of the definition that is checked) */
static int bound_vars(Ty *t, Subst *s) {
  if (t->tag == TY_V) return subst_get(s, t->name) != NULL;
  if (t->tag == TY_K) for (L *a = t->args; a; a = a->t) if (!bound_vars((Ty *)a->h, s)) return 0;
  return 1;
}
/* ₀ … ₉ are the bytes E2 82 80 … E2 82 89 */
static int subscript(const char *s) { return (unsigned char)s[0] == 0xE2 && (unsigned char)s[1] == 0x82 && (unsigned char)s[2] >= 0x80 && (unsigned char)s[2] <= 0x89; }
char *undigit(const char *n) {
  Buf *b = bnew();
  for (; *n; n++) if (*n >= '0' && *n <= '9') baddcp(b, 0x2080 + *n - '0'); else baddc(b, *n);
  return bstr(b);
}
static char *with_digits(const char *n) {
  Buf *b = bnew();
  while (*n) if (subscript(n)) { baddc(b, (char)('0' + (unsigned char)n[2] - 0x80)); n += 3; } else baddc(b, *n++);
  return bstr(b);
}

/* does a set stand in the place of a class in it? */
static int has_label(Ty *c) {
  if (label_set(c)) return 1;
  if (c->tag == TY_K) for (L *a = c->args; a; a = a->t) if (has_label((Ty *)a->h)) return 1;
  return 0;
}
/* does the name occur in the term? */
int has_name(Term *t, const char *x) {
  switch (t->tag) {
    case T_VAR: return !strcmp(t->s, x);
    case T_APP:
      if (has_name(t->f, x)) return 1;
      for (L *a = t->args; a; a = a->t) if (has_name((Term *)a->h, x)) return 1;
      return 0;
    case T_LAM: case T_EMBED: case T_ASC: case T_QUOTE: return has_name(t->body, x);
    default: return 0;
  }
}
/* does the term contain a conditional on a statement? */
static int coerced(Term *t) {
  if (t->tag != T_APP) return 0;
  if (t->f->tag == T_VAR && (!strcmp(t->f->s, "truthⱽ") || !strcmp(t->f->s, "decide") || !strcmp(t->f->s, "decideⱽ"))) return 1;
  for (L *a = t->args; a; a = a->t) if (coerced((Term *)a->h)) return 1;
  return 0;
}
static void bound_in(Term *t, Hash *out) {      /* the names that the λs of a term bind */
  if (t->tag == T_APP) { bound_in(t->f, out); for (L *a = t->args; a; a = a->t) bound_in((Term *)a->h, out); }
  else if (t->tag == T_LAM) { for (L *p = t->ps; p; p = p->t) hset(out, ((Param *)p->h)->name, (void *)1); bound_in(t->body, out); }
  else if (t->tag == T_ASC || t->tag == T_QUOTE) bound_in(t->body, out);
}
static int conditional(Term *t) {
  if (t->tag == T_VAR) return !strcmp(t->s, "⋔Ω");
  if (t->tag == T_LAM) return conditional(t->body);
  if (t->tag != T_APP) return 0;
  if (conditional(t->f)) return 1;
  for (L *a = t->args; a; a = a->t) if (conditional((Term *)a->h)) return 1;
  return 0;
}

/* the smallest class containing the value of a numeral written in base i-1 */
static Ty *num_class(const char *text) {
  const char *dot = strchr(text, '.');
  char *bits = dot ? scat(ssub(text, 0, (int)(dot - text)), dot + 1) : (char *)text;
  int k = dot ? (int)strlen(dot + 1) : 0;
  int n = (int)strlen(bits);
  Digits ds; ds.n = n; ds.d = (unsigned char *)GC_MALLOC_ATOMIC((size_t)n + 1);
  for (int i = 0; i < n; i++) ds.d[i] = bits[n - 1 - i] == '1';
  GI z = val_digits(ds);
  Big *d0 = big_one(), *d1 = big_zero();
  for (int i = 0; i < k; i++) { Big *nd0 = big_neg(big_add(d0, d1)), *nd1 = big_sub(d0, d1); d0 = nd0; d1 = nd1; }
  Big *nn = big_add(big_mul(d0, d0), big_mul(d1, d1));
  Big *re_num = big_add(big_mul(z.re, d0), big_mul(z.im, d1));
  Big *im_num = big_sub(big_mul(z.im, d0), big_mul(z.re, d1));
  Big *q, *r1, *r2;
  big_divrem(re_num, nn, &q, &r1);
  big_divrem(im_num, nn, &q, &r2);
  int re_div = big_is_zero(r1), im_div = big_is_zero(r2);
  if (big_is_zero(im_num)) return re_div ? (!big_is_neg(re_num) ? kk("ℕ") : kk("ℤ")) : kk("ℚ");
  if (re_div && im_div) return kk("ℤ[i]");
  return kk("ℚ[i]");
}

/* ------------------------------------------------------------------ the checker */
Checker *new_checker(void) {
  Checker *c = NEW(Checker);
  c->classes = hnew(); c->formers = hnew(); c->sigs = hnew(); c->eqs = hnew(); c->cov = hnew(); c->defined = hnew(); c->overloads = hnew();
  c->program = hnew(); c->undefined = hnew(); c->human = hnew(); c->raw_taint = hnew(); c->taint = hnew();
  c->digits = hnew(); c->class_names = hnew(); c->statics = hnew();
  c->labelled = hnew(); c->guards = hnew(); c->taken = hnew(); c->states = hnew(); c->refused = hnew();
  int *two = NEW(int); *two = 2; int *zero = NEW(int); int *one = NEW(int); *one = 1;
  hset(c->classes, "→", two); hset(c->classes, "𝒦", zero); hset(c->classes, "𝒮", zero); hset(c->classes, CODED, one);
  hset(c->cov, "𝔏", c); hset(c->cov, "𝔖", c); hset(c->cov, "𝔗", c); hset(c->cov, "𝔓", c);
  if (!prop_ty) { prop_ty = kk("Ω"); bool_ty = kk("𝔹"); num_ty = kk("ℚ[i]"); }
  return c;
}

static Ty *term_to_type(Term *t) {
  if (t->tag == T_VAR) return is_class_var(t->s) ? ty_v(t->s) : kk(t->s);
  if (t->tag == T_NUM && is_static(t->s)) return kk(t->s);
  if (t->tag == T_APP && t->f->tag == T_VAR) {
    L *a = NULL;
    for (L *x = t->args; x; x = x->t) a = cons(term_to_type((Term *)x->h), a);
    return ty_k(t->f->s, lrev(a));
  }
  class_err(scat("not a class expression: ", repr_term(t)));
}

static int domain(Checker *c, Ty *t0);
Ty *norm(Checker *c, Ty *t) {
  if (t->tag != TY_K) return t;
  if (!t->args) { Ty *e = (Ty *)hget(c->eqs, t->name); return e ? norm(c, e) : t; }
  L *a = NULL; int same = 1;
  for (L *x = t->args; x; x = x->t) { Ty *n = norm(c, (Ty *)x->h); same &= n == x->h; a = cons(n, a); }
  /* a definition set over a number class is a statement about its elements (lib/sets.imo), over any other class a guard */
  if (!strcmp(t->name, "Cls") && ((Ty *)a->h)->tag == TY_K && domain(c, (Ty *)a->h) < 0) return ty_k("Dset", lrev(a));
  return same ? t : ty_k(t->name, lrev(a));
}
static void wf(Checker *c, Ty *t) {
  if (t->tag != TY_K) return;
  int *k = (int *)hget(c->classes, t->name);
  if (!k) class_err(scat("undeclared class ", t->name));
  if (*k != llen(t->args)) class_err(xfmt("class %s takes %d argument(s), got %d", t->name, *k, llen(t->args)));
  const char *fixed = (const char *)hget(c->statics, t->name);
  int i = 0;
  for (L *l = t->args; l; l = l->t, i++) {
    Ty *a = (Ty *)l->h;
    if (!fixed || fixed[i] != '1') wf(c, a);
    else if (!(a->tag == TY_V || (a->tag == TY_K && !a->args && is_static(a->name))))
      class_err(xfmt("the argument %d of %s is a static parameter, a number that is written out, not the class %s", i + 1, t->name, show_type(a)));
  }
}
typedef struct IdxEnt { Ty *k; L *supers; } IdxEnt;
static L *supers_of(Checker *c, Ty *a) {
  for (L *l = c->fact_idx; l; l = l->t) { IdxEnt *e = (IdxEnt *)l->h; if (ty_eq(e->k, a)) return e->supers; }
  return NULL;
}
typedef struct Seen { Ty *a, *b; struct Seen *next; } Seen;
static int leq_s(Checker *c, Seen *seen, Ty *a0, Ty *b0) {
  Ty *a = norm(c, a0), *b = norm(c, b0);
  if (ty_eq(a, b) || a->tag == TY_F) return 1;
  int s = 0;
  if (a->tag == TY_K && b->tag == TY_K && !strcmp(a->name, b->name) && a->args && llen(a->args) == llen(b->args)) {
    if (!strcmp(a->name, ARROW)) s = leq_s(c, seen, (Ty *)b->args->h, (Ty *)a->args->h) && leq_s(c, seen, (Ty *)a->args->t->h, (Ty *)b->args->t->h);
    else if (hhas(c->cov, a->name)) {
      s = 1;
      for (L *x = a->args, *y = b->args; x && s; x = x->t, y = y->t) s = leq_s(c, seen, (Ty *)x->h, (Ty *)y->h);
    } else s = flex_eq(a, b);
  }
  if (s) return 1;
  for (L *l = supers_of(c, a); l; l = l->t) {
    Ty *y = (Ty *)l->h;
    int dup = 0;
    for (Seen *q = seen; q; q = q->next) if (ty_eq(q->a, a) && ty_eq(q->b, y)) dup = 1;
    if (dup) continue;
    Seen sn = { a, y, seen };
    if (leq_s(c, &sn, y, b)) return 1;
  }
  return 0;
}
int leq(Checker *c, Ty *a, Ty *b) { return leq_s(c, NULL, a, b); }
static int ty_mem(Ty *x, L *l) { for (; l; l = l->t) if (ty_eq(x, (Ty *)l->h)) return 1; return 0; }
static L *ups(Checker *c, Ty *a) {
  L *todo = l1(norm(c, a)), *out = NULL;
  while (todo) {
    Ty *x = (Ty *)todo->h;
    todo = todo->t;
    if (ty_mem(x, out)) continue;
    for (L *y = supers_of(c, x); y; y = y->t) todo = cons(norm(c, (Ty *)y->h), todo);
    out = lappend(out, l1(x));
  }
  return out;
}
/* the least class containing both a and b; NULL if there is none or it is not unique */
static Ty *join(Checker *c, Ty *a0, Ty *b0) {
  Ty *a = norm(c, a0), *b = norm(c, b0);
  if (a->tag == TY_K && b->tag == TY_K && !strcmp(a->name, b->name) && hhas(c->cov, a->name) && a->args && llen(a->args) == llen(b->args)) {
    L *js = NULL;
    for (L *x = a->args, *y = b->args; x; x = x->t, y = y->t) {
      Ty *j = leq(c, (Ty *)y->h, (Ty *)x->h) ? (Ty *)x->h : leq(c, (Ty *)x->h, (Ty *)y->h) ? (Ty *)y->h : join(c, (Ty *)x->h, (Ty *)y->h);
      if (!j) return NULL;
      js = cons(j, js);
    }
    return ty_k(a->name, lrev(js));
  }
  L *ub = ups(c, b), *common = NULL;
  for (L *x = ups(c, a); x; x = x->t) if (ty_mem((Ty *)x->h, ub)) common = cons(x->h, common);
  common = lrev(common);
  Ty *least = NULL; int nleast = 0;
  for (L *x = common; x; x = x->t) {
    int dom = 0;
    for (L *d = common; d; d = d->t) if (!ty_eq((Ty *)d->h, (Ty *)x->h) && leq(c, (Ty *)d->h, (Ty *)x->h)) dom = 1;
    if (!dom) { least = (Ty *)x->h; nleast++; }
  }
  return nleast == 1 ? least : NULL;
}

/* ------------------------------------------------------------------ matching a pattern against an actual class */
static Subst *do_match(Checker *c, Ty *p0, Ty *a0, Subst *s, int mode) {
  Ty *p = norm(c, p0), *a = norm(c, a0);
  if (p->tag == TY_V) {
    Ty *b = subst_get(s, p->name);
    if (!b) return subst_insert(s, p->name, a);
    if (a->tag == TY_F) return s;
    if (b->tag == TY_F) return subst_insert(s, p->name, a);
    if (mode == M_EQ) return flex_eq(b, a) ? s : NULL;
    if (leq(c, a, b)) return s;
    if (leq(c, b, a)) return mode == M_POS ? subst_insert(s, p->name, a) : s;
    if (mode == M_POS) { Ty *j = join(c, a, b); return j ? subst_insert(s, p->name, j) : NULL; }
    return NULL;
  }
  if (!has_var(p)) {
    if (a->tag == TY_F) return s;
    int ok = mode == M_POS ? leq(c, a, p) : mode == M_NEG ? leq(c, p, a) : flex_eq(p, a);
    return ok ? s : NULL;
  }
  if (a->tag == TY_F) return s;
  Subst *structural = NULL;
  if (p->tag == TY_K && a->tag == TY_K && !strcmp(p->name, a->name) && llen(p->args) == llen(a->args)) {
    Subst *cur = s; int i = 0;
    for (L *pp = p->args, *aa = a->args; pp && cur; pp = pp->t, aa = aa->t, i++) {
      int m = !strcmp(p->name, ARROW) ? (i == 0 ? flip(mode) : mode) : hhas(c->cov, p->name) ? mode : M_EQ;
      cur = do_match(c, (Ty *)pp->h, (Ty *)aa->h, cur, m);
    }
    structural = cur;
  }
  if (structural) return structural;
  if (mode == M_POS)
    for (L *y = supers_of(c, a); y; y = y->t) { Subst *r = do_match(c, p, (Ty *)y->h, s, mode); if (r) return r; }
  return NULL;
}

/* the domain code of a free parameter of class t: the first number class, in the order ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i], that contains t; -1 if none */
static int domain(Checker *c, Ty *t0) {
  Ty *t = norm(c, t0);
  if (t->tag != TY_K || !strcmp(t->name, "𝕮") || has_var(t)) return -1;      /* (a character is a natural number that is written as a character) */
  for (int i = 0; domains[i].name; i++) if (hhas(c->classes, domains[i].name) && leq(c, t, kk(domains[i].name))) return domains[i].code;
  return -1;
}
int domain_of(Checker *c, Ty *t) { return domain(c, t); }
/* ------------------------------------------------------------------ class records */
int is_text_class(Checker *c, Ty *t) {
  Ty *n = norm(c, t), *ch = norm(c, kk("𝕮"));
  return ty_eq(n, ch) || (ty_is_k(n, "𝔏") && ty_eq((Ty *)n->args->h, ch));
}
/* the value of a class of records, 𝔎 c or 𝕽 c, that the registered ones give; an error names the class that has none */
static Term *instance(Checker *c, Ty *want0);
static Term *instance_by(Checker *c, const char *r, L *ps, Subst *s) {
  Handler h;
  if (TRY(h)) {
    L *args = NULL;
    for (L *p = ps; p; p = p->t) {
      if (!is_record_class((Ty *)p->h)) class_err(xfmt("the record %s takes a parameter of class %s", r, show_type((Ty *)p->h)));
      args = cons(instance(c, apply_subst((Ty *)p->h, s, 1)), args);
    }
    ENDTRY(h);
    return args ? app_s(r, lrev(args)) : t_var(r);
  }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  return NULL;                               /* the message is in cur_err */
}
static Term *instance(Checker *c, Ty *want0) {
  Ty *want = norm(c, want0);
  if (!is_record_class(want)) class_err(xfmt("%s is not a class of records", show_type(want)));
  Ty *d = (Ty *)want->args->h;
  int rep = !strcmp(want->name, "𝔎");
  if (rep) {
    if (d->tag == TY_F) return t_var("∅ᴷ");       /* the class of no value (the elements of an empty list): any record serves */
    if (d->tag == TY_K && !d->args && is_static(d->name)) return app_s("stᴷ", l1(t_num(d->name)));
  }
  for (L *l = c->records; l; l = l->t) if (ty_eq(((RecEnt *)l->h)->cls, want)) return t_var(((RecEnt *)l->h)->name);
  const char *inner = NULL;
  for (L *r = c->instances; r; r = r->t)
    for (L *e = sigs_of(c, (const char *)r->h); e; e = e->t) {
      L *ps; Ty *res;
      ty_chain((Ty *)e->h, &ps, &res);
      if (!(res->tag == TY_K && !strcmp(res->name, want->name) && llen(res->args) == 1)) continue;
      Subst *s = do_match(c, (Ty *)res->args->h, d, subst_empty(), M_EQ);
      if (!s) continue;
      Term *x = instance_by(c, (const char *)r->h, ps, s);
      if (x) return x;
      inner = cur_err.msg;
    }
  if (inner) class_err(inner);
  class_err(xfmt(rep ? "the class %s has no representation: its values have no code" : "no ring or field operations are registered for the class %s", show_type(d)));
}
Term *record_of(Checker *c, Ty *t) { return instance(c, ty_k("𝔎", l1(t))); }

/* ------------------------------------------------------------------ free parameters */
const char *binder_name(const char *x, Ty *d) { return xfmt("%s‹∈%s›", x, show_type(d)); }
int is_binder(const char *n) { return ends_with(n, "›") && find_sub(n, "‹∈", 0) >= 0; }
const char *base_name(const char *n) {
  int k = ends_with(n, "›") ? find_sub(n, "‹", 0) : -1;
  return k > 0 ? ssub(n, 0, k) : n;
}
/* the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, x‹D› is x, and z₁ is z1) */
const char *c_hum_name(Checker *c, const char *n) {
  const char *h = (const char *)hget(c->human, n);
  if (!h) h = (const char *)hget(c->digits, n);
  return h ? h : base_name(n);
}
static FreeP *free_get(Checker *c, const char *name) {
  for (L *l = c->frees; l; l = l->t) if (!strcmp(((FreeP *)l->h)->name, name)) return (FreeP *)l->h;
  return NULL;
}
int is_free(Checker *c, const char *name) { return free_get(c, name) != NULL; }
Ty *set_elem(Checker *c, Ty *t) {
  Ty *n = norm(c, t);
  return n->tag == TY_K && (!strcmp(n->name, "Cls") || !strcmp(n->name, CODED)) && llen(n->args) == 1 ? (Ty *)n->args->h : NULL;
}
/* the domain of a symbol: that of its number class, 7 for a statement too, 8 for every other class without variables (docs/spec Definition 13.2) */
static int symbol_domain(Checker *c, Ty *t0) {
  Ty *t = norm(c, t0);
  if (t->tag != TY_K || has_var(t)) return -1;
  int k = domain(c, t);
  return k >= 0 ? k : ty_eq(t, prop_ty) ? 7 : 8;
}
Term *try_record(Checker *c, Ty *t) {
  Handler h;
  if (TRY(h)) { Term *r = record_of(c, t); ENDTRY(h); return r; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  return NULL;
}
/* a class other than the number classes whose values are written as literals in a statement: a class with a record, built from such classes */
int datum(Checker *c, Ty *t0) {
  Ty *t = norm(c, t0);
  if (t->tag != TY_K || one_of(t->name, no_literal) || domain(c, kk(t->name)) >= 0) return 0;
  for (L *a = t->args; a; a = a->t) {
    Ty *x = (Ty *)a->h;
    if (x->tag == TY_K && !x->args && is_static(x->name)) continue;
    if (domain(c, x) <= 1 && !datum(c, x)) return 0;
  }
  return try_record(c, t) != NULL;
}
/* the number of the values of a class when it is known to be at most a million, else -1 */
int64_t class_size(Checker *c, Ty *t0) {
  Ty *t = norm(c, t0);
  if (t->tag != TY_K) return -1;
  int64_t k = -1;
  if (!strcmp(t->name, "𝔹")) return 2;
  if (!strcmp(t->name, "Verdict") || !strcmp(t->name, "𝔒")) return 3;
  if (!strcmp(t->name, "Zmod")) {
    Ty *n = (Ty *)t->args->h;
    Big *v = n->tag == TY_K ? natural_of_numeral(n->name) : NULL;
    if (!v || !big_to_i64(v, &k)) return -1;
  } else if (!strcmp(t->name, "𝔓") || !strcmp(t->name, "Sum")) {
    int64_t x = class_size(c, (Ty *)t->args->h), y = class_size(c, (Ty *)t->args->t->h);
    if (x < 0 || y < 0) return -1;
    k = !strcmp(t->name, "𝔓") ? x * y : x + y;
  } else if (!strcmp(t->name, "Set")) {
    k = class_size(c, (Ty *)t->args->h);
    return k >= 0 && k < 20 ? (int64_t)1 << k : -1;
  }
  return k <= 1000000 ? k : -1;
}
/* the number of records in front of the n arguments of the checked application of h */
int records_of(Checker *c, const char *h, int n) {
  int most = 0;
  for (L *e = sigs_of(c, h); e; e = e->t) { Ty *rest; int k = llen(implicit((Ty *)e->h, &rest)); if (k <= n && k > most) most = k; }
  return most;
}
static Term *written(Checker *c, Term *t) {
  switch (t->tag) {
    case T_APP: {
      int k = t->f->tag == T_VAR ? records_of(c, t->f->s, llen(t->args)) : 0;
      L *as = NULL;
      for (L *a = ldrop(k, t->args); a; a = a->t) as = cons(written(c, (Term *)a->h), as);
      return t_app(written(c, t->f), lrev(as));
    }
    case T_LAM: return t_lam(t->ps, written(c, t->body));
    case T_QUOTE: return written(c, t->body);
    default: return t;
  }
}
/* the class of a checked term: the records that stand in front of the arguments are left out, as they are when it is written; NULL when it has none */
Ty *class_of(Checker *c, Term *t, L *loc) {
  Handler h;
  if (TRY(h)) { Ty *r = synth(c, loc, written(c, t)).ty; ENDTRY(h); return r; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  return NULL;
}
/* the class of the elements of a set, a list, or a class of any other kind of collection; NULL for any other class */
static Ty *member_class(Checker *c, Ty *t) {
  Ty *n = norm(c, t);
  return ty_is_k(n, "Cls") || ty_is_k(n, "Dset") || ty_is_k(n, "Set") || ty_is_k(n, "𝔏") ? (Ty *)n->args->h : NULL;
}
/* is it a class of finite sets of finite sets … whose innermost elements are none or pure sets? */
static int pure_set(Checker *c, Ty *t) {
  Ty *n = norm(c, t);
  return n->tag == TY_F || ty_is_k(n, "HF") || ((ty_is_k(n, "Set") || ty_is_k(n, "Cls")) && pure_set(c, (Ty *)n->args->h));
}
/* is t a class whose definition sets are guards: a class without variables that is not a number class? */
static int guarded(Checker *c, Ty *t) { return norm(c, t)->tag == TY_K && domain(c, t) < 0; }
/* a term that is the human spelling of a class: \\NN, List(\\NN); NULL for any other term */
static Ty *class_term(Checker *c, Term *t) {
  const char *n = t->tag == T_VAR ? t->s : t->tag == T_APP && t->f->tag == T_VAR ? t->f->s : NULL;
  const char *k = n ? (const char *)hget(c->class_names, n) : NULL;
  if (!k) return NULL;
  if (t->tag == T_VAR) return kk(k);
  int *ar = (int *)hget(c->classes, k);
  L *as = NULL;
  for (L *a = t->args; a; a = a->t) { Ty *x = class_term(c, (Term *)a->h); if (!x) return NULL; as = cons(x, as); }
  return ar && *ar == llen(as) ? ty_k(k, lrev(as)) : NULL;
}
/* the nominal comparison of two classes (docs/spec Definition 12.3): the same class expression, decided when the program is checked: 0, 1, or -1
   when the term is no such comparison */
static int compared(Checker *c, Term *t) {
  static const char *eq[] = { "hum:!=", "hum:==", NULL }, *ne[] = { "hum:/!=", "hum:/=", NULL };
  if (t->f->tag != T_VAR || llen(t->args) != 2) return -1;
  int same = one_of(t->f->s, eq) ? 1 : one_of(t->f->s, ne) ? 0 : -1;
  Ty *a = same < 0 ? NULL : class_term(c, (Term *)t->args->h), *b = a ? class_term(c, (Term *)t->args->t->h) : NULL;
  return b ? ty_eq(norm(c, a), norm(c, b)) == same : -1;
}
/* is it a quantifier over a whole number class, or over 𝔹, without a budget? */
static int over_domain(Checker *c, Term *t) {
  if (t->f->tag != T_VAR || (strcmp(t->f->s, "hum:forall") && strcmp(t->f->s, "hum:exists")) || llen(t->args) != 2) return 0;
  Term *lam = (Term *)t->args->h, *s = (Term *)t->args->t->h;
  if (s->tag != T_ASC || s->body->tag != T_VAR || strcmp(s->body->s, "everyᴷ") || lam->tag != T_LAM || llen(lam->ps) != 1) return 0;
  Ty *d = ((Param *)lam->ps->h)->ty;
  return d && (domain(c, d) >= 0 || datum(c, d));
}
/* the program installs a system.  Under a formal one the views of a statement have relative classes, and a statement has no verdict */
void install(Checker *c, const char *name, int formal) {
  c->sys = name; c->formal = formal;
  if (!formal) return;
  static const char *views[] = { "alternatives", "verdict_pair", "verdict_pair_at" };
  for (int i = 0; i < 3; i++) {
    L *out = NULL;
    for (L *e = sigs_of(c, views[i]); e; e = e->t) { L *ps; Ty *r; ty_chain((Ty *)e->h, &ps, &r); out = cons(mk_chain(ps, ty_k("Rel", l1(r))), out); }
    hset(c->sigs, views[i], lrev(out));
  }
  L *keep = NULL;
  for (L *f = c->coercions; f; f = f->t) if (strcmp((const char *)f->h, "truthⱽ")) keep = cons(f->h, keep);
  c->coercions = lrev(keep);
}
static int check_symbol(Checker *c, Ty *t) {
  int k = symbol_domain(c, t);
  if (k < 0) class_err(xfmt("a free parameter ranges over a class without variables, not over %s", show_type(t)));
  return k;
}
static int check_domain(Checker *c, Ty *t, const char *what) {
  int k = domain(c, t);
  if (k < 0)
    class_err(xfmt("%s a number class (a class below ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] — human \\NN \\ZZ \\QQ \\Z \\Q \\RR \\CC), not over %s", what, show_type(t)));
  return k;
}
/* is the string the name of the declared symbol?  (its spec or its human name; x for x‹D›) */
static int names_it(Checker *c, const char *name, const char *literal) {
  return literal && (!strcmp(literal, name) || !strcmp(literal, c_hum_name(c, name)) || !strcmp(literal, base_name(name)));
}
static void mismatch(Checker *c, const char *name, const char *f) {
  class_err(xfmt("name mismatch: %s takes the literal of the name that is declared:  %s \"%s\"", f, f, c_hum_name(c, base_name(name))));
}
/* is there a registered embedding of the class a in the class b — a chain of subclass facts, or one canonical coercion that loses nothing (ℚ → ℝ)
   between two such chains? */
static int embeds(Checker *c, Ty *a, Ty *b) {
  if (leq(c, a, b)) return 1;
  for (L *f = c->coercions; f; f = f->t) {
    if (coercion_cost((const char *)f->h) != 1) continue;
    for (L *e = sigs_of(c, (const char *)f->h); e; e = e->t) {
      L *ps; Ty *r;
      ty_chain((Ty *)e->h, &ps, &r);
      if (llen(ps) == 1 && leq(c, a, (Ty *)ps->h) && leq(c, r, b)) return 1;
    }
  }
  return 0;
}
static int same_class(Checker *c, Ty *a, Ty *b) { return leq(c, a, b) && leq(c, b, a); }
/* the symbol of this name and class that is built already, or NULL */
static const char *known_symbol(Checker *c, const char *name, Ty *d, int binder) {
  for (L *l = c->frees; l; l = l->t) {
    const char *n = ((FreeP *)l->h)->name;
    if (hhas(c->program, n) || strcmp(base_name(n), name) || is_binder(n) != binder || hhas(c->guards, n)) continue;
    L *sg = sigs_of(c, n);
    if (sg && same_class(c, (Ty *)sg->h, d)) return n;
  }
  return NULL;
}
/* the symbol σ(name, d) of an embedded declaration or an ascribed name: its spec name (x, or x‹D›); for the name that a set-builder binds (binder)
   x‹∈D›, which is never a free parameter.  guard: the label and the set S of elements of D, for σ(name, S); else NULL */
static int same_guard(Checker *c, const char *n, Guard *g) {
  Guard *h = (Guard *)hget(c->guards, n);
  return g && h ? !strcmp(g->label, h->label) : g == h;
}
static const char *guarded_symbol(Checker *c, const char *name, Ty *d, int binder, Guard *guard) {
  wf(c, d);
  int k = check_symbol(c, d);
  ProgEnt *pe = (ProgEnt *)hget(c->program, name);
  if (pe) {
    if (is_free(c, name) && same_class(c, pe->ty, d) && !binder && same_guard(c, name, guard)) return name;     /* the registered parameter itself */
    if (!embeds(c, d, pe->ty))
      class_err(xfmt("name occupied: %s is %s in %s, which does not contain %s", name, is_free(c, name) ? "a free parameter" : "defined", show_type(pe->ty), show_type(d)));
  }
  const char *n;
  if (!guard) {
    n = known_symbol(c, name, d, binder);                /* one symbol for each name and class */
    if (n) return n;
    n = binder ? binder_name(name, d) : xfmt("%s‹%s›", name, show_type(d));
  } else {
    char *marks = scat("′", ""), *front = scat(name, "‹");
    for (L *l = c->frees; l; l = l->t) {
      const char *m = ((FreeP *)l->h)->name;
      if (!strcmp(base_name(m), name) && !hhas(c->program, m) && same_guard(c, m, guard)) return m;
      if (starts_with(m, front)) marks = scat(marks, "′");
    }
    n = xfmt("%s‹%s∣%s›", name, show_type(d), marks);
    hset(c->guards, n, guard);
  }
  FreeP *f = NEW(FreeP); f->name = n; f->dom = k;
  c->frees = lappend(c->frees, l1(f));
  hset(c->sigs, n, l1(d));
  c->embedded = cons(l2((void *)n, d), c->embedded);
  return n;
}
static const char *symbol(Checker *c, const char *name, Ty *d, int binder) { return guarded_symbol(c, name, d, binder, NULL); }
/* the name x‹D› or x‹∈D› of a symbol with its domain, which the output of a program mentions, is its declaration */
static void named_symbol(Checker *c, const char *n) {
  const char *at = strstr(n, "‹"), *end = "›";
  int k = (int)strlen(n), e = (int)strlen(end);
  if (!at || at == n || hhas(c->sigs, n) || hhas(c->refused, n) || strstr(n, "∣") || k < e || strcmp(n + k - e, end)) return;
  const char *d = at + strlen("‹");
  int binder = starts_with(d, "∈");
  if (binder) d += strlen("∈");
  char *text = with_digits(ssub(d, 0, (int)strlen(d) - e));
  Handler h;
  Ty *cls = NULL;
  if (TRY(h)) { cls = parse_class(text); ENDTRY(h); }
  else if (cur_err.kind != E_PARSE) raise_err(cur_err.kind, cur_err.msg);
  if (cls) symbol(c, ssub(n, 0, (int)(at - n)), cls, binder);
}

/* ------------------------------------------------------------------ sets in the place of classes */
static int symbolic(Checker *c, L *loc, Term *t, L *bound);
static EnvEnt *env_get(L *env, const char *n);
static int try_synth(Checker *c, L *loc, Term *t, Ty *want, TyTerm *out, const char **emsg);
static void memo_start(void);
static void memo_stop(void);
/* the class of the elements of the set of a label, and the checked set */
static Ty *set_of_label(Checker *c, Ty *cls, L *env, Term **checked) {
  char *text = label_text(cls);
  Term *raw = label_set(cls);
  if (raw->tag == T_VAR && !env_get(env, raw->s) && !loc_member(c->locals, raw->s) && !hhas(c->sigs, raw->s)) class_err(xfmt("%s is neither a class nor a set that is declared", text));
  Term *s = elaborate(c, env, raw);
  TyTerm r; const char *e = NULL;
  int ok;
  for (;;) {
    c->pending = NULL;
    memo_start();
    ok = try_synth(c, c->locals, s, NULL, &r, &e);
    memo_stop();
    if (!c->pending) break;
    L *wanted = c->pending;
    for (L *x = wanted; x; x = x->t) symbol(c, (const char *)((L *)x->h)->h, (Ty *)((L *)x->h)->t->h, 1);
  }
  if (!ok) class_err(e);
  Ty *d = member_class(c, r.ty);
  if (!d || ty_is_k(norm(c, r.ty), "𝔏")) class_err(xfmt("%s stands in the place of a class and is not a set, but of class %s", text, show_type(r.ty)));
  if (checked) *checked = r.term;
  return d;
}
/* the class c with the class of the elements for every set in it */
static Ty *settle(Checker *c, Ty *cls, L *env) {
  if (label_set(cls)) return set_of_label(c, cls, env, NULL);
  if (cls->tag != TY_K || !cls->args) return cls;
  L *as = NULL;
  for (L *a = cls->args; a; a = a->t) as = cons(settle(c, (Ty *)a->h, env), as);
  return ty_k(cls->name, lrev(as));
}
static void no_clash(L *names, Term *set) {
  for (; names; names = names->t) if (has_name(set, (const char *)names->h)) class_err(xfmt("%s is a parameter here, and the set of a declaration uses that name", (const char *)names->h));
}
/* the definition of a function or a value that is declared with sets in the place of classes: its value is said to be in its set, and its arguments are
   checked (docs/spec Definitions 7.3 and 9.4) */
static L *with_labels(Ty *c, L *params, Term *body, Term **out) {
  L *ps, *names = params; Ty *r;
  ty_chain(c, &ps, &r);
  int last = 0, i = 0;
  for (L *p = ps; p; p = p->t) { i++; if (label_set((Ty *)p->h)) last = i; }
  int want = label_set(r) ? llen(ps) : last;
  while (llen(names) < want) {
    if (body->tag == T_LAM && !((Param *)body->ps->h)->ty) {
      names = lappend(names, l1((void *)((Param *)body->ps->h)->name));
      body = body->ps->t ? t_lam(body->ps->t, body->body) : body->body;
      continue;
    }
    char *x = "x";
    while (lmem_str(x, names) || has_name(body, x)) x = scat(x, "′");
    names = lappend(names, l1(x));
    int label = body->tag == T_APP && body->f->tag == T_VAR && (!strcmp(body->f->s, "hum:label") || !strcmp(body->f->s, "hum:guarded"));
    body = body->tag == T_APP && !label ? t_app(body->f, lappend(body->args, l1(t_var(x)))) : t_app(body, l1(t_var(x)));
  }
  if (label_set(r)) { no_clash(names, label_set(r)); body = app_s("hum:label", l3(t_str(label_text(r)), label_set(r), body)); }
  for (i = last - 1; i >= 0; i--) {
    Ty *p = (Ty *)lnth(ps, i);
    Term *s = label_set(p);
    if (s) { no_clash(names, s); body = app_s("hum:guarded", cons(t_str(label_text(p)), l3(s, t_var((const char *)lnth(names, i)), body))); }
  }
  *out = body;
  return names;
}
/* the human name of a class, as it is written in a program */
static const char *hum_class_name(Checker *c, Ty *d) {
  const char *best = NULL;
  for (int i = 0; i < c->class_names->n; i++)
    if (ty_eq(kk((const char *)c->class_names->vals[i]), d) && (!best || strcmp(c->class_names->keys[i], best) < 0)) best = c->class_names->keys[i];
  return best ? best : show_type(d);
}
/* a name that is declared with a set as its domain is specified over D: the set has to contain D (docs/spec Definition 13.2 (a), (b)) */
static void specify(Checker *c, const char *n, Ty *d, Ty *cls) {
  Ty *l = (Ty *)hget(c->labelled, n);
  if (!l || !hhas(c->program, n) || ty_eq(l, d) || !label_set(l)) return;
  const char *x = "x′";
  Term *s = label_set(d), *inside = app_s("hum:member", l2(t_var(x), label_set(l)));
  Term *holds = s ? app_s("⇒Ω", l2(app_s("hum:member", l2(t_var(x), s)), inside)) : inside;
  Param *p = NEW(Param); p->name = x; p->ty = cls;
  Term *every = app_s("hum:forall", l2(t_lam(l1(p), holds), t_asc(t_var("everyᴷ"), ty_k("Dset", l1(cls)))));
  char *text = xfmt("%s ranges over %s here, which is not inside %s, the set of its declaration", c_hum_name(c, n), s ? label_text(d) : hum_class_name(c, d), label_text(l));
  c->duties = lappend(c->duties, l1(l2(text, every)));
}
static void ground_label(Checker *c, const char *n, Term *s) {
  if (symbolic(c, NULL, s, NULL)) class_err(xfmt("the domain of the free parameter %s mentions a free parameter", n));
}
static Guard *mkguard(Ty *label, Term *set) { Guard *g = NEW(Guard); g->label = show_type(label); g->set = set; return g; }
/* the symbol of an ascribed name; the domain may be a set, which mentions no free parameter */
static const char *labelled_symbol(Checker *c, const char *n, Ty *d, L *env) {
  Ty *cls = settle(c, d, env);
  specify(c, n, d, cls);
  if (!label_set(d)) return symbol(c, n, cls, 0);
  Term *s;
  set_of_label(c, d, env, &s);
  ground_label(c, n, s);
  return guarded_symbol(c, n, cls, 0, mkguard(d, s));
}
/* does the checked body contain a statement, or a function of the program with one? */
static int states_in(Checker *c, Term *t) {
  switch (t->tag) {
    case T_QUOTE: return 1;
    case T_VAR: return hhas(c->states, t->s);
    case T_APP:
      if (states_in(c, t->f)) return 1;
      for (L *a = t->args; a; a = a->t) if (states_in(c, (Term *)a->h)) return 1;
      return 0;
    case T_LAM: return states_in(c, t->body);
    default: return 0;
  }
}
/* has the function a real or complex argument? */
static int of_reals(Checker *c, const char *name) {
  L *v = sigs_of(c, name), *ps; Ty *r;
  if (llen(v) != 1) return 0;
  ty_chain((Ty *)v->h, &ps, &r);
  for (; ps; ps = ps->t) { int k = domain(c, (Ty *)ps->h); if (k == 0 || k == 1) return 1; }
  return 0;
}
static EnvEnt *env_get(L *env, const char *n) { for (; env; env = env->t) if (!strcmp(((EnvEnt *)env->h)->name, n)) return (EnvEnt *)env->h; return NULL; }
static L *env_add(L *env, const char *n, const char *sym) { EnvEnt *e = NEW(EnvEnt); e->name = n; e->sym = sym; return cons(e, env); }
/* is [{ (sym "x") in D }] φ the set-builder { x in D | … }? */
static int is_set_builder(Term *b, L *names) {
  return names && !names->t && b->tag == T_APP && b->f->tag == T_VAR && (!strcmp(b->f->s, "setb") || !strcmp(b->f->s, "hum:setb")) && b->args
         && ((Term *)b->args->h)->tag == T_VAR && !strcmp(((Term *)b->args->h)->s, ((Param *)names->h)->name);
}
static Term *elaborate_embedded(Checker *c, L *env, Term *t) {
  L *own = NULL;
  Term *b = t->body;
  int builds = is_set_builder(b, t->ps), sets = 0;
  Param *q = t->ps ? (Param *)t->ps->h : NULL;
  Term *text = builds && llen(b->args) > 2 && ((Term *)lnth(b->args, 2))->tag == T_STR ? (Term *)lnth(b->args, 2) : NULL;
  for (L *p = t->ps; p; p = p->t) if (label_set(((Param *)p->h)->ty)) sets = 1;
  if (sets && builds) {                      /* { x in S | φ } is { x in C | x ∈ S ∧ φ } */
    Term *s = label_set(q->ty);
    if (has_name(s, q->name)) class_err(xfmt("the set of the binder %s uses the name %s", q->name, q->name));
    Param *p = NEW(Param); p->name = q->name; p->ty = settle(c, q->ty, env);
    specify(c, q->name, q->ty, p->ty);
    L *nw = l2(b->args->h, app_s("hum:and", l2(app_s("hum:member", l2(t_var(q->name), s)), b->args->t->h)));
    if (text) nw = lappend(nw, l1(t_str(xfmt("member(%s, %s) and (%s)", q->name, label_text(q->ty), text->s))));
    c->specified = 1;
    Handler h;
    if (TRY(h)) { Term *r = elaborate(c, env, t_embed(l1(p), t_app(b->f, nw))); ENDTRY(h); c->specified = 0; return r; }
    c->specified = 0;
    raise_err(cur_err.kind, cur_err.msg);
  }
  if (sets) {                                /* [{(sym "x") in S}] φ has a symbol with the domain S */
    for (L *p = t->ps; p; p = p->t) {
      q = (Param *)p->h;
      if (env_get(own, q->name)) class_err(xfmt("name occupied: the embedded declaration names %s twice", q->name));
      own = env_add(own, q->name, labelled_symbol(c, q->name, q->ty, env));
    }
    return t_embed(NULL, elaborate(c, lappend(own, env), b));
  }
  if (builds && guarded(c, q->ty)) {         /* { x in C | φ } over a class of codes: a guard, printed with the text of φ */
    wf(c, q->ty);
    Term *phi = (Term *)lnth(b->args, 1);
    Term *guard = elaborate(c, env, t_lam(t->ps, app_s("asⱽ", l1(phi))));
    L *parts = l3(t_str(q->name), text ? text : t_str(pp_term(phi)), guard);
    if (!datum(c, q->ty)) return app_s("built_setᴰ", parts);
    const char *s = symbol(c, q->name, q->ty, 1);      /* φ about the symbol x too: when this statement is solved, the set is the finite set of its solutions */
    return app_s("setbᴰ", lappend(parts, l2(t_var(s), elaborate(c, env_add(env, q->name, s), phi))));
  }
  for (L *p = t->ps; p; p = p->t) {
    q = (Param *)p->h;
    if (env_get(own, q->name)) class_err(xfmt("name occupied: the embedded declaration names %s twice", q->name));
    if (!c->specified) specify(c, q->name, q->ty, q->ty);
    own = env_add(own, q->name, symbol(c, q->name, q->ty, builds));
  }
  return t_embed(NULL, elaborate(c, lappend(own, env), b));
}
/* the raw term t with its symbols built, before any class is inferred: an ascribed name ((sym "x") in D) becomes the symbol σ(x, D), and the names of
   an embedded declaration are replaced by their symbols in its statement — a T_EMBED without names remains, so that synth can check that φ is one.
   env: name -> the symbol it stands for, or NULL where a λ or a parameter binds it */
Term *elaborate(Checker *c, L *env, Term *t) {
  switch (t->tag) {
    case T_VAR: { EnvEnt *e = env_get(env, t->s); if (!e) named_symbol(c, t->s); return e && e->sym ? t_var(e->sym) : t; }
    case T_APP: {
      if (over_domain(c, t)) {               /* forall x in D . φ over a domain: a statement with the symbol x, which the quantifier binds */
        Param *p = (Param *)((Term *)t->args->h)->ps->h;
        const char *x = symbol(c, p->name, p->ty, 1);
        return app_s(!strcmp(t->f->s, "hum:forall") ? "∀Ω" : "∃Ω", l2(t_var(x), elaborate(c, env_add(env, p->name, x), ((Term *)t->args->h)->body)));
      }
      int same = compared(c, t);
      if (same >= 0) return t_var(same ? "⊤" : "⊥");
      Term *f = elaborate(c, env, t->f);
      L *as = NULL;
      for (L *a = t->f->tag == T_VAR && !strcmp(t->f->s, "hum:setb") ? ltake(2, t->args) : t->args; a; a = a->t) as = cons(elaborate(c, env, (Term *)a->h), as);
      return t_app(f, lrev(as));
    }
    case T_LAM: {
      L *before = c->locals, *bs = NULL;
      Term *body = t->body;
      for (L *p = t->ps; p; p = p->t) {
        Param *q = NEW(Param);
        *q = *(Param *)p->h;
        if (q->ty) q->ty = settle(c, q->ty, env);
        c->locals = loc_insert(c->locals, q->name, q->ty ? q->ty : ty_f());
        bs = cons(q, bs);
      }
      for (L *p = lrev(t->ps); p; p = p->t) {
        Param *q = (Param *)p->h;
        Term *s = q->ty ? label_set(q->ty) : NULL;
        if (!s) continue;
        for (L *m = t->ps; m; m = m->t) if (has_name(s, ((Param *)m->h)->name)) class_err(xfmt("the set of the binder %s uses the name of a binder beside it", q->name));
        body = app_s("hum:guarded", cons(t_str(label_text(q->ty)), l3(s, t_var(q->name), body)));
      }
      for (L *p = t->ps; p; p = p->t) env = env_add(env, ((Param *)p->h)->name, NULL);
      Term *res = t_lam(lrev(bs), elaborate(c, env, body));
      c->locals = before;                    /* (an error leaves them; every definition starts with its own) */
      return res;
    }
    case T_EMBED: return elaborate_embedded(c, env, t);
    case T_ASC: {
      Term *a = applied_to(t->body, "sym");
      if (a && !env_get(env, "sym") && !ty_is_k(norm(c, t->ty), "Param")) {
        char *n = str_literal(a);
        if (!n) class_err("name mismatch: the name of a symbol is written as a string literal:  (sym \"x\") in <class>");
        return t_var(labelled_symbol(c, n, t->ty, env));
      }
      if (has_label(t->ty)) {                /* e in S, e in S -> T */
        Ty *cls = settle(c, t->ty, env), *r;
        Term *body;
        L *names = with_labels(t->ty, NULL, t->body, &body), *ps, *qs = NULL;
        ty_chain(cls, &ps, &r);
        for (L *n = names; n && ps; n = n->t, ps = ps->t) { Param *q = NEW(Param); q->name = (const char *)n->h; q->ty = (Ty *)ps->h; qs = cons(q, qs); }
        if (names) body = t_lam(lrev(qs), body);
        return t_asc(elaborate(c, env, body), cls);
      }
      return t_asc(elaborate(c, env, t->body), t->ty);
    }
    default: return t;
  }
}
/* every use of `unknown` in the definition of `name` names it by its literal */
static void placeholders(Checker *c, const char *name, Term *t) {
  Term *a = applied_to(t, "unknown");
  if (a) { if (!names_it(c, name, str_literal(a))) mismatch(c, name, "unknown"); return; }
  switch (t->tag) {
    case T_VAR: if (!strcmp(t->s, "unknown")) mismatch(c, name, "unknown"); return;
    case T_APP: placeholders(c, name, t->f); for (L *x = t->args; x; x = x->t) placeholders(c, name, (Term *)x->h); return;
    case T_LAM: case T_QUOTE: placeholders(c, name, t->body); return;
    default: return;
  }
}
/* a set-builder over a class of codes, with its statement about the symbol: (setbᴰ record name text guard symbol statement) */
int is_setb(Term *t) { return t->tag == T_APP && t->f->tag == T_VAR && !strcmp(t->f->s, "setbᴰ") && llen(t->args) == 6; }
/* is `name` a free parameter, or a program symbol whose value needs the value of one? */
int needs_free(Checker *c, const char *name) {
  if (is_free(c, name)) return 1;
  int *b = (int *)hget(c->taint, name);
  if (b) return *b;
  return hhas(c->raw_taint, name);
}
/* does the (checked) term t mention a free parameter (or a symbol that needs one) — outside quoted statements?  bound: a hash of names */
int mentions(Checker *c, Term *t, Hash *bound) {
  switch (t->tag) {
    case T_VAR: return !hhas(bound, t->s) && needs_free(c, t->s);
    case T_APP:
      if (is_setb(t)) {                      /* (the statement about the symbol of a set-builder is a code) */
        for (L *a = ltake(4, t->args); a; a = a->t) if (mentions(c, (Term *)a->h, bound)) return 1;
        return 0;
      }
      if (mentions(c, t->f, bound)) return 1;
      for (L *a = t->args; a; a = a->t) if (mentions(c, (Term *)a->h, bound)) return 1;
      return 0;
    case T_LAM: {
      Hash *bd = hcopy(bound);
      for (L *p = t->ps; p; p = p->t) hset(bd, ((Param *)p->h)->name, bd);
      return mentions(c, t->body, bd);
    }
    default: return 0;
  }
}
int is_prop(Checker *c, Ty *t) { return ty_eq(norm(c, t), prop_ty); }
L *sigs_of(Checker *c, const char *n) { return (L *)hget(c->sigs, n); }

/* ------------------------------------------------------------------ declarations and facts */
void declare(Checker *c, const char *name, Ty *t) {
  L *ps; Ty *r;
  ty_chain(t, &ps, &r);
  if (ty_eq(r, kk("𝒦"))) {
    Buf *fixed = bnew();
    for (L *p = ps; p; p = p->t) {
      int is = ty_is_k((Ty *)p->h, STATIC_KIND);
      if (!is && !ty_is_k((Ty *)p->h, "𝒦")) class_err(scat(name, ": a class constructor takes classes and static parameters only"));
      baddc(fixed, is ? '1' : '0');
    }
    if (strchr(bstr(fixed), '1')) hset(c->statics, name, bstr(fixed));
    int *n = NEW(int); *n = llen(ps);
    hset(c->classes, name, n);
  } else if (ty_eq(r, kk("𝒮"))) hset(c->formers, name, c);
  else {
    wf(c, t);
    L *old = (L *)hget(c->sigs, name);
    int dup = 0;
    for (L *o = old; o; o = o->t) if (ty_eq((Ty *)o->h, t)) dup = 1;
    hset(c->sigs, name, dup ? old : lappend(old, l1(t)));
  }
}
static void reindex(Checker *c) {
  L *idx = NULL;
  for (L *f = c->facts; f; f = f->t) {
    L *pr = (L *)f->h;
    Ty *k = norm(c, (Ty *)pr->h);
    IdxEnt *found = NULL;
    for (L *l = idx; l; l = l->t) if (ty_eq(((IdxEnt *)l->h)->k, k)) found = (IdxEnt *)l->h;
    if (found) found->supers = lappend(found->supers, l1(pr->t->h));
    else { IdxEnt *e = NEW(IdxEnt); e->k = k; e->supers = l1(pr->t->h); idx = lappend(idx, l1(e)); }
  }
  c->fact_idx = idx;
}
static void fact(Checker *c, Term *term) {
  if (term->tag == T_APP && term->f->tag == T_VAR && hhas(c->formers, term->f->s)) {
    const char *h = term->f->s;
    L *args = term->args;
#define ARG(i) (lnth(args, i) && llen(args) > (i) ? (Term *)lnth(args, i) : (parse_err("Prelude.!!: index too large"), (Term *)NULL))
    if (!strcmp(h, "⊆") || !strcmp(h, "≣")) {
      Term *a0 = ARG(0), *b0 = ARG(1);
      Ty *a = term_to_type(a0), *b = term_to_type(b0);
      wf(c, a); wf(c, b);
      if (!strcmp(h, "⊆")) { c->facts = lappend(c->facts, l1(l2(a, b))); reindex(c); }
      else {
        if (a->tag == TY_K && !a->args) { hset(c->eqs, a->name, b); reindex(c); }
        else parse_err("class equation: left side must be an atomic class");
      }
      return;
    }
    if (!strcmp(h, "↗")) {
      if (args && ((Term *)args->h)->tag == T_VAR) {
        const char *n = ((Term *)args->h)->s;
        int *k = (int *)hget(c->classes, n);
        if ((k ? *k : 0) >= 1) hset(c->cov, n, c); else class_err(xfmt("covariant: %s is not a class constructor", n));
      } else class_err("covariant:  is not a class constructor");
      return;
    }
    if (!strcmp(h, "↪")) {
      if (args && ((Term *)args->h)->tag == T_VAR) {
        const char *f = ((Term *)args->h)->s;
        if (hhas(c->sigs, f)) c->coercions = lappend(c->coercions, l1((void *)f)); else class_err(xfmt("coercion %s is not declared", f));
      } else class_err("coercion  is not declared");
      return;
    }
    if (!strcmp(h, "⊩")) {
      if (!args || ((Term *)args->h)->tag != T_VAR || !hhas(c->sigs, ((Term *)args->h)->s)) class_err("a class record is registered by its name, after its declaration");
      c->instances = lappend(c->instances, l1((void *)((Term *)args->h)->s));
      return;
    }
    class_err(scat("unknown statement ", h));
#undef ARG
  }
  class_err(scat("not a declared statement: ", repr_term(term)));
}

/* ------------------------------------------------------------------ terms */
typedef struct NameTy { const char *name; Ty *ty; } NameTy;
static L *entries_for(Checker *c, const char *hd) {
  L *names = (L *)hget(c->overloads, hd);
  if (!names) names = l1((void *)hd);
  L *out = NULL;
  for (L *n = names; n; n = n->t) {
    if (!hhas(c->sigs, (const char *)n->h)) {
      if (hhas(c->refused, (const char *)n->h)) class_err(xfmt("the declaration of %s is refused, so it has no value here", (const char *)n->h));
      class_err(scat("undeclared symbol ", (const char *)n->h));
    }
    for (L *e = sigs_of(c, (const char *)n->h); e; e = e->t) { NameTy *nt = NEW(NameTy); nt->name = (const char *)n->h; nt->ty = (Ty *)e->h; out = cons(nt, out); }
  }
  return lrev(out);
}
static TyTerm *mktyterm(Ty *ty, Term *term) { TyTerm *t = NEW(TyTerm); t->ty = ty; t->term = term; return t; }
static char *classes_of(L *args) {          /* of TyTerm* */
  L *as = NULL;
  for (L *a = args; a; a = a->t) as = cons(show_type(((TyTerm *)a->h)->ty), as);
  return sjoin(lrev(as), ", ");
}
/* What is known about the subterms of the definition being checked: the class and the checked form of a subterm (or the message of its error), for the
   class that is wanted of it.  An application whose arguments do not determine their classes asks for them again with the class it expects; without a memo
   the work would double with every level of nesting. */
typedef struct Known { Term *t; L *loc; Ty *want; TyTerm res; const char *err; struct Known *next; } Known;
enum { MEMO = 4096 };
static Known *memo[MEMO];
static int memo_on = 0, memo_used = 0;
static void memo_start(void) { if (memo_used) memset(memo, 0, sizeof memo); memo_used = 0; memo_on = 1; }
static void memo_stop(void) { if (memo_used) memset(memo, 0, sizeof memo); memo_used = 0; memo_on = 0; }
static TyTerm infer(Checker *c, L *loc, Term *t, Ty *want);
/* the arguments of functions that raise a class error: 1, or 0 and the message */
static int try_infer(Checker *c, L *loc, Term *t, Ty *want, TyTerm *out, const char **emsg) {
  Handler hd;
  if (TRY(hd)) { *out = infer(c, loc, t, want); ENDTRY(hd); return 1; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  *emsg = cur_err.msg;
  return 0;
}
static int try_synth(Checker *c, L *loc, Term *t, Ty *want, TyTerm *out, const char **emsg) {
  const char *e = NULL;
  if (!memo_on || (t->tag != T_APP && t->tag != T_LAM)) {
    if (try_infer(c, loc, t, want, out, &e)) return 1;
    if (emsg) *emsg = e;
    return 0;
  }
  size_t slot = ((size_t)t >> 4) % MEMO;
  Known *k = memo[slot];
  while (k && !(k->t == t && k->loc == loc && (k->want == want || (k->want && want && ty_eq(k->want, want))))) k = k->next;
  if (!k) {
    k = NEW(Known); k->t = t; k->loc = loc; k->want = want;
    if (!try_infer(c, loc, t, want, &k->res, &e)) k->err = e;
    k->next = memo[slot]; memo[slot] = k; memo_used = 1;
  }
  if (k->err) { if (emsg) *emsg = k->err; return 0; }
  *out = k->res;
  return 1;
}
TyTerm synthw(Checker *c, L *loc, Term *t, Ty *want) {
  TyTerm r; const char *e;
  if (!memo_on || (t->tag != T_APP && t->tag != T_LAM)) return infer(c, loc, t, want);
  if (!try_synth(c, loc, t, want, &r, &e)) class_err(e);
  return r;
}
static Term *try_instance(Checker *c, Ty *want, const char **emsg) {
  Handler hd;
  if (TRY(hd)) { Term *x = instance(c, want); ENDTRY(hd); return x; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  if (emsg) *emsg = cur_err.msg;
  return NULL;
}
static const char *best_coercion(Checker *c, Ty *p, Ty *a_ty, Subst *s, Subst **s_out) {
  const char *bn = NULL; Ty *bcr = NULL; Subst *bs = NULL;
  for (L *cn = c->coercions; cn; cn = cn->t) {
    for (L *ce = sigs_of(c, (const char *)cn->h); ce; ce = ce->t) {
      L *cps; Ty *cr;
      ty_chain((Ty *)ce->h, &cps, &cr);
      if (llen(cps) != 1 || !leq(c, a_ty, (Ty *)cps->h)) continue;
      Subst *s1 = do_match(c, p, cr, s, M_POS);
      if (s1 && (!bn || leq(c, cr, bcr))) { bn = (const char *)cn->h; bcr = cr; bs = s1; }
    }
  }
  if (!bn) return NULL;
  *s_out = bs;
  return bn;
}
static Term *quoted_op(Term *t) { return t->tag == T_QUOTE && t->body->tag == T_APP && t->body->f->tag == T_VAR ? t->body : NULL; }
/* a set { a, b, … } of numbers where a finite set, Set α, is expected; a finite set or a mapping where a larger class of them is */
static Term *finite_set(Checker *c, Ty *p, Ty *got, Term *term, Subst **s) {
  Ty *g = norm(c, got);
  if (ty_is_k(g, "Set") || ty_is_k(g, "Map")) {
    if (!c->widen) return NULL;
    Ty *w = apply_subst(p, *s, 0);
    return w->tag != TY_K || has_var(w) ? NULL : fit(c, term, got, w);
  }
  Ty *d = set_elem(c, got);
  Term *q = quoted_op(term);
  if (!d || !q || !is_enum_op(q->f->s)) return NULL;
  Ty *p1 = norm(c, p);
  Subst *s1 = ty_is_k(p1, "Set") ? do_match(c, (Ty *)p1->args->h, d, *s, M_POS) : NULL;
  if (!s1) return NULL;
  Term *x = fit(c, term, got, apply_subst(p, s1, 0));
  if (x) *s = s1;
  return x;
}
typedef struct TryRes { Ty *ty; L *args; int cost; } TryRes;
/* the application of a function of class t to the arguments (TyTerm*), under a substitution, with the records that stand in front of them */
static int free_truth(Checker *c, Term *t, Ty *got);
static TryRes *apply_with(Checker *c, L *recs, Ty *t, L *args, Subst *s) {
  int cost = 0; L *nw = NULL;
  for (L *a = args; a; a = a->t) {
    TyTerm *tt = (TyTerm *)a->h;
    Ty *nt = norm(c, t);
    if (!(ty_is_k(nt, ARROW) && llen(nt->args) == 2)) return NULL;
    Ty *p = (Ty *)nt->args->h;
    Subst *s1 = do_match(c, p, tt->ty, s, M_POS);
    if (s1) { s = s1; nw = cons(tt->term, nw); }
    else {
      const char *cname = best_coercion(c, p, tt->ty, s, &s1);
      if (cname && !strcmp(cname, "decideⱽ") && free_truth(c, tt->term, tt->ty)) {
        const char *x = c_hum_name(c, base_name(tt->term->s));
        c->why = xfmt("%s is a verdict, which may be undetermined, and here a truth value is needed:  %s == true  is one", x, x);
        return NULL;
      }
      if (cname) {
        s = s1; cost += coercion_cost(cname);
        nw = cons(is_prop(c, p) && free_truth(c, tt->term, tt->ty) ? t_quote(tt->term, NULL) : app_s(cname, l1(tt->term)), nw);
      }
      else {
        Term *x = finite_set(c, p, tt->ty, tt->term, &s);
        if (!x) return NULL;
        nw = cons(x, nw); cost++;
      }
    }
    t = (Ty *)nt->args->t->h;                /* the class variables stay open: later arguments may still widen them (join) */
  }
  L *front = NULL;
  for (L *r = recs; r; r = r->t) {
    if (args && !bound_vars((Ty *)r->h, s)) { c->why = "the class of the result is not determined by the arguments: say it with  in"; return NULL; }
    Term *x = try_instance(c, apply_subst((Ty *)r->h, s, 1), &c->why);
    if (!x) return NULL;
    front = cons(x, front);
  }
  TryRes *res = NEW(TryRes);
  res->ty = apply_subst(t, s, 1); res->args = lappend(lrev(front), lrev(nw)); res->cost = cost;
  return res;
}
/* apply a class `entry` to args: the result class, the new args and the cost, or NULL */
static TryRes *try_apply(Checker *c, Ty *entry, L *args, Ty *want) {
  Ty *rest;
  L *recs = implicit(entry, &rest);
  int open = 0;
  for (L *r = recs; r; r = r->t) if (has_var((Ty *)r->h)) open = 1;
  if (want && open) {                        /* the class that the result is declared to have goes first:  of_int(1) in Zmod(5) */
    Ty *r = result_after(rest, llen(args));
    Subst *s = r ? do_match(c, r, want, subst_empty(), M_EQ) : NULL;
    TryRes *got = s ? apply_with(c, recs, rest, args, s) : NULL;
    if (got) return got;
  }
  return apply_with(c, recs, rest, args, subst_empty());
}
typedef struct Cand { const char *name; Ty *entry; TryRes *res; int general; } Cand;
typedef struct Resolved { const char *name; Ty *ty; L *args; } Resolved;
static Cand *mkcand(const char *name, Ty *entry, TryRes *res, int general) { Cand *cd = NEW(Cand); cd->name = name; cd->entry = entry; cd->res = res; cd->general = general; return cd; }
static int more_specific(Checker *c, Cand *x, Cand *y, int nargs) {
  L *p1, *p2; Ty *r;
  ty_chain(x->entry, &p1, &r);
  ty_chain(y->entry, &p2, &r);
  for (int i = 0; i < nargs && p1 && p2; i++, p1 = p1->t, p2 = p2->t) if (!leq(c, (Ty *)p1->h, (Ty *)p2->h)) return 0;
  return 1;
}
/* two sets of different kinds as the operands of one operation or relation, made to be of one kind; NULL when they need not or cannot be */
static L *one_kind(Checker *c, const char *hd, L *args) {
  if (llen(args) != 2) return NULL;
  TyTerm *x = (TyTerm *)args->h, *y = (TyTerm *)args->t->h;
  Ty *m = norm(c, x->ty), *n = norm(c, y->ty);
  if (m->tag != TY_K || n->tag != TY_K) return NULL;
  int word = one_of(starts_with(hd, "hum:") ? hd + 4 : hd, set_words);
  Term *a = x->term, *b = y->term; Ty *ta = x->ty, *tb = y->ty;
  if (word && ty_is_k(m, "Set") && ty_is_k(n, "Dset") && leq(c, (Ty *)m->args->h, (Ty *)n->args->h)) { ta = tb; a = fit(c, a, x->ty, tb); }      /* a finite set with a definition set: both are definition sets */
  else if (!strcmp(hd, "hum:member") && ty_is_k(n, "Set") && domain(c, ta) >= 0 && leq(c, (Ty *)n->args->h, ta) && !leq(c, ta, (Ty *)n->args->h)) {
    tb = set_of(ta); b = fit(c, b, y->ty, tb);             /* is a number an element of a finite set of another number class: a statement about its elements */
  } else if (word && ty_is_k(m, "Cls") && ty_is_k(n, "Set")) { ta = tb; a = fit(c, a, x->ty, tb); }      /* a finite set with { 1, 2 }, which has no declared class: both are finite sets */
  else if (word && ty_is_k(m, "Set") && ty_is_k(n, "Cls")) { tb = ta; b = fit(c, b, y->ty, ta); }
  else return NULL;
  return a && b ? l2(mktyterm(ta, a), mktyterm(tb, b)) : NULL;
}
/* a symbol as it is written in a message: a human name without the mark of its notation (hum:prefix not -> not) */
static const char *spoken(const char *s) {
  if (starts_with(s, "hum:")) s += 4;
  return starts_with(s, "prefix ") ? s + 7 : s;
}
static Resolved resolve_app(Checker *c, const char *hd, L *args, Ty *want) {
  L *again = one_kind(c, hd, args);
  if (again) return resolve_app(c, hd, again, NULL);
  L *ents = entries_for(c, hd), *cands = NULL;
  c->why = NULL;
  /* the declarations that hold for every class with a record are tried when no other one accepts the arguments, and then a finite set or a mapping
     is taken for the element of a larger class */
  for (int pass = 0; pass < 4 && !cands; pass++) {
    c->widen = pass >= 2;
    for (L *e = ents; e; e = e->t) {
      NameTy *nt = (NameTy *)e->h;
      Ty *rest;
      int general = implicit(nt->ty, &rest) != NULL;
      if (general != (pass & 1)) continue;
      TryRes *r = try_apply(c, nt->ty, args, want);
      if (r) cands = cons(mkcand(nt->name, rest, r, general), cands);
    }
  }
  c->widen = 0;
  if (!cands && args && is_record_class(((TyTerm *)args->h)->ty))      /* the records are given explicitly */
    for (L *e = ents; e; e = e->t) {
      NameTy *nt = (NameTy *)e->h;
      TryRes *r = apply_with(c, NULL, nt->ty, args, subst_empty());
      Ty *rest;
      if (r) cands = cons(mkcand(nt->name, nt->ty, r, implicit(nt->ty, &rest) != NULL), cands);
    }
  cands = lrev(cands);
  /* a declaration that takes all its arguments goes before one that waits for more */
  L *full = NULL;
  for (L *l = cands; l; l = l->t) if (!ty_is_k(norm(c, ((Cand *)l->h)->res->ty), ARROW)) full = cons(l->h, full);
  if (full) cands = lrev(full);
  if (!cands) {
    if (c->why) class_err(c->why);
    L *es = NULL;
    for (L *e = ents; e; e = e->t) es = cons(xfmt("%s ∶ %s", ((NameTy *)e->h)->name, show_type(((NameTy *)e->h)->ty)), es);
    class_err(xfmt("no declaration of %s accepts (%s);  candidates: %s", spoken(hd), classes_of(args), sjoin(lrev(es), ", ")));
  }
  int mn = ((Cand *)cands->h)->res->cost, general = 1;
  for (L *l = cands; l; l = l->t) if (((Cand *)l->h)->res->cost < mn) mn = ((Cand *)l->h)->res->cost;
  L *least = NULL;
  for (L *l = cands; l; l = l->t) if (((Cand *)l->h)->res->cost == mn) { least = cons(l->h, least); general &= ((Cand *)l->h)->general; }
  least = lrev(least);
  /* among the declarations for every class with a record the first of the doc 2 row is taken:  A * B  of square matrices is the ring's */
  if (general) least = l1(least->h);
  L *best = NULL;
  int nargs = llen(args);
  for (L *x = least; x; x = x->t) {
    int all = 1;
    for (L *y = least; y && all; y = y->t) all = more_specific(c, (Cand *)x->h, (Cand *)y->h, nargs);
    if (all) best = cons(x->h, best);
  }
  L *pool = best ? lrev(best) : least;
  if (llen(best) != 1) {
    Cand *a = (Cand *)pool->h;
    for (L *l = pool->t; l; l = l->t) {
      Cand *b = (Cand *)l->h;
      if (!strcmp(a->name, b->name) && ty_eq(a->res->ty, b->res->ty)) continue;
      L *ms = NULL;
      for (L *m = least; m; m = m->t) ms = cons(xfmt("%s ∶ %s", ((Cand *)m->h)->name, show_type(((Cand *)m->h)->entry)), ms);
      class_err(xfmt("ambiguous use of %s: %s", spoken(hd), sjoin(lrev(ms), "; ")));
    }
  }
  Cand *cd = (Cand *)pool->h;
  Resolved r = { cd->name, cd->res->ty, cd->res->args };
  return r;
}
/* resolve_app; 0 and the message when it fails */
static int resolved(Checker *c, const char *h, L *args, Ty *want, Resolved *r, const char **emsg) {
  Handler hd;
  if (TRY(hd)) { *r = resolve_app(c, h, args, want); ENDTRY(hd); return 1; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  if (emsg) *emsg = cur_err.msg;
  return 0;
}
static int try_entries(Checker *c, const char *h, L **out) {
  Handler hd;
  if (TRY(hd)) { *out = entries_for(c, h); ENDTRY(hd); return 1; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  return 0;
}
/* the arguments of h with their classes.  An argument whose class it does not determine itself (zmod(3), []) gets the one that the declaration of h
   expects, given the class of the result and those of the other arguments.  got: TyTerm*, NULL for an argument without a class; NULL: not possible */
static L *directed_args(Checker *c, L *loc, const char *h, L *raw, L *got, Ty *want) {
  L *ents;
  if (!try_entries(c, h, &ents)) return NULL;
  for (L *e = ents; e; e = e->t) {
    Ty *rest, *res;
    implicit(((NameTy *)e->h)->ty, &rest);
    L *ps;
    ty_chain(rest, &ps, &res);
    Subst *s = subst_empty();
    Ty *r = result_after(rest, llen(raw));
    if (want && r) { s = do_match(c, r, want, s, M_EQ); if (!s) continue; }
    if (llen(ps) < llen(raw)) continue;
    L *known = NULL; int missing = 0;       /* the arguments that determine their class and fit, then the others */
    L *p = ps;
    for (L *g = got; g; g = g->t, p = p->t) {
      Subst *s1 = g->h ? do_match(c, (Ty *)p->h, ((TyTerm *)g->h)->ty, s, M_POS) : NULL;
      if (s1) s = s1; else missing = 1;
      known = cons(s1 ? g->h : NULL, known);
    }
    if (!missing) continue;
    L *out = NULL, *k = lrev(known), *a = raw;
    for (p = ps; k; k = k->t, p = p->t, a = a->t) {
      TyTerm *x = (TyTerm *)k->h;
      if (!x) {
        Ty *cl = apply_subst((Ty *)p->h, s, 0);
        if (!bound_vars((Ty *)p->h, s) || has_empty(cl)) break;
        x = NEW(TyTerm);
        if (!try_synth(c, loc, (Term *)a->h, cl, x, NULL)) break;
      }
      out = cons(x, out);
    }
    if (llen(out) == llen(raw)) return lrev(out);
  }
  /* the result may still go through a coercion:  z == zmod(3)  is a truth value, declared to be a statement */
  return want ? directed_args(c, loc, h, raw, got, NULL) : NULL;
}
/* why  x in C |-> e  among these terms is no function: x has a value in its scope, so it is a maplet (docs/spec Definition 16.3) */
static const char *entry_hint(L *ts) {
  for (L *x = ts; x; x = x->t) {
    Term *t = (Term *)x->h;
    if (t->tag != T_APP || t->f->tag != T_VAR || strcmp(t->f->s, "hum:maplet")) continue;
    Term *k = (Term *)t->args->h;
    if (k->tag != T_ASC || k->body->tag != T_VAR) continue;
    const char *n = k->body->s;
    return xfmt(";  %s has a value here, so  %s in … |-> …  is an entry of a mapping with the key %s, not a function: give the binder another name", n, n, n);
  }
  return "";
}
/* the arguments of an application with their classes; the class that the result is declared to have goes down to the arguments, when they do not give
   it themselves */
static L *arguments(Checker *c, L *loc, Term *t, const char *h, Ty *want) {
  L *got = NULL;
  const char *first = NULL, *e;
  for (L *a = t->args; a; a = a->t) {
    TyTerm *x = NEW(TyTerm);
    if (!try_synth(c, loc, (Term *)a->h, NULL, x, &e)) { x = NULL; if (!first) first = e; }
    got = cons(x, got);
  }
  got = lrev(got);
  int undetermined = first != NULL;
  if (!undetermined && want && h) {
    Resolved r;
    undetermined = !resolved(c, h, got, want, &r, NULL) || !fit(c, app_s(h, r.args), r.ty, want);
  }
  if (undetermined && h) { L *args = directed_args(c, loc, h, t->args, got, want); if (args) return args; }
  if (first) class_err(scat(first, entry_hint(l1(t))));
  return got;
}
/* the arguments of a quantifier  (Q (x ↦ φ) S …): the binder takes its class from the set S */
static L *quantified(Checker *c, L *loc, Term *t) {
  L *rest = NULL;
  for (L *a = t->args->t; a; a = a->t) { TyTerm *x = NEW(TyTerm); *x = synth(c, loc, (Term *)a->h); rest = cons(x, rest); }
  rest = lrev(rest);
  Ty *s = norm(c, ((TyTerm *)rest->h)->ty);
  Term *lam = (Term *)t->args->h, *b = lam->body;
  Param *q = (Param *)lam->ps->h, *p = NEW(Param);
  p->name = q->name; p->ty = q->ty ? q->ty : member_class(c, s);
  TyTerm *x = NEW(TyTerm);
  *x = synth(c, loc, t_lam(l1(p), ty_is_k(s, "𝔏") ? b : app_s("asⱽ", l1(b))));
  return cons(x, rest);
}
/* does the value of the (checked) term t depend on a symbol — a free parameter, or a name that a quantifier or a set-builder around t binds (bound:
   the names bound inside)?  (docs/spec Definition 13.3: such a term is a statement, not a verdict.)  A variable whose value is a statement or a set
   may contain one */
static int symbolic(Checker *c, L *loc, Term *t, L *bound) {
  switch (t->tag) {
    case T_VAR: {
      Ty *ty = loc_lookup(loc, t->s);
      if (ty) return is_prop(c, ty) || set_elem(c, ty) != NULL;
      return !lmem_str(t->s, bound) && (is_free(c, t->s) || hhas(c->raw_taint, t->s));
    }
    case T_APP:
      if (is_setb(t)) { for (L *a = ltake(4, t->args); a; a = a->t) if (symbolic(c, loc, (Term *)a->h, bound)) return 1; return 0; }
      if (t->f->tag == T_VAR && (!strcmp(t->f->s, "setb") || is_quantify(t->f->s)) && llen(t->args) == 2 && ((Term *)t->args->h)->tag == T_VAR)
        return symbolic(c, loc, (Term *)t->args->t->h, cons((void *)((Term *)t->args->h)->s, bound));
      if (symbolic(c, loc, t->f, bound)) return 1;
      for (L *a = t->args; a; a = a->t) if (symbolic(c, loc, (Term *)a->h, bound)) return 1;
      return 0;
    case T_LAM:
      for (L *p = t->ps; p; p = p->t) bound = cons((void *)((Param *)p->h)->name, bound);
      return symbolic(c, loc, t->body, bound);
    case T_QUOTE: return symbolic(c, loc, t->body, bound);
    default: return 0;
  }
}
static int has_quantifier(Term *t) {
  if (t->tag == T_VAR) return is_quantify(t->s);
  if (t->tag == T_LAM || t->tag == T_QUOTE) return has_quantifier(t->body);
  if (t->tag != T_APP) return 0;
  if (has_quantifier(t->f)) return 1;
  for (L *a = t->args; a; a = a->t) if (has_quantifier((Term *)a->h)) return 1;
  return 0;
}
int is_symbolic(Checker *c, Term *t) { return symbolic(c, NULL, t, NULL); }
int is_open(Checker *c, Term *t) { return symbolic(c, NULL, t, NULL) || has_quantifier(t); }
/* the raw term t with the free variable x renamed s */
static Term *renamed(Term *t, const char *x, const char *s) {
  L *as = NULL;
  switch (t->tag) {
    case T_VAR: return strcmp(t->s, x) ? t : t_var(s);
    case T_APP:
      for (L *a = t->args; a; a = a->t) as = cons(renamed((Term *)a->h, x, s), as);
      return t_app(renamed(t->f, x, s), lrev(as));
    case T_LAM:
      for (L *p = t->ps; p; p = p->t) if (!strcmp(((Param *)p->h)->name, x)) return t;
      return t_lam(t->ps, renamed(t->body, x, s));
    case T_ASC: return t_asc(renamed(t->body, x, s), t->ty);
    case T_EMBED: return t_embed(t->ps, renamed(t->body, x, s));
    default: return t;
  }
}
/* (forall x in S . φ) or (exists …) over a set S of numbers, as the statement that the quantifier over the class of its elements makes:
   ∀x. x ∈ S ⇒ φ, ∃x. x ∈ S ∧ φ.  The symbol x is registered when the definition has been read (c->pending), and it is read again */
static TyTerm over_set(Checker *c, L *loc, int universal, const char *x, Ty *d, Term *set, Term *body) {
  const char *s = known_symbol(c, x, d, 1);
  if (!s) { c->pending = lappend(c->pending, l1(l2((void *)x, d))); class_err(xfmt("the symbol %s is not registered", x)); }
  Term *member = app_s("hum:member", l2(t_var(s), set));
  return synth(c, loc, app_s(universal ? "∀Ω" : "∃Ω", l2(t_var(s), app_s(universal ? "⇒Ω" : "∧Ω", l2(member, renamed(body, x, s))))));
}
/* forall x in S . φ, exists x in S . φ over a set S of numbers: a statement when S is not written out, or when a symbol occurs; 0 otherwise.  Without a
   parameter the evaluation of the quantifier helps to decide it */
static int quantified_set(Checker *c, L *loc, int universal, Param *x, Term *body, Term *set, TyTerm *out) {
  TyTerm *st = NEW(TyTerm), *v = NEW(TyTerm);
  *st = synth(c, loc, set);
  Ty *n = norm(c, st->ty), *d = set_elem(c, n);
  if (ty_is_k(n, "𝔏") && domain(c, (Ty *)n->args->h) >= 0 && symbolic(c, loc, st->term, NULL))      /* the set of the elements of a list */
    return quantified_set(c, loc, universal, x, body, app_s("hum:enum", l1(set)), out);
  /* a finite set or a definition set: a statement when a symbol occurs in it or in the condition, else a verdict (lib/finset.imo) */
  int guarded = !d && (ty_is_k(n, "Set") || ty_is_k(n, "Dset"));
  if (guarded) d = (Ty *)n->args->h;
  if (!d || (domain(c, d) < 0 && !datum(c, d))) return 0;
  if (x->ty) d = x->ty;
  if (domain(c, d) < 0 && !datum(c, d)) return 0;
  Term *e = st->term->tag == T_QUOTE ? st->term->body : NULL;
  int written = e && e->tag == T_APP && e->f->tag == T_VAR && is_enum_op(e->f->s);
  Param *q = NEW(Param); q->name = x->name; q->ty = d;
  L *p = l1(q);
  int sym = symbolic(c, loc, st->term, NULL) || symbolic(c, loc, synth(c, loc, t_lam(p, body)).term, NULL);
  if ((written || guarded) && !sym) return 0;
  TyTerm statement = over_set(c, loc, universal, x->name, d, set, body);
  *out = statement;
  if (sym) return 1;
  *v = synth(c, loc, t_lam(p, app_s("asⱽ", l1(body))));
  Resolved r;
  if (resolved(c, universal ? "∀ᶜ" : "∃ᶜ", l2(v, st), NULL, &r, NULL)) { out->ty = prop_ty; out->term = app_s("refineᶜ", l2(statement.term, app_s(r.name, r.args))); }
  return 1;
}
/* the class of a function-like value that is a mapping, Map α β: its arguments */
static L *mapping(Checker *c, L *loc, const char *h) {
  Ty *t = loc_lookup(loc, h);
  if (!t && !loc_member(loc, h)) { L *sg = sigs_of(c, h); if (llen(sg) == 1) t = (Ty *)sg->h; }
  Ty *n = t ? norm(c, t) : NULL;
  return n && ty_is_k(n, "Map") ? n->args : NULL;
}
/* the application of a mapping to an argument (docs/spec Definition 9.4) */
static TyTerm apply_map(Checker *c, L *ab, Term *f, L *args) {
  Ty *a = (Ty *)ab->h, *b = (Ty *)ab->t->h;
  if (llen(args) != 1) class_err("a mapping is applied to one argument");
  TyTerm *x = (TyTerm *)args->h;
  Term *y = fit(c, x->term, x->ty, a);
  if (!y) class_err(xfmt("a mapping on %s is applied to an argument of class %s", show_type(a), show_type(x->ty)));
  Term *ra = record_of(c, a);
  TyTerm res = { b, app_s("apᴹ", cons(ra, l3(record_of(c, b), f, y))) };
  return res;
}
/* the symbol of an enumeration of elements of class d: elements of ℝ and ℝ[i] are compared by ≐ᴿ */
static const char *enum_name(Checker *c, Ty *d) { return d && d->tag != TY_F && !leq(c, d, num_ty) ? "enumᴿ" : "enum"; }
static int is_symbol(Checker *c, L *loc, L *nw) {
  Term *x = nw ? (Term *)nw->h : NULL;
  return x && x->tag == T_VAR && is_free(c, x->s) && !loc_member(loc, x->s);
}
/* the checked application (name new…) of class rt — marked as a quoted statement (class Ω), or as a set, when it is one */
static TyTerm statement_of(Checker *c, L *loc, const char *name, Ty *rt, L *nw) {
  if (!strcmp(name, "setbᴰ")) {              /* the statement about the symbol is written as a code, with the variables around the set-builder */
    Term *phi = (Term *)lnth(nw, llen(nw) - 1);
    TyTerm b = { rt, app_s(name, lappend(ltake(llen(nw) - 1, nw), l1(phi->tag == T_QUOTE ? phi : t_quote(phi, loc)))) };
    return b;
  }
  if (is_quantify(name)) {
    if (!is_symbol(c, loc, nw)) class_err("a quantifier binds a symbol:  forall x in <Class> . statement");
    TyTerm q = { rt, t_quote(app_s(name, nw), loc) };
    return q;
  }
  Ty *d = set_elem(c, rt);
  if (is_enum_op(name)) name = enum_name(c, d);
  if (is_set_op(name) || (d && hhas(c->program, name))) {      /* a set is its code, simplified as a statement is */
    if (!strcmp(name, "setb") && !is_symbol(c, loc, nw)) class_err("the first part of a set-builder is a symbol:  { x in <Class> | statement }");
    if (d && d->tag != TY_F) check_domain(c, d, "a set has its elements in");
    TyTerm set = { rt, t_quote(app_s(name, nw), loc) };
    return set;
  }
  Term *app_t = app_s(name, nw);
  Hash *bound = hnew();
  for (L *l = loc; l; l = l->t) hset(bound, ((LocEnt *)l->h)->name, bound);
  Ty *r = norm(c, rt);
  TyTerm res;
  if ((!strcmp(name, "label_cls") || !strcmp(name, "dom_cls")) && llen(nw) >= 4) {      /* the label of a set of numbers: its guard is the statement  ξ ∈ S */
    Term *set = (Term *)lnth(nw, 2);
    Ty *k = class_of(c, set, loc), *e = k ? set_elem(c, k) : NULL;
    const char *x = "ξ′";
    Param *p = NEW(Param); p->name = x; p->ty = e;
    Term *member = t_quote(app_s("∈ᶜ", l2(t_var(x), set)), loc_insert(loc, x, e ? e : ty_f()));
    res.ty = rt;
    res.term = app_s(!strcmp(name, "label_cls") ? "label_in" : "dom_in", lappend(ltake(2, nw), cons(t_lam(l1(p), app_s("truthⱽ", l1(member))), ldrop(2, nw))));
    return res;
  }
  /* coerced: a statement with a parameter where a truth value or a verdict is expected has none, so the application is a statement too */
  int truth = ty_eq(r, prop_ty) || ty_eq(r, bool_ty), verdict = ty_is_k(r, "Verdict"), stated = 0;
  /* a statement about its real arguments is read, not evaluated: their names decide less than their terms */
  if ((truth || verdict) && hhas(c->states, name) && !loc_member(loc, name) && of_reals(c, name)) stated = 1;
  if ((one_of(name, rel_r) && llen(nw) == 2) || (is_conn_o(name) && is_prop(c, rt))) stated = 1;
  for (L *a = nw; a && truth && !stated; a = a->t) stated = mentions(c, (Term *)a->h, bound) || ((conditional((Term *)a->h) || coerced((Term *)a->h)) && symbolic(c, loc, (Term *)a->h, NULL));
  if (verdict && strcmp(name, "asⱽ") && strcmp(name, "truthⱽ")) for (L *a = nw; a && !stated; a = a->t) stated = symbolic(c, loc, (Term *)a->h, NULL);
  if (stated) {
    res.ty = prop_ty; res.term = t_quote(app_t, loc);
  } else { res.ty = rt; res.term = app_t; }
  return res;
}
static int join_list(Checker *c, L *loc, Term *t, TyTerm *out);
static int is_cons(Term *t, L *loc) {
  return t->tag == T_APP && llen(t->args) == 2 && t->f->tag == T_VAR && (!strcmp(t->f->s, "∷") || !strcmp(t->f->s, "hum:cons")) && !loc_member(loc, t->f->s);
}
static int is_nil(Term *t) { return t->tag == T_VAR && (!strcmp(t->s, "⊘") || !strcmp(t->s, "hum:nil")); }
static Term *cons_list(L *items, Term *end) { for (L *x = lrev(items); x; x = x->t) end = app_s("∷", l2(x->h, end)); return end; }
/* the terms of els made to fit the class of elements d (NULL: one of them does not fit) */
typedef struct Part { Ty *d, *ty; Term *term; } Part;          /* a part of a set term: the class of its elements, its class, the term */
static int fit_parts(Checker *c, L *els, Ty *d, int sets, L **out) {
  L *nw = NULL;
  for (L *e = els; e; e = e->t) {
    Part *p = (Part *)e->h;
    Term *x = fit(c, p->term, p->ty, sets && set_elem(c, p->ty) ? set_of(d) : d);
    if (!x) return 0;
    nw = cons(x, nw);
  }
  *out = lrev(nw);
  return 1;
}
/* one class D that all the parts of a set term fit, and the terms made to fit; NULL when there is none.  The candidates are the classes of the
   parts, in their order, and the least class that contains them all.  sets: a part that is a set shall have the class Cls D */
/* the size of a class with a part that is not known (the elements of an empty set), 0 for a known class */
static int size_of(Ty *t, int *open) {
  int n = 1;
  if (t->tag == TY_F) *open = 1;
  if (t->tag == TY_K) for (L *a = t->args; a; a = a->t) n += size_of((Ty *)a->h, open);
  return n;
}
static int open_size(Ty *t) { int open = 0, n = size_of(t, &open); return open ? n : 0; }
static Ty *common(Checker *c, L *els, int sets, L **out) {
  L *ds = NULL;
  for (L *e = els; e; e = e->t) {
    Ty *d = ((Part *)e->h)->d;
    int dup = d->tag == TY_F;
    for (L *x = ds; x; x = x->t) if (ty_eq((Ty *)x->h, d)) dup = 1;
    if (!dup) ds = lappend(ds, l1(d));
  }
  L *order = NULL;                            /* a truth value is a verdict, a verdict no truth value: the statements and the verdicts go first;  Set ⊥, the class of {}, is every class of sets */
  for (int k = 0; k < 3; k++) for (L *x = ds; x; x = x->t) if (!open_size((Ty *)x->h) && (ty_eq((Ty *)x->h, bool_ty) ? 2 : ty_is_k((Ty *)x->h, "Verdict") ? 1 : 0) == k) order = cons(x->h, order);
  int most = 0;
  for (L *x = ds; x; x = x->t) if (open_size((Ty *)x->h) > most) most = open_size((Ty *)x->h);
  for (int k = most; k > 0; k--) for (L *x = ds; x; x = x->t) if (open_size((Ty *)x->h) == k) order = cons(x->h, order);
  ds = lrev(order);
  Ty *whole = ds ? (Ty *)ds->h : NULL;
  for (L *x = ds ? ds->t : NULL; x && whole; x = x->t) whole = join(c, whole, (Ty *)x->h);
  for (L *x = whole ? lappend(ds, l1(whole)) : ds; x; x = x->t) if (fit_parts(c, els, (Ty *)x->h, sets, out)) return (Ty *)x->h;
  return NULL;
}
static Part *mkpart(Ty *d, Ty *ty, Term *term) { Part *p = NEW(Part); p->d = d; p->ty = ty; p->term = term; return p; }
/* the arguments (TyTerm*) of an operation on sets (α ∈ S, S ∪ T, …) made to have one class of elements, those of a function with one declaration
   made to fit its classes; NULL when no argument is a set, or that is not possible */
static L *join_sets(Checker *c, const char *hd, L *args) {
  int any = 0, op = 0;
  for (L *a = args; a; a = a->t) if (set_elem(c, ((TyTerm *)a->h)->ty)) any = 1;
  L *ents, *out = NULL;
  if (!any || !try_entries(c, hd, &ents)) return NULL;
  for (L *e = ents; e; e = e->t) if (is_set_op(((NameTy *)e->h)->name)) op = 1;
  if (op) {
    L *els = NULL, *nw;
    for (L *a = args; a; a = a->t) { TyTerm *x = (TyTerm *)a->h; Ty *d = set_elem(c, x->ty); els = cons(mkpart(d ? d : norm(c, x->ty), x->ty, x->term), els); }
    Ty *d = common(c, lrev(els), 1, &nw);
    if (!d) return NULL;
    for (L *a = args; a; a = a->t, nw = nw->t) out = cons(mktyterm(set_elem(c, ((TyTerm *)a->h)->ty) ? set_of(d) : d, (Term *)nw->h), out);
    return lrev(out);
  }
  L *ps; Ty *r;
  ty_chain(((NameTy *)ents->h)->ty, &ps, &r);
  if (llen(ents) != 1 || llen(ps) < llen(args)) return NULL;
  L *p = ps;
  for (L *a = args; a; a = a->t, p = p->t) if (has_var((Ty *)p->h)) return NULL;
  p = ps;
  for (L *a = args; a; a = a->t, p = p->t) {
    TyTerm *x = (TyTerm *)a->h;
    Term *y = fit(c, x->term, x->ty, (Ty *)p->h);
    if (!y) return NULL;
    out = cons(mktyterm((Ty *)p->h, y), out);
  }
  return lrev(out);
}
/* { a, b, … } whose elements meet in one class; 0 for a list that is not written out */
static int enumeration(Checker *c, L *loc, L *args, Ty *want, TyTerm *out) {
  if (llen(args) != 1) return 0;
  L *items = NULL, *nw, *cs = NULL; Term *tl = (Term *)args->h;
  for (; is_cons(tl, loc); tl = (Term *)tl->args->t->h) {
    TyTerm x; const char *e;
    if (!try_synth(c, loc, (Term *)tl->args->h, NULL, &x, &e)) {
      Ty *d = want ? member_class(c, want) : NULL;
      if (!d) class_err(e);
      x = synthw(c, loc, (Term *)tl->args->h, d);
    }
    Ty *d = set_elem(c, x.ty);
    if (d) {                                 /* the elements of a set of sets are finite sets */
      Ty *s = ty_k("Set", l1(d));
      Term *y = fit(c, x.term, x.ty, s);
      if (!y) class_err(xfmt("an element of a set is a finite set, not %s", show_type(x.ty)));
      x.ty = s; x.term = y;
    }
    items = cons(mkpart(norm(c, x.ty), x.ty, x.term), items);
  }
  items = lrev(items);
  if (!items || !is_nil(tl)) return 0;
  Ty *d = want ? member_class(c, want) : NULL;       /* the elements of a set of a declared class of codes:  {true} in Cls(Verdict) */
  if (d && (has_var(d) || !guarded(c, d))) d = NULL;
  nw = NULL;
  for (L *x = items; d && x; x = x->t) { Part *p = (Part *)x->h; Term *y = fit(c, p->term, p->ty, d); if (y) nw = cons(y, nw); else d = NULL; }
  if (d) nw = lrev(nw); else d = common(c, items, 0, &nw);
  if (!d) {
    for (L *x = items; x; x = x->t) cs = cons(show_type(((Part *)x->h)->ty), cs);
    class_err(scat("the elements of a set have one class, not ", sjoin(lrev(cs), ", ")));
  }
  Term *l = cons_list(nw, t_var("⊘"));
  if (guarded(c, d)) { out->ty = ty_k("Set", l1(d)); out->term = app_s("to_set", l2(record_of(c, d), l)); }      /* over a class of codes: a value of Set */
  else *out = statement_of(c, loc, "enum", set_of(d), l1(l));
  return 1;
}

TyTerm synth(Checker *c, L *loc, Term *t) { return synthw(c, loc, t, NULL); }
/* the class of the raw term t, and the checked term.  want: the class that it is declared to have, if that is known (else NULL): it fixes the class of
   a result like zmod(7), whose arguments do not determine it */
static TyTerm infer(Checker *c, L *loc, Term *t, Ty *want) {
  TyTerm res;
  switch (t->tag) {
    case T_NUM: res.ty = num_class(t->s); res.term = t; return res;
    case T_CHR: res.ty = kk("𝕮"); res.term = t; return res;
    case T_STR: res.ty = kk("𝕊"); res.term = t; return res;
    case T_VAR: {
      Ty *ty = loc_lookup(loc, t->s), *rest;
      if (ty) { res.ty = ty; res.term = t; return res; }
      L *ents = entries_for(c, t->s);
      if (llen(ents) != 1) class_err(xfmt("%s is overloaded (%d declarations): use it applied to arguments", t->s, llen(ents)));
      NameTy *nt = (NameTy *)ents->h;
      L *recs = implicit(nt->ty, &rest), *rs = NULL;
      int open = 0;
      for (L *r = recs; r; r = r->t) if (has_var((Ty *)r->h)) open = 1;
      Subst *s = open && want ? do_match(c, rest, want, subst_empty(), M_EQ) : open ? NULL : subst_empty();
      if (s) {
        for (L *r = recs; r && s; r = r->t) {
          Term *x = open ? try_instance(c, apply_subst((Ty *)r->h, s, 1), NULL) : instance(c, (Ty *)r->h);
          if (x) rs = cons(x, rs); else s = NULL;
        }
      }
      if (!s) class_err(xfmt("%s depends on the class of its argument: write it applied, (x ∶ class ↦ (%s x))", t->s, t->s));
      res.ty = apply_subst(rest, s, 1); res.term = rs ? app_s(nt->name, lrev(rs)) : t_var(nt->name);
      if (!rs && is_free(c, nt->name) && is_prop(c, res.ty)) { res.ty = prop_ty; res.term = t_quote(res.term, NULL); }      /* a free statement */
      return res;
    }
    case T_ASC: {
      wf(c, t->ty);
      if (t->body->tag == T_VAR && !strcmp(t->body->s, "𝔎")) { res.ty = ty_k("𝔎", l1(t->ty)); res.term = record_of(c, t->ty); return res; }    /* (𝔎 ∶ C): the record of the class C itself */
      TyTerm r = synthw(c, loc, t->body, t->ty);
      res.ty = t->ty;
      if (ty_is_k(norm(c, r.ty), FREE_CLASS) && !ty_is_k(norm(c, t->ty), FREE_CLASS)) {      /* a cast: the code of a free value is read through the class (docs/spec Definition 7.3 (1)) */
        res.term = app_s("castᴷ", l2(record_of(c, t->ty), r.term));
        return res;
      }
      res.term = fit(c, r.term, r.ty, t->ty);
      if (!res.term) class_err(xfmt("ascription: a term of class %s is not in %s", show_type(r.ty), show_type(t->ty)));
      return res;
    }
    case T_LAM: {
      L *loc2 = loc, *ptys = NULL;
      for (L *p = t->ps; p; p = p->t) {
        Param *q = (Param *)p->h;
        if (!q->ty) class_err(xfmt("binder %s has no class: write (%s ∶ class ↦ …)", q->name, q->name));
        wf(c, q->ty);
        loc2 = loc_insert(loc2, q->name, q->ty);
        ptys = cons(q->ty, ptys);
      }
      TyTerm r = synth(c, loc2, t->body);
      res.ty = mk_chain(lrev(ptys), r.ty); res.term = t_lam(t->ps, r.term);
      return res;
    }
    case T_QUOTE: res.ty = prop_ty; res.term = t; return res;
    case T_EMBED: {                        /* what elaborate leaves of [{…}] φ */
      TyTerm r = synth(c, loc, t->body);
      Ty *k = norm(c, r.ty);
      if (!ty_eq(k, prop_ty) && !ty_eq(k, bool_ty) && !ty_is_k(k, "Verdict") && !set_elem(c, k)) class_err(scat("an embedded declaration stands in front of a statement or a set, not of a term of class ", show_type(r.ty)));
      return r;
    }
    default: break;
  }
  /* T_APP */
  const char *h = t->f->tag == T_VAR && !loc_member(loc, t->f->s) ? t->f->s : NULL;        /* the head, a symbol */
  if (h && !strcmp(h, "nat_gd") && llen(t->args) == 4) { res.ty = kk("𝔔"); res.term = t; return res; }      /* a row of the table of a statement (quote.c), in a translated program: checked before */
  if (h && (is_enum_op(h) || !strcmp(h, "hum:enum")) && enumeration(c, loc, t->args, want, &res)) return res;
  Term *a0 = t->args ? (Term *)t->args->h : NULL;
  if (h && (!strcmp(h, "hum:forall") || !strcmp(h, "hum:exists")) && llen(t->args) == 2 && a0->tag == T_LAM && llen(a0->ps) == 1
      && quantified_set(c, loc, !strcmp(h, "hum:forall"), (Param *)a0->ps->h, a0->body, (Term *)t->args->t->h, &res)) return res;
  L *args = h && one_of(h, quant) && llen(t->args) >= 2 && a0->tag == T_LAM && llen(a0->ps) == 1 ? quantified(c, loc, t) : arguments(c, loc, t, h, want);
  L *map = t->f->tag == T_VAR ? mapping(c, loc, t->f->s) : NULL;
  if (map) return apply_map(c, map, t->f, args);
  if (h) {
    Resolved r;
    const char *emsg = NULL;
    if ((!strcmp(h, "hum:==") || !strcmp(h, "hum:/=")) && llen(args) == 2) {      /* two statements are equal when they have the same truth value: their definitions are transparent */
      Ty *x = norm(c, ((TyTerm *)args->h)->ty), *y = norm(c, ((TyTerm *)args->t->h)->ty);
      #define TRUTH(k) (ty_eq(k, prop_ty) || ty_eq(k, bool_ty) || ty_is_k(k, "Verdict"))
      Ty *verdict = kk("Verdict");
      if ((ty_eq(x, prop_ty) && ty_eq(y, verdict)) || (ty_eq(x, verdict) && ty_eq(y, prop_ty))) {      /* a statement and a verdict, which may be undetermined: is it that one of the three */
        TyTerm *a = (TyTerm *)args->h, *b = (TyTerm *)args->t->h, same;
        same.ty = prop_ty;
        same.term = t_quote(app_s(!strcmp(h, "hum:==") ? "≐ⱽ" : "≠ⱽ", l3(record_of(c, verdict), ty_eq(x, prop_ty) ? a->term : fit(c, a->term, a->ty, verdict), ty_eq(y, prop_ty) ? b->term : fit(c, b->term, b->ty, verdict))), loc);
        return same;
      }
      if ((ty_eq(x, prop_ty) || ty_eq(y, prop_ty)) && TRUTH(x) && TRUTH(y)) {
        r = resolve_app(c, "hum:iff", args, NULL);
        TyTerm same = statement_of(c, loc, r.name, r.ty, r.args);
        if (!strcmp(h, "hum:==")) return same;
        TyTerm *one = NEW(TyTerm); *one = same;
        r = resolve_app(c, "hum:prefix not", l1(one), NULL);
        return statement_of(c, loc, r.name, r.ty, r.args);
      }
      if ((ty_eq(x, verdict) || ty_eq(y, verdict)) && TRUTH(x) && TRUTH(y)) {      /* two verdicts are equal when they are the same of the three */
        TyTerm *a = (TyTerm *)args->h, *b = (TyTerm *)args->t->h;
        return statement_of(c, loc, !strcmp(h, "hum:==") ? "≐ⱽ" : "≠ⱽ", verdict, l3(record_of(c, verdict), fit(c, a->term, a->ty, verdict), fit(c, b->term, b->ty, verdict)));
      }
    }
    if (!strcmp(h, "hum:if") && llen(args) == 3) {      /* the branches are truth values, verdicts or statements: the least class of them all */
      TyTerm *a = (TyTerm *)args->t->h, *b = (TyTerm *)args->t->t->h;
      Ty *x = norm(c, a->ty), *y = norm(c, b->ty);
      if (!ty_eq(x, y) && TRUTH(x) && TRUTH(y)) {
        Ty *kind = ty_eq(x, prop_ty) || ty_eq(y, prop_ty) ? prop_ty : kk("Verdict");
        TyTerm *a1 = NEW(TyTerm), *b1 = NEW(TyTerm);
        a1->ty = b1->ty = kind; a1->term = fit(c, a->term, a->ty, kind); b1->term = fit(c, b->term, b->ty, kind);
        args = l3(args->h, a1, b1);
      }
    }
    #undef TRUTH
    int sets = 0, sym = 0;     /* an operation on a set of numbers and a symbol is a statement, or a set that depends on the symbol */
    for (L *a = args; a; a = a->t) { Ty *d = set_elem(c, ((TyTerm *)a->h)->ty); if (d && (d->tag == TY_F || domain(c, d) >= 0)) sets = 1; }
    for (L *a = args; a && sets; a = a->t) if (symbolic(c, loc, ((TyTerm *)a->h)->term, NULL)) sym = 1;
    if (sym) { L *joined = join_sets(c, h, args); if (joined && resolved(c, h, joined, NULL, &r, NULL)) return statement_of(c, loc, r.name, r.ty, r.args); }
    int ok = resolved(c, h, args, want, &r, &emsg);
    if (!ok) { L *joined = join_sets(c, h, args); if (joined) ok = resolved(c, h, joined, NULL, &r, &emsg); }
    if (ok) return statement_of(c, loc, r.name, r.ty, r.args);
    if ((!strcmp(h, "setb") || !strcmp(h, "hum:setb")) && llen(args) == 2)
      class_err(scat("the condition of a set is a statement, not a term of class ", show_type(((TyTerm *)args->t->h)->ty)));
    TyTerm j;
    if (join_list(c, loc, t, &j)) return j;
    class_err(scat(emsg, entry_hint(t->args)));
  }
  TyTerm ft = synth(c, loc, t->f);
  Ty *m = norm(c, ft.ty);
  if (ty_is_k(m, "Map")) return apply_map(c, m->args, ft.term, args);
  TryRes *r = try_apply(c, ft.ty, args, NULL);
  if (!r) class_err(xfmt("cannot apply a function of class %s to (%s)", show_type(ft.ty), classes_of(args)));
  res.ty = r->ty; res.term = t_app(ft.term, r->args);
  return res;
}
/* a cons chain (a list literal) whose elements are truth values, verdicts and statements is a list of statements, or of verdicts when no
   statement is among them; one whose elements are sets is a list of sets with one class of elements.  0 when neither is the case. */
static int join_list(Checker *c, L *loc, Term *t, TyTerm *out) {
  L *items = NULL; Term *tl = t;
  for (; is_cons(tl, loc); tl = (Term *)tl->args->t->h) items = cons(tl->args->h, items);
  items = lrev(items);
  if (!items || !hhas(c->sigs, "∷")) return 0;
  L *el = NULL;
  for (L *x = items; x; x = x->t) { TyTerm *e = NEW(TyTerm); *e = synth(c, loc, (Term *)x->h); el = cons(e, el); }
  el = lrev(el);
  TyTerm tt = synth(c, loc, tl);
  L *sets = NULL, *nw;
  for (L *e = el; e; e = e->t) { TyTerm *x = (TyTerm *)e->h; Ty *d = set_elem(c, x->ty); if (d) sets = cons(mkpart(d, x->ty, x->term), sets); }
  if (tt.term->tag == T_VAR && !strcmp(tt.term->s, "⊘") && llen(sets) == llen(el)) {
    Ty *d = common(c, lrev(sets), 1, &nw);
    if (!d) return 0;
    out->ty = list_of(set_of(d)); out->term = cons_list(nw, tt.term);
    return 1;
  }
  int least = 8;
  for (L *e = el; e; e = e->t) { int k = domain(c, ((TyTerm *)e->h)->ty); if (k < least) least = k; }
  if (tt.term->tag == T_VAR && !strcmp(tt.term->s, "⊘") && least >= 0 && least <= 1) {      /* numbers with a real or complex one among them: their class is ℝ or ℂ */
    static const char *ds[] = { "ℝ", "ℝ[i]" };
    for (int i = 0; i < 2; i++) {
      Ty *d = kk(ds[i]);
      nw = NULL;
      int ok = 1;
      for (L *e = el; e && ok; e = e->t) { TyTerm *x = (TyTerm *)e->h; Term *y = fit(c, x->term, x->ty, d); if (y) nw = cons(y, nw); else ok = 0; }
      if (!ok) continue;
      out->ty = list_of(d); out->term = cons_list(lrev(nw), tt.term);
      return 1;
    }
    return 0;
  }
  /* truth values, verdicts and statements: the least class of them all */
  Ty *kind = NULL, *kinds[] = { prop_ty, kk("Verdict") };
  for (int i = 0; i < 2 && !kind; i++) {
    if (ty_eq(norm(c, tt.ty), list_of(kinds[i]))) kind = kinds[i];
    for (L *e = el; e; e = e->t) if (ty_eq(norm(c, ((TyTerm *)e->h)->ty), kinds[i])) kind = kinds[i];
  }
  if (!kind || !leq(c, tt.ty, list_of(kind))) return 0;
  Term *o = tt.term;
  for (L *e = lrev(el); e; e = e->t) {
    TyTerm *x = (TyTerm *)e->h;
    Term *y = fit(c, x->term, x->ty, kind);
    if (!y) return 0;
    o = app_s("∷", l2(y, o));
  }
  out->ty = list_of(kind); out->term = o;
  return 1;
}

static Term *convert_set(Checker *c, Term *term, Ty *g, Ty *w) {
  Term *q = quoted_op(term), *items = q && is_enum_op(q->f->s) ? (Term *)q->args->h : NULL;
  Ty *d = g->args ? (Ty *)g->args->h : NULL, *e = w->args ? (Ty *)w->args->h : NULL;
  int to_set = ty_is_k(w, "Set");
  if (ty_is_k(g, "Cls")) {                   /* from a set over a number class to a finite set (the bridge of docs/spec Proposition 8.5) */
    if (items && items->tag == T_VAR && !strcmp(items->s, "⊘") && (to_set || ty_is_k(w, "HF"))) {
      Ty *unit = kk("𝟏");
      Term *none = app_s("to_set", l2(record_of(c, to_set && !has_var(e) ? e : unit), items));
      return to_set ? none : app_s("hf_of", l2(record_of(c, ty_k("Set", l1(unit))), none));
    }
    if (to_set) {
      Term *rec = record_of(c, e), *xs = items ? fit(c, items, list_of(d), list_of(e)) : NULL;
      if (xs) return app_s("to_set", l2(rec, xs));
      if (leq(c, d, e) || leq(c, e, d)) return app_s("cls_finite", l2(rec, term));
    }
    if (ty_is_k(w, "Dset") && leq(c, e, d)) return app_s("cls_dset", l2(record_of(c, e), term));
  }
  if (ty_is_k(g, "Set") && to_set) {         /* each element converted: { a, b } over a smaller class, written out or not */
    if (term->tag == T_APP && term->f->tag == T_VAR && !strcmp(term->f->s, "to_set") && llen(term->args) == 2) {
      Term *ys = fit(c, (Term *)term->args->t->h, list_of(d), list_of(e));
      if (ys) return app_s("to_set", l2(record_of(c, e), ys));
    }
    if (d->tag == TY_F) return term;
    if (leq(c, d, e)) { Term *rd = record_of(c, d); return app_s("convˢ", l3(rd, record_of(c, e), term)); }
  }
  if (ty_is_k(g, "Map") && ty_is_k(w, "Map") && leq(c, d, e) && leq(c, (Ty *)g->args->t->h, (Ty *)w->args->t->h)) {
    L *rs = l1(term);
    rs = cons(record_of(c, (Ty *)w->args->t->h), rs); rs = cons(record_of(c, e), rs);
    rs = cons(record_of(c, (Ty *)g->args->t->h), rs); rs = cons(record_of(c, d), rs);
    return app_s("convᴹ", rs);
  }
  if (ty_is_k(g, "Set")) {
    if (ty_is_k(w, "HF") && pure_set(c, g)) return app_s("hf_of", l2(record_of(c, g), term));
    if (ty_is_k(w, "Dset") && leq(c, d, e)) return app_s("set_enum", l2(record_of(c, e), term));
    if (ty_is_k(w, "Cls") && leq(c, d, e)) return app_s("cls_enum", l2(record_of(c, d), term));
  }
  return NULL;
}
/* a set or a mapping of class g made to fit the class w; NULL when that is not possible here, or a class has no record */
static Term *converted(Checker *c, Term *term, Ty *g, Ty *w) {
  static const char *from[] = { "Cls", "Set", "Map", NULL };
  if (g->tag != TY_K || w->tag != TY_K || !one_of(g->name, from)) return NULL;
  Handler hd;
  if (TRY(hd)) { Term *x = convert_set(c, term, g, w); ENDTRY(hd); return x; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  return NULL;
}
/* a symbol whose values are truth values or verdicts: by itself it is a statement */
static int free_truth(Checker *c, Term *t, Ty *got) {
  if (t->tag != T_VAR || !is_free(c, t->s) || (c->binders && hhas(c->binders, t->s))) return 0;
  Ty *k = norm(c, got);
  return ty_eq(k, bool_ty) || ty_is_k(k, "Verdict");
}
/* term (of class got) made to fit the class want: as it is, through one coercion, element by element for a list or pair literal, or — for a λ — by
   fitting its body.  NULL when it does not fit. */
Term *fit(Checker *c, Term *term, Ty *got, Ty *want) {
  if (is_prop(c, want) && free_truth(c, term, got)) return t_quote(term, NULL);
  if (open_size(got) && term->tag == T_APP && term->f->tag == T_VAR && llen(term->args) == 2 && !has_var(want)) {
    Ty *g0 = norm(c, got), *w0 = norm(c, want);    /* {} has every class of sets: a set, or a list, with an empty set in it gets the class that is wanted */
    int list = !strcmp(term->f->s, "∷") && ty_is_k(g0, "𝔏") && ty_is_k(w0, "𝔏");
    if (list || (!strcmp(term->f->s, "to_set") && ty_is_k(g0, "Set") && ty_is_k(w0, "Set"))) {
      Ty *d = (Ty *)g0->args->h, *e = (Ty *)w0->args->h;
      Term *a = list ? fit(c, (Term *)term->args->h, d, e) : record_of(c, e);
      Term *b = a ? list ? fit(c, (Term *)term->args->t->h, got, want) : fit(c, (Term *)term->args->t->h, list_of(d), list_of(e)) : NULL;
      return b ? t_app(term->f, l2(a, b)) : NULL;
    }
  }
  if (leq(c, got, want)) return term;
  if (term->tag == T_APP && term->f->tag == T_VAR && !strcmp(term->f->s, "propⱽ") && leq(c, kk("Verdict"), want)) return (Term *)term->args->h;      /* a verdict, not its statement */
  Ty *g = norm(c, got), *w = norm(c, want);
  if (ty_is_k(g, "Cls") && ty_is_k(w, CODED)) return term;      /* the main of a translated program: the code of a set term */
  Term *via = NULL;
  for (L *cn = c->coercions; cn; cn = cn->t)
    for (L *ce = sigs_of(c, (const char *)cn->h); ce; ce = ce->t) {
      L *cps; Ty *cr;
      ty_chain((Ty *)ce->h, &cps, &cr);
      if (llen(cps) == 1 && leq(c, got, (Ty *)cps->h) && leq(c, cr, want) && !(!strcmp((const char *)cn->h, "decideⱽ") && free_truth(c, term, got))) via = app_s((const char *)cn->h, l1(term));
    }
  if (via) return via;
  Ty *ge = set_elem(c, g), *we = set_elem(c, w);
  Term *q = quoted_op(term);
  if (ge && we && q && is_set_op(q->f->s) && strcmp(q->f->s, "setb")) {
    const char *h = q->f->s;                 /* {a, b, …} and the operations on sets: each element made to fit */
    int en = is_enum_op(h);
    L *nw = NULL;
    for (L *x = q->args; x; x = x->t) {
      Term *y = fit(c, (Term *)x->h, en ? list_of(ge) : set_of(ge), en ? list_of(we) : set_of(we));
      if (!y) return NULL;
      nw = cons(y, nw);
    }
    return t_quote(app_s(en ? enum_name(c, we) : h, lrev(nw)), term->loc);
  }
  Term *set = converted(c, term, g, w);
  if (set) return set;
  if (term->tag == T_VAR && !strcmp(term->s, "⊘") && ty_is_k(w, "𝔏")) return term;
  if (term->tag == T_APP && term->f->tag == T_VAR && llen(term->args) == 2 && g->tag == TY_K && w->tag == TY_K && !strcmp(g->name, w->name)) {
    const char *h = term->f->s;
    Term *a0 = (Term *)term->args->h, *a1 = (Term *)term->args->t->h;
    if (!strcmp(h, "∷") && !strcmp(g->name, "𝔏")) {
      Term *h2 = fit(c, a0, (Ty *)g->args->h, (Ty *)w->args->h);
      if (h2) { Term *t2 = fit(c, a1, got, want); if (t2) return app_s("∷", l2(h2, t2)); }
    }
    if (!strcmp(h, "⊗") && !strcmp(g->name, "𝔓")) {
      Term *x = fit(c, a0, (Ty *)g->args->h, (Ty *)w->args->h);
      if (x) { Term *y = fit(c, a1, (Ty *)g->args->t->h, (Ty *)w->args->t->h); if (y) return app_s("⊗", l2(x, y)); }
    }
  }
  if (term->tag == T_LAM) {
    int n = llen(term->ps);
    L *pg, *pw; Ty *rg, *rw;
    ty_chain(g, &pg, &rg); ty_chain(w, &pw, &rw);
    if (llen(pg) >= n && llen(pw) >= n) {
      int ok = 1;
      L *x = pg, *y = pw;
      for (int i = 0; i < n && ok; i++, x = x->t, y = y->t) if (!leq(c, (Ty *)y->h, (Ty *)x->h)) ok = 0;
      if (ok) {
        Term *nb = fit(c, term->body, mk_chain(ldrop(n, pg), rg), mk_chain(ldrop(n, pw), rw));
        return nb ? t_lam(term->ps, nb) : NULL;
      }
    }
  }
  return NULL;
}

/* after checking: which program symbols need the value of a free parameter (the least fixed point over their checked bodies) */
void settle_taint(Checker *c, L *defs) {
  hclear(c->taint);
  L *bound_defs = NULL;                    /* without the definitions of the free parameters */
  for (L *d = defs; d; d = d->t) if (!is_free(c, ((Stmt *)d->h)->name)) bound_defs = cons(d->h, bound_defs);
  defs = lrev(bound_defs);
  for (L *d = defs; d; d = d->t) { int *f = NEW(int); *f = 0; hset(c->taint, ((Stmt *)d->h)->name, f); }
  int changed = 1;
  while (changed) {
    changed = 0;
    for (L *d = defs; d; d = d->t) {
      Stmt *s = (Stmt *)d->h;
      int *cur = (int *)hget(c->taint, s->name);
      if (!*cur) {
        Hash *bound = hnew();
        for (L *p = s->params; p; p = p->t) hset(bound, (const char *)p->h, bound);
        if (mentions(c, s->body, bound)) { *cur = 1; changed = 1; }
      }
    }
  }
}
static L *record_params(Checker *c, Ty *entry, Ty **rest) {
  L *out = NULL;
  for (L *r = implicit(entry, rest); r; r = r->t) {
    Ty *t = (Ty *)r->h;
    RecEnt *e = NEW(RecEnt); e->cls = norm(c, t); e->name = xfmt("%s‹%s›", t->name, show_type((Ty *)t->args->h));
    out = cons(e, out);
  }
  return lrev(out);
}
static Term *check_entry(Checker *c, const char *name, L *params, Term *body, Ty *entry) {
  L *ps; Ty *r, *rest;
  c->records = record_params(c, entry, &rest);
  ty_chain(rest, &ps, &r);
  L *loc = NULL, *q = params, *u = c->records;
  while (u && q && !strcmp((const char *)q->h, ((RecEnt *)u->h)->name)) { q = q->t; u = u->t; }
  c->written = c->records && !u;             /* a translated program writes the parameters for the records */
  if (c->written) {
    L *k = implicit(entry, &rest);
    for (u = c->records; u; u = u->t, k = k->t) loc = loc_insert(loc, ((RecEnt *)u->h)->name, (Ty *)k->h);
    params = q;
  }
  if (llen(params) > llen(ps)) class_err(xfmt("%s has %d parameters but its class %s has only %d", name, llen(params), show_type(entry), llen(ps)));
  int i = 0;
  for (L *p = params; p; p = p->t, i++) loc = loc_insert(loc, (const char *)p->h, (Ty *)lnth(ps, i));
  Ty *want = mk_chain(ldrop(llen(params), ps), r);
  if (c->formal && !strcmp(name, "main")) {  /* the value of a statement under a formal theory is a statement about its models */
    Ty *rel = ty_k("Rel", l1(prop_ty));
    if (is_prop(c, want)) class_err(xfmt("main: %s is a formal system, so the class of the result is %s, not %s", c->sys, show_type(rel), show_type(want)));
    if (ty_eq(norm(c, want), rel)) want = prop_ty;
  }
  TyTerm got; const char *e;
  int ok;
  c->binders = hnew();
  for (L *p = params; p; p = p->t) hset(c->binders, (const char *)p->h, (void *)1);
  bound_in(body, c->binders);
  for (;;) {
    c->pending = NULL;
    memo_start();
    ok = try_synth(c, loc, body, want, &got, &e);
    memo_stop();
    if (!c->pending) break;
    for (L *x = c->pending; x; x = x->t) symbol(c, (const char *)((L *)x->h)->h, (Ty *)((L *)x->h)->t->h, 1);      /* the binders that its quantifiers over sets need: read it again */
  }
  if (!ok) class_err(e);
  if (!strcmp(name, "main") && ty_is_k(norm(c, want), "Verdict") && free_truth(c, got.term, got.ty)) return app_s("truthⱽ", l1(t_quote(got.term, NULL)));      /* docs/spec Definition 13.3 */
  Term *fixed = fit(c, got.term, got.ty, want);
  if (!fixed && ty_is_k(norm(c, got.ty), "Param") && symbol_domain(c, want) >= 0) mismatch(c, name, "sym");
  if (!fixed) class_err(xfmt("%s: the body has class %s but %s was declared", name, show_type(got.ty), show_type(want)));
  return fixed;
}

/* ------------------------------------------------------------------ statements */
/* what a declaration of the program needs */
static void declared(Checker *c, const char *name, Ty *t) {
  if (hhas(c->undefined, name)) {
    const char *h = c_hum_name(c, name);
    class_err(xfmt("%s is declared and never defined; every declaration needs a definition:  sym \"%s\"  makes it a free parameter, unknown \"%s\" a placeholder", name, h, h));
  }
  FreeP *f = free_get(c, name);
  ProgEnt *pe = (ProgEnt *)hget(c->program, name);
  if (f && !(pe && pe->ndefs > 1)) {         /* (a second definition reports  name occupied) */
    if (llen(sigs_of(c, name)) > 1) class_err(scat(name, " is a free parameter, and a free parameter has one class"));
    f->dom = check_symbol(c, t);
  }
}
/* a declaration with a set in the place of a class */
static Stmt *labelled_declaration(Checker *c, const char *name, Ty *t) {
  Ty *plain = settle(c, t, NULL);
  hset(c->labelled, name, t);
  ProgEnt *pe = (ProgEnt *)hget(c->program, name);
  if (pe) pe->ty = plain;
  Stmt *stated = s_decl(name, plain);
  if (is_free(c, name) && label_set(t)) {
    Term *s;
    set_of_label(c, t, NULL, &s);
    ground_label(c, name, s);
    stated = s_decl(name, label_class(pp_term(s), s));
    hset(c->guards, name, mkguard(t, s));
  }
  declare(c, name, plain); declared(c, name, plain);
  return stated;
}
static Stmt *check_one(Checker *c, Stmt *st, int trusted) {
  c->records = NULL;
  c->locals = NULL;
  if (st->kind == S_DECL) {
    if (trusted) { declare(c, st->name, st->ty); return NULL; }
    if (!hhas(c->digits, st->name)) { char *z = with_digits(st->name); if (strcmp(z, st->name)) hset(c->digits, st->name, z); }      /* z₁ is z1 */
    if (has_label(st->ty)) return labelled_declaration(c, st->name, st->ty);
    declare(c, st->name, st->ty); declared(c, st->name, st->ty);
    return NULL;
  }
  if (st->kind == S_FACT) { fact(c, st->body); return NULL; }
  FreeP *fp = free_get(c, st->name);
  if (c->unchecked && !trusted && !fp) { hset(c->defined, st->name, c); return NULL; }
  if (hhas(c->defined, st->name))
    class_err(fp ? xfmt("name occupied: %s is a free parameter of the project, or already defined, and is defined again", st->name) : xfmt("%s is defined twice", c_hum_name(c, st->name)));
  if (!hhas(c->sigs, st->name)) class_err(xfmt("%s is defined before it is declared:  write  %s ∶ <class>  first", st->name, st->name));
  hset(c->defined, st->name, c);
  if (trusted) return NULL;
  Term *sym_arg = fp ? applied_to(st->body, "sym") : NULL;
  if (sym_arg) {                           /* x ≔ (sym "x"): x is bound to the symbol σ(x, its class) */
    if (st->params && fp->dom >= 0) class_err(scat(st->name, " is a free parameter, and a free parameter takes no parameters"));
    char *l = str_literal(sym_arg);
    if (!names_it(c, st->name, l)) mismatch(c, st->name, "sym");
    return s_def(st->name, NULL, app_s("sym", l1(t_str(l))));
  }
  L *env = NULL, *params = st->params, *sg = sigs_of(c, st->name);
  Term *body = st->body;
  Ty *label = (Ty *)hget(c->labelled, st->name);
  if (label) params = with_labels(label, params, body, &body);
  for (L *p = params; p; p = p->t) env = env_add(env, (const char *)p->h, NULL);
  if (llen(sg) == 1) {
    L *ps; Ty *r;
    ty_chain((Ty *)sg->h, &ps, &r);
    for (L *p = params; p && ps; p = p->t, ps = ps->t) c->locals = loc_insert(c->locals, (const char *)p->h, (Ty *)ps->h);
  }
  body = elaborate(c, env, body);
  c->locals = NULL;
  Stmt *out = NULL;
  for (L *e = sg; e; e = e->t) {
    Term *nb = check_entry(c, st->name, params, body, (Ty *)e->h);
    if (!out) {
      Hash *bound = hnew();
      for (L *p = params; p; p = p->t) hset(bound, (const char *)p->h, bound);
      int *t = NEW(int); *t = mentions(c, nb, bound);
      hset(c->taint, st->name, t);
      if (!has_name(nb, st->name) && states_in(c, nb)) hset(c->states, st->name, c);
      placeholders(c, st->name, nb);
      L *names = NULL;
      for (L *r = c->written ? NULL : c->records; r; r = r->t) names = cons((void *)((RecEnt *)r->h)->name, names);
      out = s_def(st->name, lappend(lrev(names), params), nb);
    }
  }
  c->records = NULL;
  if (!out) class_err("no declaration");
  return out;
}
Stmt *check_statement(Checker *c, Stmt *st, int trusted) {
  if (st->kind == S_DEF && !trusted && hhas(c->refused, st->name)) return NULL;      /* the error of its declaration is reported */
  if (trusted) return check_one(c, st, trusted);
  Handler h;
  if (TRY(h)) { Stmt *r = check_one(c, st, trusted); ENDTRY(h); return r; }
  if (cur_err.kind == E_CLASS && st->kind == S_DECL && !hhas(c->sigs, st->name)) hset(c->refused, st->name, c);
  raise_err(cur_err.kind, cur_err.msg);
}
