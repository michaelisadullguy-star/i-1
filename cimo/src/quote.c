/* quote.c -- the compiler side of statements (counterpart of pymo/quote.py, whose head lists the forms).  A statement — a relation on ℝ[i], a relation or
   predicate about a free parameter, a connective with a statement operand (classes.c marks them T_QUOTE) — is simplified from DEFINITIONS whenever it is
   evaluated or output, so its checked term φ is replaced by a term that builds φ's CODE at run time; the statement becomes (simplify′ ε⌜⌝ ⌜φ⌝) where
   ε⌜⌝ is one table, for the whole program, of (code, ⌜definition⌝).  The terms whose class is a class of codes are written with the functions of
   lib/ground.imo: literals, known values, and functions with an evaluator.
   (The codes of new symbols are numbered in the order of their first use, so the calls that make them stand in separate statements.) */
#include "cimo.h"

const char *ENV_NAME = "ε⌜⌝";
static const char *unfold[] = { "exp", "sin", "cos", "sinh", "cosh", "log", "atan", NULL };
static const char *conditionals[] = { "⋔", "⋔ⱽ", "⋔Ω", NULL };      /* their condition is a statement */
static const char *transparent[] = { "prop", "decide", "code_rd", "propⱽ", "asⱽ", "truthⱽ", "decideⱽ", "vd", NULL };      /* 𝔹 ↔ Ω: a truth value or a statement inside a statement is written as itself */
static const char *evaluated[] = { "propⱽ", "refineᶜ", "∀ᴸ", "∃ᴸ", NULL };        /* the statements that a verdict makes */
static const char *labels[] = { "label_set", "label_dset", "label_in", NULL };    /* a value with the set that it is said to be in */
static const char *arguments[] = { "dom_set", "dom_dset", "dom_in", NULL };       /* the value of a function at an argument that has to be in a set */
static const char *faithful_classes[] = { "𝕮", "𝔏", "𝔓", "Zmod", "Set", "Param", "ℤ²", "ℕ²", "𝔒", "ℕ", "ℤ", "ℚ", "ℤ[i]", "ℚ[i]", "𝔹", "Verdict", NULL };
static const char *written_forms[] = { "𝔮ⁿ", "tb_gd", "dt_gd", "▶", "𝔮ᵛ", NULL };
/* the views of a statement that need the domains of its parameters: they get the table of definitions in front of the code of the statement */
static const char *views[][2] = { { "verdict_pair", "pair_dc" }, { "verdict_pair_at", "pairn_dc" }, { "rewrite", "rule_sy" }, { "rewrite_if", "rulc_sy" },
  { "rewrite_equation", "rule_eq_sy" }, { "axiom", "axiom_sy" }, { "grounded_system", "gsys_sy" }, { NULL, NULL } };
/* the same under the system that the program installs (lib/system.imo): they get the system in front of the table */
static const char *under[][2] = { { "simplify′", "simplify_under" }, { "set′", "set_under" }, { "pair_dc", "pair_sy" }, { "pairn_dc", "pairn_sy" }, { NULL, NULL } };
/* the connectives of verdicts and those of statements */
static const char *conn_v[][2] = { { "∧ⱽ", "∧" }, { "∨ⱽ", "∨" }, { "¬ⱽ", "¬" }, { "⇒ⱽ", "⇒" }, { "⇔ⱽ", "⇔" }, { NULL, NULL } };
/* operations with the number of records in front of their operands: the equalities and the disequalities (*) of the classes of codes, the relations of
   finite sets and definition sets with those of set terms, and the set terms of lib/finset.imo with the operations of lib/sets.imo (- none) */
typedef struct Op { const char *name; int k; const char *op; } Op;
static const Op equalities[] = { { "≐ˢ", 0, "" }, { "=param", 0, "" }, { "eqz2", 0, "" }, { "≐ⱽ", 1, "" }, { "⩶", 1, "" }, { "≠ⱽ", 1, "*" }, { "≠ʳ", 1, "*" }, { "≐ᴮ", 0, "" }, { "≠ᴮ", 0, "*" }, { NULL, 0, NULL } };
static const Op set_rels[] = { { "⊆ˢ", 1, "⊆ᶜ" }, { "⊆ᴰ", 1, "⊆ᶜ" }, { "≐ᴰ", 1, "≐ᶜ" }, { "≠ᴰ", 1, "≠ᶜ" }, { NULL, 0, NULL } };
static const Op set_ops[] = { { "∪ᴰ", 0, "∪ᶜ" }, { "∩ᴰ", 0, "∩ᶜ" }, { "∖ᴰ", 0, "∖ᶜ" }, { "∁ᴰ", 0, "∁ᶜ" }, { "∪ˢ", 0, "∪ᶜ" }, { "∩ˢ", 1, "∩ᶜ" }, { "∖ˢ", 1, "∖ᶜ" },
  { "set_enum", 1, "-" }, { "cls_enum", 1, "-" }, { "cls_finite", 1, "-" }, { "cls_dset", 1, "-" }, { "dset_finite", 1, "-" }, { NULL, 0, NULL } };
enum { MAX_INLINE = 20000 };

static const char *row(const char *m[][2], const char *n) { for (int i = 0; m[i][0]; i++) if (!strcmp(m[i][0], n)) return m[i][1]; return NULL; }
static const Op *op_of(const Op *t, const char *n) { for (; t->name; t++) if (!strcmp(t->name, n)) return t; return NULL; }
static int in_list(const char *s, const char **l) { for (; *l; l++) if (!strcmp(s, *l)) return 1; return 0; }
static const char *view(Term *t) { return t->tag == T_VAR ? row(views, t->s) : NULL; }
static const char *head(Term *t) { return t->tag == T_APP && t->f->tag == T_VAR ? t->f->s : NULL; }
static int is_head(Term *t, const char *f) { const char *h = head(t); return h && !strcmp(h, f); }
static Term *a1(const char *f, Term *x) { return app_s(f, l1(x)); }
static Term *a2(const char *f, Term *x, Term *y) { return app_s(f, l2(x, y)); }

typedef struct DefEnt { L *params; Term *body; Ty *cls; } DefEnt;
typedef struct Native { const char *f; L *readers; Term *w; } Native;      /* an evaluator: the function, the readers of its arguments, the writer of its result */
struct Quoter {
  Checker *c;
  Hash *defs, *prelude;    /* name -> DefEnt* (that of a prelude function has no class) */
  Hash *stmt;              /* the definitions that contain a statement */
  Hash *natives;           /* symbol (name or name‹class›) -> Native* */
  Hash *exact;             /* the functions, none of them recursive, that make a statement about a real or complex argument */
  L *frees;                /* FreeP* */
  int named, made;         /* does a statement mention a variable of class ℝ or ℂ?  how many statements of other statements have a number */
  int grown;
};

static Term *digits(const char *text) { return a1("↓ᶻ", t_num(text)); }
static Term *count(int64_t k) { return t_num(numeral(to_digits_i64(k, 0))); }
static Term *nat(int k) { return digits(numeral(to_digits_i64(k, 0))); }
static Term *list_term(L *xs) { Term *out = t_var("⊘"); for (L *x = lrev(xs); x; x = x->t) out = a2("∷", (Term *)x->h, out); return out; }
/* the elements of a list that is written out: ∷ x (∷ y ⊘) */
static int chain_of(Term *t, L **out) {
  L *xs = NULL;
  for (; is_head(t, "∷") && llen(t->args) == 2; t = (Term *)t->args->t->h) xs = cons(t->args->h, xs);
  if (t->tag != T_VAR || strcmp(t->s, "⊘")) return 0;
  if (out) *out = lrev(xs);
  return 1;
}
static int is_pair(Term *t) { return is_head(t, "⊗"); }
static int mentions_class(Ty *c, const char *name) {
  if (c->tag != TY_K) return 0;
  if (!strcmp(c->name, name)) return 1;
  for (L *a = c->args; a; a = a->t) if (mentions_class((Ty *)a->h, name)) return 1;
  return 0;
}
static int nodes(Term *t) {
  int n = 1;
  if (t->tag == T_APP) { n += nodes(t->f); for (L *a = t->args; a; a = a->t) n += nodes((Term *)a->h); }
  else if (t->body) n += nodes(t->body);
  return n;
}
void names_in(Term *t, Hash *out) {
  if (t->tag == T_VAR) hset(out, t->s, out);
  else if (t->tag == T_APP) { names_in(t->f, out); for (L *a = t->args; a; a = a->t) names_in((Term *)a->h, out); }
  else if (t->body) names_in(t->body, out);
}
/* the values of the variables that are bound around a term: a closed term, or NULL when the value is not known; the innermost first */
typedef struct Value { const char *name; Term *val; } Value;
static Value *value_of(L *env, const char *n) { for (; env; env = env->t) if (!strcmp(((Value *)env->h)->name, n)) return (Value *)env->h; return NULL; }
static L *with_value(L *env, const char *n, Term *val) { Value *v = NEW(Value); v->name = n; v->val = val; return cons(v, env); }
static L *with_params(L *env, L *ps) { for (; ps; ps = ps->t) env = with_value(env, ((Param *)ps->h)->name, NULL); return env; }
static L *unknown_only(L *loc, L *env) {
  L *out = NULL;
  for (; loc; loc = loc->t) { Value *v = value_of(env, ((LocEnt *)loc->h)->name); if (!v || !v->val) out = cons(loc->h, out); }
  return lrev(out);
}
static Term *with_values(Term *t, L *env) {
  switch (t->tag) {
    case T_VAR: { Value *v = value_of(env, t->s); return v && v->val ? v->val : t; }
    case T_APP: { L *as = NULL; for (L *a = t->args; a; a = a->t) as = cons(with_values((Term *)a->h, env), as); return t_app(with_values(t->f, env), lrev(as)); }
    case T_LAM: return t_lam(t->ps, with_values(t->body, with_params(env, t->ps)));
    case T_QUOTE: return t_quote(with_values(t->body, env), unknown_only(t->loc, env));
    default: return t;
  }
}
/* does the term mention a variable of env?  inner: the names that are bound inside it */
static int open_in(Term *t, L *env, L *inner) {
  switch (t->tag) {
    case T_VAR: return !lmem_str(t->s, inner) && value_of(env, t->s) != NULL;
    case T_APP: if (open_in(t->f, env, inner)) return 1; for (L *a = t->args; a; a = a->t) if (open_in((Term *)a->h, env, inner)) return 1; return 0;
    case T_LAM: for (L *p = t->ps; p; p = p->t) inner = cons((void *)((Param *)p->h)->name, inner); return open_in(t->body, env, inner);
    case T_QUOTE: return open_in(t->body, env, inner);
    default: return 0;
  }
}
/* the variables around the statement in  truthⱽ φ */
static L *around(Term *t) { return t->tag == T_APP && t->args ? around((Term *)t->args->h) : t->tag == T_QUOTE ? t->loc : NULL; }
/* is there a statement with a variable of class ℝ or ℂ that is bound outside? */
static int names_reals(Checker *c, Term *t) {
  switch (t->tag) {
    case T_QUOTE: for (L *l = t->loc; l; l = l->t) { int k = domain_of(c, ((LocEnt *)l->h)->ty); if (k == 0 || k == 1) return 1; } return names_reals(c, t->body);
    case T_APP: if (names_reals(c, t->f)) return 1; for (L *a = t->args; a; a = a->t) if (names_reals(c, (Term *)a->h)) return 1; return 0;
    case T_LAM: return names_reals(c, t->body);
    default: return 0;
  }
}
int has_quote(Term *t) {
  switch (t->tag) {
    case T_QUOTE: return 1;
    case T_VAR: return view(t) != NULL || !strcmp(t->s, "setbᴰ") || !strcmp(t->s, CODED);
    case T_APP: if (has_quote(t->f)) return 1; for (L *a = t->args; a; a = a->t) if (has_quote((Term *)a->h)) return 1; return 0;
    case T_LAM: return has_quote(t->body);
    default: return 0;
  }
}
/* the functions of the program that are not recursive and make, directly or not, a statement about a real or complex argument */
static void find_exact(Quoter *q) {
  Hash *defs = q->defs, *about = hnew();
  for (int i = 0; i < defs->n; i++) if (names_reals(q->c, ((DefEnt *)defs->vals[i])->body)) hset(about, defs->keys[i], about);
  q->named = about->n > 0;
  if (!q->named) return;
  Hash **uses = NEWN(Hash *, defs->n);       /* what each function of the program uses, directly or not */
  Hash *at = hnew();
  for (int i = 0; i < defs->n; i++) { int *k = NEW(int); *k = i; hset(at, defs->keys[i], k); }
  for (int i = 0; i < defs->n; i++) {
    Hash *all = hnew(); names_in(((DefEnt *)defs->vals[i])->body, all);
    uses[i] = hnew();
    for (int j = 0; j < all->n; j++) if (hhas(defs, all->keys[j])) hset(uses[i], all->keys[j], q);
  }
  for (int go = 1; go;) {
    go = 0;
    for (int i = 0; i < defs->n; i++) for (int j = 0; j < uses[i]->n; j++) {
      Hash *u = uses[*(int *)hget(at, uses[i]->keys[j])];
      for (int k = 0; k < u->n; k++) if (!hhas(uses[i], u->keys[k])) { hset(uses[i], u->keys[k], q); go = 1; }
    }
  }
  for (int i = 0; i < defs->n; i++) {
    int hit = hhas(about, defs->keys[i]);
    for (int j = 0; j < uses[i]->n && !hit; j++) hit = hhas(about, uses[i]->keys[j]);
    if (hit && !hhas(uses[i], defs->keys[i])) hset(q->exact, defs->keys[i], q);
  }
}
/* statements of the program, resolved: a list of StTrust* */
Quoter *mk_quoter(Checker *c, L *sts, Doc1 *d0, Doc1 **d1out) {
  Quoter *q = NEW(Quoter);
  q->c = c; q->defs = hnew(); q->prelude = hnew(); q->stmt = hnew(); q->natives = hnew(); q->exact = hnew();
  for (L *l = sts; l; l = l->t) {
    StTrust *e = (StTrust *)l->h;
    if (e->st && e->st->kind == S_DEF) {
      DefEnt *d = NEW(DefEnt); d->params = e->st->params; d->body = e->st->body;
      if (!e->trusted) {
        if (is_free(c, e->st->name)) continue;
        L *sg = sigs_of(c, e->st->name);
        d->cls = sg ? (Ty *)sg->h : kk("?");
        hset(q->defs, e->st->name, d);
      } else if (in_list(e->st->name, unfold)) hset(q->prelude, e->st->name, d);
    }
  }
  L *un = NULL;
  for (L *u = c->frees; u; u = u->t) if (((FreeP *)u->h)->dom >= 0) un = cons(u->h, un);
  q->frees = lrev(un);
  Doc1 *d1 = doc1_copy(d0);
  for (L *u = q->frees; u; u = u->t) doc1_code(d1, ((FreeP *)u->h)->name, 1);
  for (int i = 0; i < q->defs->n; i++) if (has_quote(((DefEnt *)q->defs->vals[i])->body)) hset(q->stmt, q->defs->keys[i], q);
  find_exact(q);
  *d1out = d1;
  return q;
}
static Term *q_code(QS *st, const char *name) {
  const char *real = row(conn_v, name);
  const char *b = doc1_code(st->doc, real ? real : conn_o_real(name), 1);
  return digits(ssub(b, 1, (int)strlen(b) - 2));
}
static Term *q_symbol(QS *st, const char *name) { return a1("𝔮ˢ", q_code(st, name)); }
static FreeP *q_free(Quoter *q, const char *n) { for (L *u = q->frees; u; u = u->t) if (!strcmp(((FreeP *)u->h)->name, n)) return (FreeP *)u->h; return NULL; }
/* 𝔮ᵘ "l"  when the value of the name n of the program is the placeholder  unknown "l"  or this placeholder applied to arguments, else NULL */
static Term *placeholder(Quoter *q, const char *n) {
  Hash *seen = hnew();
  for (DefEnt *d; (d = (DefEnt *)hget(q->defs, n)) && !d->params && !hhas(seen, n); ) {
    hset(seen, n, q);
    Term *t = d->body;
    while (t->tag == T_APP && !(t->f->tag == T_VAR && !strcmp(t->f->s, "unknown"))) t = t->f;
    if (t->tag == T_APP) return t_app(t_var("𝔮ᵘ"), t->args);
    if (t->tag != T_VAR) return NULL;
    n = t->s;
  }
  return NULL;
}
static void need(Quoter *q, QS *st, const char *name) {
  if ((hhas(q->defs, name) || hhas(q->prelude, name) || hhas(q->natives, name) || q_free(q, name)) && !lmem_str(name, st->needed)) st->needed = lappend(st->needed, l1((void *)name));
}
static void native_of(Quoter *q, const char *s, const char *f, L *readers, Term *w) {
  if (hhas(q->natives, s)) return;
  Native *x = NEW(Native); x->f = f; x->readers = readers; x->w = w;
  hset(q->natives, s, x);
}
static int is_value_class(Quoter *q, Ty *c0) {
  if (!c0) return 0;
  Ty *c = norm(q->c, c0);
  return c->tag == TY_K && (ty_eq(c, bool_ty) || leq(q->c, c, num_ty));
}
/* must the term be written as a code, not evaluated: does it contain a statement, a relation on ℝ[i], or a symbol whose definition contains a statement? */
static int has_rel(Quoter *q, Term *t) {
  switch (t->tag) {
    case T_QUOTE: return 1;
    case T_VAR: return in_list(t->s, rel_r) || is_conn_o(t->s) || hhas(q->stmt, t->s);
    case T_APP: if (has_rel(q, t->f)) return 1; for (L *a = t->args; a; a = a->t) if (has_rel(q, (Term *)a->h)) return 1; return 0;
    case T_LAM: return has_rel(q, t->body);
    default: return 0;
  }
}
/* does one of the binders ib occur free in the term?  inner: the names that are bound inside it */
static int free_in(Term *t, L *ib, L *inner) {
  switch (t->tag) {
    case T_VAR:
      if (lmem_str(t->s, inner)) return 0;
      for (; ib; ib = ib->t) if (!strcmp(((Param *)ib->h)->name, t->s)) return 1;
      return 0;
    case T_APP: if (free_in(t->f, ib, inner)) return 1; for (L *a = t->args; a; a = a->t) if (free_in((Term *)a->h, ib, inner)) return 1; return 0;
    case T_LAM: for (L *p = t->ps; p; p = p->t) inner = cons((void *)((Param *)p->h)->name, inner); return free_in(t->body, ib, inner);
    case T_QUOTE: return free_in(t->body, ib, inner);
    default: return 0;
  }
}
static Hash *names_of(L *ib, L *outer) {
  Hash *h = hnew();
  for (L *l = outer; l; l = l->t) hset(h, ((LocEnt *)l->h)->name, h);
  for (L *l = ib; l; l = l->t) hset(h, ((Param *)l->h)->name, h);
  return h;
}
static L *scope_of(L *ib, L *outer) {
  for (L *l = ib; l; l = l->t) { Param *p = (Param *)l->h; outer = loc_insert(outer, p->name, p->ty ? p->ty : ty_f()); }
  return outer;
}
/* has the term no parameter and no variable of the binders inside the statement? */
static int closed(Quoter *q, Term *t, L *ib, L *outer) { return !has_rel(q, t) && !free_in(t, ib, NULL) && !mentions(q->c, t, names_of(ib, outer)); }

/* ------------------------------------------------------------------ leaves: the closed terms that are evaluated */
/* a closed term of a number class or of 𝔹 as a leaf */
static Term *number_leaf(Quoter *q, Term *t, Ty *c) { return a1(ty_eq(norm(q->c, c), bool_ty) ? "tb_gd" : "𝔮ⁿ", t); }
/* the function that writes a value of class c as the code of a term (lib/ground.imo): (⊤, code), or (⊥, _) for an undetermined verdict; or NULL */
static Term *writer(Quoter *q, Ty *c0) {
  Ty *c = norm(q->c, c0);
  if (ty_eq(c, bool_ty)) return t_var("wb_gd");
  if (domain_of(q->c, c) > 1) return t_var("wn_gd");
  if (c->tag != TY_K) return NULL;
  if (!strcmp(c->name, "Verdict")) return t_var("wv_gd");
  if (!strcmp(c->name, "𝔏") && !ty_is_k((Ty *)c->args->h, "𝕮")) { Term *w = writer(q, (Ty *)c->args->h); return w ? a1("wl_gd", w) : NULL; }
  if (!strcmp(c->name, "𝔓")) {
    Term *x = writer(q, (Ty *)c->args->h), *y = x ? writer(q, (Ty *)c->args->t->h) : NULL;
    return y ? a2("wp_gd", x, y) : NULL;
  }
  return datum(q->c, c) ? a1("wd_gd", record_of(q->c, c)) : NULL;
}
/* a closed term of class c as a leaf of a statement: a number, a truth value, a literal, or a list or pair of such; NULL for any other class */
static Term *leaf(Quoter *q, Term *t, Ty *c) {
  if (!c) return NULL;
  Ty *n = norm(q->c, c);
  if (is_value_class(q, c) && !ty_is_k(n, "𝕮")) return number_leaf(q, t, c);
  if (chain_of(t, NULL) || is_pair(t)) return NULL;      /* written out: its parts are leaves */
  Term *w = ty_is_k(n, "Verdict") ? NULL : writer(q, c);
  return w ? a1("▶", t_app(w, l1(t))) : NULL;
}
static int under_c(Quoter *q, const char *h) { return hhas(q->c->sigs, scat("ᶜ", h)); }      /* does lib/prove.imo know the function? */
/* the function that reads an argument of class c from the code of a closed term (lib/ground.imo); NULL for rv_gd, which reads numbers, truth values,
   literals, known values, and lists and pairs of them */
static Term *reader(Quoter *q, Ty *c0) {
  Ty *c = norm(q->c, c0);
  if (c->tag != TY_K) return NULL;
  Ty *a = c->args ? (Ty *)c->args->h : NULL, *b = c->args && c->args->t ? (Ty *)c->args->t->h : NULL;
  Term *plain = t_var("rv_gd");
  if (!strcmp(c->name, "Verdict")) return t_var("rw_gd");
  if (!strcmp(c->name, "Ω")) return t_var("rs_gd");
  if (!strcmp(c->name, "→") && b) {
    Term *w = has_var(a) ? NULL : writer(q, a), *r = reader(q, b);
    return a2("rf_gd", w ? w : t_var("wk_gd"), r ? r : plain);
  }
  if (!strcmp(c->name, "𝔏") && a) { Term *r = reader(q, a); return r ? a1("rl_gd", r) : NULL; }
  if (!strcmp(c->name, "𝔓") && b) {
    Term *x = reader(q, a), *y = reader(q, b);
    return x || y ? a2("rp_gd", x ? x : plain, y ? y : plain) : NULL;
  }
  return NULL;
}
/* the symbol that the application t = (h …) of a function with an evaluator is written with: h, or h‹C› when the class C of its value or a class that says
   how an argument is read is not the same at every use.  NULL for a function that lib/prove.imo knows, and for one whose value is no number, truth value, verdict or literal */
static const char *native(Quoter *q, QS *st, const char *h, Term *t, int n, L *loc) {
  Checker *c = q->c;
  L *sg = sigs_of(c, h);
  if (!sg || !n || is_free(c, h) || hhas(q->stmt, h)) return NULL;
  if (under_c(q, h) || row(conn_v, h) || is_conn_o(h) || hhas(q->prelude, h)) return NULL;
  if (hhas(q->defs, h) && needs_free(c, h)) return NULL;
  Ty *cls = NULL, *r = (Ty *)sg->h;
  L *classes = NULL;       /* of the arguments; from the declaration when it is one without variables */
  int declared = 0;
  if (!sg->t) {
    int i = 0;
    declared = 1;
    for (; i < n && ty_is_k(r, "→") && llen(r->args) == 2; i++) {
      Ty *p = (Ty *)r->args->h;
      if (has_var(p)) declared = 0;
      classes = cons(p, classes);
      r = (Ty *)r->args->t->h;
    }
    if (i < n) declared = 0;
    if (i == n && !has_var(r)) cls = r;
  }
  const char *s = h;
  if (!cls) {
    cls = class_of(c, t, loc);
    if (!cls || has_var(cls)) return NULL;
    s = xfmt("%s‹%s›", h, show_type(norm(c, cls)));
  }
  Term *w = writer(q, cls);
  if (!w) return NULL;
  classes = lrev(classes);
  if (!declared) { classes = NULL; for (L *a = t->args; a; a = a->t) classes = cons(class_of(c, (Term *)a->h, loc), classes); classes = lrev(classes); }
  L *readers = NULL, *names = NULL;
  int own = 0;
  for (L *a = classes; a; a = a->t) {
    Term *r = a->h ? reader(q, (Ty *)a->h) : NULL;
    if (r) own = 1;
    names = cons(r ? show_type(norm(c, (Ty *)a->h)) : "_", names);
    readers = cons(r ? r : t_var("rv_gd"), readers);
  }
  if (!declared && own) s = xfmt("%s‹%s›", h, sjoin(lrev(cons(show_type(norm(c, cls)), names)), " → "));
  if (!hhas(q->natives, s)) hset(c->taken, s, classes);
  native_of(q, s, h, lrev(readers), w); need(q, st, s);
  return s;
}

/* ------------------------------------------------------------------ the code of a term */
/* a connective: its operands are statements */
static int is_connective(const char *h) {
  for (int i = 0; conn_v[i][0]; i++) if (!strcmp(conn_v[i][0], h) || !strcmp(conn_v[i][1], h)) return 1;
  return is_conn_o(h);
}
static Term *q_term(Quoter *q, QS *st, Term *t, L *ib, L *outer, int typed);
static Term *written(Quoter *q, QS *st, Term *v, L *loc);
static Term *formula(Quoter *q, QS *st, Term *t, L *ib, L *outer, int typed);
static Term *set_code(Quoter *q, QS *st, Term *s, L *ib, L *outer);
/* the code, or NULL when the term has none (a function, a record) */
static Term *try_code(Quoter *q, QS *st, Term *t, L *ib, L *outer) {
  Handler h;
  if (TRY(h)) { Term *r = q_term(q, st, t, ib, outer, 1); ENDTRY(h); return r; }
  if (cur_err.kind != E_PARSE && cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  return NULL;
}
/* the code of a statement that is made elsewhere: the named numbers in it are not those of this statement */
static Term *foreign(Quoter *q, QS *st, Term *code, const char *source) {
  if (!q->named) return code;
  return a2("cq_gd", source ? q_symbol(st, source) : a1("𝔮ⁿ", count(++q->made)), code);
}
/* an argument of a function with an evaluator: a closed one that is no number and no literal is a known value with the code of its term */
static Term *argument(Quoter *q, QS *st, Term *a, L *ib, L *outer) {
  int is_closed = closed(q, a, ib, outer);
  Term *code = is_closed ? try_code(q, st, a, ib, outer) : q_term(q, st, a, ib, outer, 1);
  if (!code) code = a1("𝔮ˢ", t_var("ᶜknown"));
  const char *h = head(code);
  return (h && in_list(h, written_forms)) || !is_closed || chain_of(a, NULL) || is_pair(a) ? code : a2("kn_gd", a, code);
}
/* does a character occur in the term? */
static int about_characters(Quoter *q, Term *t, L *ib, L *outer) {
  switch (t->tag) {
    case T_CHR: return 1;
    case T_VAR: {
      Ty *c = NULL;
      for (L *l = ib; l; l = l->t) if (!strcmp(((Param *)l->h)->name, t->s)) c = ((Param *)l->h)->ty;
      if (!c) c = loc_lookup(outer, t->s);
      L *sg = c ? NULL : sigs_of(q->c, t->s);
      if (sg) c = (Ty *)sg->h;
      return c && mentions_class(norm(q->c, c), "𝕮");
    }
    case T_APP: if (about_characters(q, t->f, ib, outer)) return 1; for (L *a = t->args; a; a = a->t) if (about_characters(q, (Term *)a->h, ib, outer)) return 1; return 0;
    case T_LAM: case T_QUOTE: return about_characters(q, t->body, ib, outer);
    default: return 0;
  }
}
/* a class whose equality is known to be that of the codes; for any other class the record says it when the program runs */
static int faithful(Quoter *q, Ty *c0) {
  Ty *c = norm(q->c, c0);
  if (c->tag != TY_K || !in_list(c->name, faithful_classes)) return 0;
  for (L *a = c->args; a; a = a->t) if (!(((Ty *)a->h)->tag == TY_K && is_static(((Ty *)a->h)->name)) && !faithful(q, (Ty *)a->h)) return 0;
  return 1;
}
static Term *two(Term *op, Term *x, Term *y) { return x && y ? app_s("bi_sv", l3(op, x, y)) : NULL; }
/* a == b in the class c, as the code of a statement; NULL when it is the application of the equality of the class to two open terms */
static Term *equal(Quoter *q, QS *st, Ty *c0, Term *a, Term *b, L *ib, L *outer) {
  Ty *c = norm(q->c, c0);
  int truth = ty_eq(c, bool_ty);
  if (truth || domain_of(q->c, c) >= 0) {
    Term *x = q_term(q, st, a, ib, outer, 1), *y = q_term(q, st, b, ib, outer, 1);
    return two(t_var(truth ? "ᶜ⇔" : "ᶜ≐"), x, y);
  }
  if (ty_is_k(c, "Set") || ty_is_k(c, "Dset")) {
    Term *x = set_code(q, st, a, ib, outer), *y = x ? set_code(q, st, b, ib, outer) : NULL;
    if (y) return two(q_code(st, "≐ᶜ"), x, y);
  }
  L *x = NULL, *y = NULL, *ds = NULL;        /* two lists, or two pairs, that are written out: part by part */
  int parts = 0;
  if (ty_is_k(c, "𝔏") && chain_of(a, &x) && chain_of(b, &y)) {
    if (llen(x) != llen(y)) return t_var("fl_sv");
    parts = 1;
  } else if (ty_is_k(c, "𝔓") && is_pair(a) && is_pair(b)) { parts = 1; x = a->args; y = b->args; ds = c->args; }
  if (parts) {
    L *every = NULL; int none = 0;
    for (; x && y; x = x->t, y = y->t) {
      Term *e = equal(q, st, ds ? (Ty *)ds->h : (Ty *)c->args->h, (Term *)x->h, (Term *)y->h, ib, outer);
      if (!e) none = 1;
      every = cons(e, every);
      if (ds) ds = ds->t;
    }
    return none ? NULL : a1("andl_sv", list_term(lrev(every)));
  }
  if (!datum(q->c, c)) return NULL;
  Term *r = record_of(q->c, c), *sides[2] = { a, b };
  int opened[2] = { a->tag == T_QUOTE || !closed(q, a, ib, outer), b->tag == T_QUOTE || !closed(q, b, ib, outer) };
  if (opened[0] && opened[1] && (chain_of(a, NULL) || is_pair(a) || chain_of(b, NULL) || is_pair(b))) return NULL;
  for (int i = 0; i < 2; i++) sides[i] = opened[i] ? q_term(q, st, sides[i], ib, outer, 1) : a2("dt_gd", r, sides[i]);
  native_of(q, "≐ⱽ", "≐ⱽ", l3(t_var("rv_gd"), t_var("rv_gd"), t_var("rv_gd")), t_var("wv_gd")); need(q, st, "≐ⱽ");
  Term *opaque = q_symbol(st, "≐ⱽ");
  if (faithful(q, c)) return two(t_var("ᶜ≐"), sides[0], sides[1]);
  return app_s("eqc_gd", cons(r, cons(a1("𝔮ˢ", t_var("ᶜ≐")), l3(opaque, sides[0], sides[1]))));
}
/* the code of a set (a finite set, a definition set or a set over a number class) as a term of lib/sets.imo, whose elements the engine knows; NULL when the
   set is open and not written with these operations */
static Term *set_code(Quoter *q, QS *st, Term *s, L *ib, L *outer) {
  Checker *c = q->c;
  L *loc = scope_of(ib, outer), *xs;
  if (s->tag == T_QUOTE) return q_term(q, st, s->body, ib, outer, 1);
  const char *h = head(s);
  if (h) {
    if (is_setb(s) && ((Term *)lnth(s->args, 4))->tag == T_VAR) {
      const char *x = ((Term *)lnth(s->args, 4))->s;
      need(q, st, x);
      Term *k = q_code(st, x), *body = q_term(q, st, (Term *)lnth(s->args, 5), ib, outer, 1);
      return two(t_var("ᶜsetb"), a1("𝔮ˢ", k), a2("cl_st", k, body));
    }
    if (!strcmp(h, "to_set") && llen(s->args) == 2 && chain_of((Term *)s->args->t->h, &xs)) {
      L *codes = NULL;
      for (; xs; xs = xs->t) codes = cons(q_term(q, st, (Term *)xs->h, ib, outer, 1), codes);
      return a1("en₂_gd", list_term(lrev(codes)));
    }
    const Op *op = op_of(set_ops, h);
    if (op && llen(s->args) > op->k) {
      L *parts = NULL;
      for (L *a = ldrop(op->k, s->args); a; a = a->t) { Term *p = set_code(q, st, (Term *)a->h, ib, outer); if (!p) return NULL; parts = cons(p, parts); }
      parts = lrev(parts);
      if (!strcmp(op->op, "-")) return (Term *)parts->h;
      Term *code = q_code(st, op->op);
      return parts->t ? two(code, (Term *)parts->h, (Term *)parts->t->h) : a2("un_sv", code, (Term *)parts->h);
    }
  }
  if (s->tag == T_VAR && !loc_member(loc, s->s) && hhas(q->defs, s->s)) {
    DefEnt *d = (DefEnt *)hget(q->defs, s->s);
    if (!d->params && (needs_free(c, s->s) || is_head(d->body, "setbᴰ"))) return set_code(q, st, d->body, NULL, NULL);
  }
  Ty *k = class_of(c, s, loc);
  if (!k) return NULL;
  k = norm(c, k);
  if (set_elem(c, k)) return q_term(q, st, s, ib, outer, 1);
  if (k->tag != TY_K || !closed(q, s, ib, outer)) return NULL;
  if (!strcmp(k->name, "𝔏")) { Term *w = writer(q, k); return w ? a2("un_sv", t_var("ᶜenum"), a1("▶", t_app(w, l1(s)))) : NULL; }
  int finite = !strcmp(k->name, "Set");
  if (!finite && strcmp(k->name, "Dset")) return NULL;
  Term *r = try_record(c, (Ty *)k->args->h);
  if (!r) return NULL;
  if (finite) return a2(domain_of(c, (Ty *)k->args->h) >= 0 ? "cls_enum" : "es_gd", r, s);
  native_of(q, "∈ᴰ", "∈ᴰ", l2(t_var("rv_gd"), t_var("rv_gd")), t_var("wv_gd")); need(q, st, "∈ᴰ");
  Term *in = q_code(st, "∈ᴰ"), *named = try_code(q, st, s, ib, outer);
  Term *body = two(in, a1("𝔮ᵛ", nat(1)), a2("kn_gd", s, named ? named : a1("𝔮ˢ", t_var("ᶜknown"))));
  return app_s("ds_gd", l3(r, s, two(t_var("ᶜsetb"), a1("𝔮ˢ", t_var("ᶜelt")), a1("𝔮ˡ", body))));
}
static Term *where(QS *st, Term *holds, Term *value) { Term *none = q_symbol(st, "undefᴷ"); return a2("apps", a1("𝔮ˢ", t_var("ᶜ⋔")), list_term(l3(holds, value, none))); }
static Term *negated(Term *e, int no) { return e && no ? a2("un_sv", t_var("ᶜ¬"), e) : e; }
static int is_char(Quoter *q, Term *a, L *loc) { Ty *c = class_of(q->c, a, loc); return c && ty_is_k(norm(q->c, c), "𝕮"); }
/* the terms whose code is not the application of a symbol: equalities in a class of codes, memberships, conditionals, labels */
static Term *special(Quoter *q, QS *st, const char *h, L *args, L *ib, L *outer) {
  Checker *c = q->c;
  L *loc = scope_of(ib, outer);
  int n = llen(args), characters = 0;
  const Op *op = op_of(equalities, h);
  if (op && n == op->k + 2) {
    Term *a = (Term *)lnth(args, op->k), *b = (Term *)lnth(args, op->k + 1);
    Ty *k = class_of(c, a, loc);
    if (!k || k->tag == TY_F) k = class_of(c, b, loc);
    Term *rec = (Term *)args->h;
    if (op->k && rec->tag == T_VAR && !strcmp(rec->s, "verdictᴷ")) k = kk("Verdict");      /* a statement and a verdict */
    return k ? negated(equal(q, st, k, a, b, ib, outer), !strcmp(op->op, "*")) : NULL;
  }
  int relation = (!strcmp(h, "≐") || !strcmp(h, "≠")) && n == 2, known = under_c(q, h);
  if (relation || known) for (L *a = args; a && !characters; a = a->t) characters = about_characters(q, (Term *)a->h, ib, outer);
  if (relation && characters && is_char(q, (Term *)args->h, loc) && is_char(q, (Term *)args->t->h, loc))
    return negated(equal(q, st, kk("𝕮"), (Term *)args->h, (Term *)args->t->h, ib, outer), !strcmp(h, "≠"));
  if (known && characters) {
    int numbers = 0, any = 0;
    for (L *e = sigs_of(c, h); e; e = e->t) { L *ps; Ty *r; ty_chain((Ty *)e->h, &ps, &r); for (; ps; ps = ps->t) if (domain_of(c, (Ty *)ps->h) >= 0) numbers = 1; }
    for (L *a = args; a && numbers && !any; a = a->t) any = is_char(q, (Term *)a->h, loc);
    if (any) {
      Term *out = q_symbol(st, h);           /* a character among numbers is its number, ord(c) */
      for (L *l = args; l; l = l->t) {
        Term *a = (Term *)l->h;
        Term *x = !is_char(q, a, loc) ? q_term(q, st, a, ib, outer, 1) : closed(q, a, ib, outer) ? a1("𝔮ⁿ", a) : q_term(q, st, a1("ord", a), ib, outer, 1);
        out = a2("𝔮ᵃ", out, x);
      }
      return out;
    }
  }
  Term *last = n ? (Term *)lnth(args, n - 1) : NULL, *before = n > 1 ? (Term *)lnth(args, n - 2) : NULL;
  if ((!strcmp(h, "∈ˢ") && n == 3) || (!strcmp(h, "∈ᴰ") && n == 2)) {
    Term *s = set_code(q, st, last, ib, outer);
    return s ? two(t_var("ᶜ∈ᶜ"), q_term(q, st, before, ib, outer, 1), s) : NULL;
  }
  if (in_list(h, labels) && n >= 2) {        /* a labelled value is the value when it is in the set, and else no value */
    Term *s = set_code(q, st, before, ib, outer);
    if (!s) return NULL;
    Term *value = q_term(q, st, last, ib, outer, 1);
    return where(st, two(t_var("ᶜ∈ᶜ"), value, s), value);
  }
  op = op_of(set_rels, h);
  if (op && n == op->k + 2) {
    Term *a = set_code(q, st, before, ib, outer), *b = set_code(q, st, last, ib, outer);
    return a && b ? two(q_code(st, op->op), a, b) : NULL;
  }
  op = op_of(set_ops, h);
  if (!strcmp(h, "setbᴰ") || (op && !strcmp(op->op, "-") && n == op->k + 1)) return set_code(q, st, app_s(h, args), ib, outer);
  if (in_list(h, arguments) && n >= 3) {     /* the value of a function at an argument that is in its domain, and else no value */
    Term *s = set_code(q, st, (Term *)lnth(args, n - 3), ib, outer);
    if (!s) return NULL;
    Term *holds = two(t_var("ᶜ∈ᶜ"), q_term(q, st, before, ib, outer, 1), s), *value = q_term(q, st, last, ib, outer, 1);
    return where(st, holds, value);
  }
  if (in_list(h, conditionals) && n >= 3) {
    L *xs = l1(formula(q, st, (Term *)args->h, ib, outer, 1));
    for (L *a = args->t; a; a = a->t) xs = cons(q_term(q, st, (Term *)a->h, ib, outer, 1), xs);
    return a2("apps", a1("𝔮ˢ", t_var("ᶜ⋔")), list_term(lrev(xs)));
  }
  return NULL;
}
/* a symbol of the class Verdict */
static int free_verdict(Quoter *q, Term *t, L *ib, L *outer) {
  if (t->tag != T_VAR || !q_free(q, t->s)) return 0;
  Ty *k = NULL;
  for (L *l = ib; l; l = l->t) if (!strcmp(((Param *)l->h)->name, t->s)) k = ((Param *)l->h)->ty;
  L *sg = sigs_of(q->c, t->s);
  if (!k && !loc_member(outer, t->s) && sg) k = (Ty *)sg->h;
  return k && ty_is_k(norm(q->c, k), "Verdict");
}
/* the code of t in the place of a statement: a symbol of the class Verdict says there that it is true (vs_gd of lib/ground.imo does the same after a
   function is unfolded) */
static Term *formula(Quoter *q, QS *st, Term *t, L *ib, L *outer, int typed) {
  Term *s = t;
  while (head(s) && in_list(head(s), transparent) && llen(s->args) == 1) s = (Term *)s->args->h;
  if (typed && head(s) && in_list(head(s), conditionals) && llen(s->args) == 3) {
    L *xs = NULL;
    for (L *a = s->args; a; a = a->t) xs = cons(formula(q, st, (Term *)a->h, ib, outer, 1), xs);
    return a2("apps", a1("𝔮ˢ", t_var("ᶜ⋔")), list_term(lrev(xs)));
  }
  if (s->tag == T_VAR && !strcmp(s->s, "𝐔")) { need(q, st, "𝐔"); return q_symbol(st, "𝐔"); }
  if (typed && free_verdict(q, s, ib, outer)) return equal(q, st, kk("Verdict"), s, t_var("𝐓"), ib, outer);
  return q_term(q, st, t, ib, outer, typed);
}
/* the code of a term.  ib: binders inside the quote (innermost last: Param*) with their classes; outer: classes of variables bound outside (LocEnt*) */
static Term *q_term(Quoter *q, QS *st, Term *t, L *ib, L *outer, int typed) {
  int nnames = llen(ib);
  switch (t->tag) {
    case T_QUOTE: return formula(q, st, t->body, ib, outer, typed);
    case T_CHR: case T_STR: if (typed) return a2("dt_gd", t_var(t->tag == T_CHR ? "charᴷ" : "strᴷ"), t); return a1("𝔮ⁿ", t);
    case T_NUM: return a1("𝔮ⁿ", t);
    case T_VAR: {
      const char *n = t->s;
      int idx = -1, i = 0;
      for (L *l = ib; l; l = l->t, i++) if (!strcmp(((Param *)l->h)->name, n)) idx = i;
      if (idx >= 0) return a1("𝔮ᵛ", nat(nnames - idx));
      Ty *oc = loc_lookup(outer, n);
      if (oc) {
        Term *lf = leaf(q, t, oc);
        if (lf) return lf;
        if (is_prop(q->c, oc) || set_elem(q->c, oc)) return foreign(q, st, a1("code_rd", t), n);      /* a statement or a set: its value is its code */
        int k = domain_of(q->c, oc), pos = 0;
        if (k == 0 || k == 1) return a2("nm_gd", t, q_symbol(st, n));      /* a real or complex argument is known by its name only */
        for (L *l = outer; l && strcmp(((LocEnt *)l->h)->name, n); l = l->t) pos++;
        return a1("𝔮ᵛ", nat(nnames + 1 + pos));
      }
      if (q_free(q, n)) { need(q, st, n); return q_symbol(st, n); }
      if (typed && !strcmp(n, "𝐔")) return a2("dt_gd", t_var("verdictᴷ"), t);
      DefEnt *d = (DefEnt *)hget(q->defs, n);
      L *sg = sigs_of(q->c, n);
      if (typed && !d && sg) {
        int all = 1;
        for (L *s = sg; s; s = s->t) if (!is_value_class(q, (Ty *)s->h)) all = 0;
        if (all) return number_leaf(q, t, (Ty *)sg->h);
      }
      if (d && !hhas(q->stmt, n) && !needs_free(q->c, n)) { Term *lf = leaf(q, t, d->cls); if (lf) return lf; }
      Term *hole = placeholder(q, n);
      if (hole) return hole;          /* it stands in the statement, not in the table: another statement does not demand it */
      need(q, st, n);
      return q_symbol(st, n);
    }
    case T_APP: {
      const char *h = head(t);
      if (h && !strcmp(h, "unknown")) return t_app(t_var("𝔮ᵘ"), t->args);          /* a placeholder: no code, so whoever reads it demands it */
      int bound = h && loc_member(outer, h);
      for (L *l = ib; l && h; l = l->t) if (!strcmp(((Param *)l->h)->name, h)) bound = 1;
      if (h && (!strcmp(h, "setb") || is_quantify(h)) && llen(t->args) == 2 && ((Term *)t->args->h)->tag == T_VAR && q_free(q, ((Term *)t->args->h)->s)) {
        const char *s = ((Term *)t->args->h)->s;                                /* (setb x φ) binds x: the code of φ is a λ-code */
        int inside = 0;
        for (L *l = ib; l; l = l->t) if (!strcmp(((Param *)l->h)->name, s)) inside = 1;
        if (!inside) {
          need(q, st, s);
          Param *x = NEW(Param); L *sg = sigs_of(q->c, s); x->name = s; x->ty = sg ? (Ty *)sg->h : NULL;
          Term *body = formula(q, st, (Term *)t->args->t->h, lappend(ib, l1(x)), outer, typed);
          Term *f = q_term(q, st, t->f, ib, outer, typed);
          return a2("𝔮ᵃ", a2("𝔮ᵃ", f, q_symbol(st, s)), a1("𝔮ˡ", body));
        }
      }
      if (typed) {
        if (h && in_list(h, evaluated) && !free_in(t, ib, NULL) && !mentions(q->c, t, names_of(NULL, outer)))      /* found by evaluation, without a symbol: evaluated in front of the statement around it */
          return foreign(q, st, !strcmp(h, "propⱽ") ? written(q, st, (Term *)t->args->h, outer) : a1("code_rd", quote_replace(q, st, t, outer)), NULL);
        int here = h && !bound;
        if (here && in_list(h, transparent) && llen(t->args) == 1) return q_term(q, st, (Term *)t->args->h, ib, outer, typed);
        if (closed(q, t, ib, outer)) { Term *lf = leaf(q, t, class_of(q->c, t, scope_of(ib, outer))); if (lf) return lf; }
        if (here) {
          Term *done = special(q, st, h, t->args, ib, outer);
          if (done) return done;
          const char *s = native(q, st, h, t, llen(t->args), scope_of(ib, outer));
          if (s) {
            Term *out = q_symbol(st, s);
            for (L *a = t->args; a; a = a->t) { Term *x = argument(q, st, (Term *)a->h, ib, outer); out = a2("𝔮ᵃ", out, x); }
            return out;
          }
        }
      }
      Term *out = q_term(q, st, t->f, ib, outer, typed);
      int parts = typed && h && !bound && is_connective(h);
      for (L *a = t->args; a; a = a->t) { Term *qa = (parts ? formula : q_term)(q, st, (Term *)a->h, ib, outer, typed); out = a2("𝔮ᵃ", out, qa); }
      return out;
    }
    case T_LAM: {
      Term *o = q_term(q, st, t->body, lappend(ib, t->ps), outer, typed);
      for (L *p = t->ps; p; p = p->t) o = a1("𝔮ˡ", o);
      return o;
    }
    default: parse_err(xfmt("a statement cannot be written as a code: %s", t->tag == T_EMBED ? "embed" : "asc"));
  }
}

/* ------------------------------------------------------------------ a function at closed arguments */
static Term *inlined(Quoter *q, Term *t, L *env) {
  switch (t->tag) {
    case T_APP: {
      const char *h = head(t);
      if (h && value_of(env, h)) h = NULL;
      L *as = NULL;
      DefEnt *d = h && hhas(q->exact, h) ? (DefEnt *)hget(q->defs, h) : NULL;
      if (d && llen(t->args) >= llen(d->params)) {
        L *inner = NULL, *p = d->params, *ps = NULL, *classes; Ty *res;
        ty_chain(d->cls, &classes, &res);
        int grown = q->grown + nodes(d->body), any = 0;
        for (L *a = t->args; a; a = a->t) {
          Term *v = with_values((Term *)a->h, env);
          if (open_in(v, env, NULL)) v = NULL;
          if (v) grown += nodes(v);
          if (!p) continue;
          if (v) any = 1;
          inner = with_value(inner, (const char *)p->h, v);
          Param *x = NEW(Param); x->name = (const char *)p->h; ps = cons(x, ps);
          if (classes) { if (!has_var((Ty *)classes->h)) x->ty = (Ty *)classes->h; classes = classes->t; }
          p = p->t;
        }
        if (any && grown <= MAX_INLINE) {
          q->grown = grown;
          Term *f = t_lam(lrev(ps), inlined(q, d->body, inner));
          for (L *a = t->args; a; a = a->t) as = cons(inlined(q, (Term *)a->h, env), as);
          return t_app(f, lrev(as));
        }
      }
      if (h && (!strcmp(h, "label_in") || !strcmp(h, "dom_in")) && llen(t->args) >= 5) {      /* the guard at the term of the argument */
        Term *v = with_values((Term *)lnth(t->args, 4), env), *guard = (Term *)lnth(t->args, 2);
        int i = 0, stated = guard->tag == T_LAM && !open_in(v, env, NULL);
        for (L *a = t->args; a; a = a->t, i++) {
          Term *x = i == 2 && stated ? t_lam(guard->ps, a1("truthⱽ", t_quote(a2("∈ᶜ", v, with_values((Term *)lnth(t->args, 3), env)), unknown_only(around(guard->body), env))))
                    : inlined(q, (Term *)a->h, env);
          as = cons(x, as);
        }
        return t_app(t->f, lrev(as));
      }
      Term *f = inlined(q, t->f, env);
      for (L *a = t->args; a; a = a->t) as = cons(inlined(q, (Term *)a->h, env), as);
      return t_app(f, lrev(as));
    }
    case T_LAM: return t_lam(t->ps, inlined(q, t->body, with_params(env, t->ps)));
    case T_QUOTE: return with_values(t, env);
    default: return t;
  }
}
/* a definition of the program in which every call of a function at closed arguments has the body of the function, whose statements are about the terms of
   the arguments and not about their names: a relation of two reals that is decided from the terms need not be from the names */
Term *at_closed_arguments(Quoter *q, L *params, Term *body) {
  if (!q->exact->n) return body;
  L *env = NULL;
  for (L *p = params; p; p = p->t) env = with_value(env, (const char *)p->h, NULL);
  q->grown = nodes(body);
  return inlined(q, body, env);
}

/* ------------------------------------------------------------------ the table of definitions */
/* the code of the definition of a name of the program, or of one of the functions of lib/prove.imo that a proof unfolds */
static Term *written_definition(Quoter *q, QS *st, const char *name) {
  DefEnt *d = (DefEnt *)hget(q->defs, name);
  int own = d != NULL;
  if (!d) d = (DefEnt *)hget(q->prelude, name);
  if (!d) parse_err(xfmt("no definition for %s to write as a code", name));
  L *ps = NULL; Ty *cl = d->cls;
  for (L *p = d->params; p; p = p->t) {
    Param *pp = NEW(Param); pp->name = (const char *)p->h;
    Ty *n = own ? norm(q->c, cl) : NULL;
    if (n && n->tag == TY_K && llen(n->args) == 2) { pp->ty = (Ty *)n->args->h; cl = (Ty *)n->args->t->h; }
    else if (own) cl = ty_f();
    ps = lappend(ps, l1(pp));
  }
  Term *out = q_term(q, st, d->body, ps, NULL, own);
  for (L *p = d->params; p; p = p->t) out = a1("𝔮ˡ", out);
  return out;
}
/* is no part of the class c open (the elements of an empty list)?  An open class cannot be written */
static int known_class(Ty *c) {
  if (c->tag != TY_K) return 0;
  for (L *a = c->args; a; a = a->t) if (!known_class((Ty *)a->h)) return 0;
  return 1;
}
static Term *definition_code(Quoter *q, QS *st, const char *name) {
  FreeP *f = q_free(q, name);
  if (f) {                                   /* a free parameter of domain k:  ⌜𝔲 k⌝, with the record of its class and the set of its domain */
    Term *out = a2("𝔮ᵃ", q_symbol(st, "𝔲"), a1("𝔮ⁿ", count(f->dom)));
    if (f->dom == 8) {                       /* and the number of the values when it is known to be small */
      Ty *c = (Ty *)sigs_of(q->c, name)->h;
      Term *r = try_record(q->c, c);
      int64_t size = class_size(q->c, c);
      out = a2("𝔮ᵃ", out, a1("𝔮ⁿ", a2("⊗", r ? r : t_var("∅ᴷ"), count(size > 0 ? size : 0))));
    }
    Guard *g = (Guard *)hget(q->c->guards, name);
    Term *s = g ? set_code(q, st, g->set, NULL, NULL) : NULL;
    if (s && f->dom != 8) out = a2("𝔮ᵃ", out, a1("𝔮ⁿ", count(0)));
    return s ? a2("𝔮ᵃ", out, s) : out;
  }
  Native *n = (Native *)hget(q->natives, name);
  if (n) {
    DefEnt *d = (DefEnt *)hget(q->defs, n->f);
    int renames = d && d->body->tag == T_APP && d->body->f->tag == T_VAR && !strcmp(d->body->f->s, "asᴰ");      /* it only gives a value another class (from_C of a class declaration): a statement keeps its name */
    Term *def = d && !renames ? written_definition(q, st, n->f) : t_var("nx_gd");
    L *classes = (L *)hget(q->c->taken, name), *ps = NULL, *xs = NULL;
    Term *function = t_var(n->f);
    int mapping = 0, i = 0;
    for (L *k = classes; k; k = k->t) if (k->h && ty_is_k(norm(q->c, (Ty *)k->h), "→")) mapping = 1;
    if (mapping) {                           /* it takes a function: with the classes of its arguments, which the printer needs */
      for (L *k = classes; k; k = k->t) {
        Param *p = NEW(Param);
        p->name = scat("ξ", undigit(xfmt("%d", ++i))); p->ty = k->h && known_class((Ty *)k->h) ? (Ty *)k->h : NULL;
        ps = cons(p, ps); xs = cons(t_var(p->name), xs);
      }
      function = t_lam(lrev(ps), app_s(n->f, lrev(xs)));
    }
    return app_s("nat_gd", cons(list_term(n->readers), l3(n->w, function, def)));
  }
  return written_definition(q, st, name);
}
/* is the quoted term a set (class Cls D), not a statement? */
static int is_set_term(Quoter *q, Term *t) {
  const char *f = head(t);
  if (!f) return 0;
  if (is_set_op(f)) return !is_set_rel(f);
  DefEnt *d = (DefEnt *)hget(q->defs, f);
  if (!d) return 0;
  L *ps; Ty *r;
  ty_chain(d->cls, &ps, &r);
  return set_elem(q->c, r) != NULL;
}
/* (f ε⌜⌝ …), or (f′ SYSTEM ε⌜⌝ …) when the program installs a system and f depends on it */
static Term *with_table(Quoter *q, const char *f, Term *code) {
  L *as = code ? l1(code) : NULL;
  const char *u = q->c->sys ? row(under, f) : NULL;
  as = cons(t_var(ENV_NAME), as);
  return u ? app_s(u, cons(t_var(q->c->sys), as)) : app_s(f, as);
}
/* does the statement contain a parameter other than x? */
static int others(Quoter *q, Term *t, const char *x) {
  switch (t->tag) {
    case T_VAR: return strcmp(t->s, x) && !is_binder(t->s) && needs_free(q->c, t->s);
    case T_APP: if (others(q, t->f, x)) return 1; for (L *a = t->args; a; a = a->t) if (others(q, (Term *)a->h, x)) return 1; return 0;
    case T_LAM: case T_QUOTE: return others(q, t->body, x);
    default: return 0;
  }
}
/* { x in C | φ } over a class of codes: the finite set of the solutions when φ is solved, else the set of the guard */
static Term *set_builder(Quoter *q, QS *st, L *args, L *loc) {
  Term *guard = quote_replace(q, st, (Term *)lnth(args, 3), loc), *x = (Term *)lnth(args, 4), *phi = (Term *)lnth(args, 5), *code = NULL;
  if (x->tag == T_VAR && phi->tag == T_QUOTE && !others(q, phi->body, x->s)) {
    need(q, st, x->s);
    code = try_code(q, st, phi->body, NULL, phi->loc);
  }
  if (!code) return app_s("built_setᴰ", l3(args->t->h, args->t->t->h, guard));
  Term *solved = app_s("solved_gd", l3(t_var(ENV_NAME), q_code(st, x->s), code));
  return app_s("solved_setᴰ", lappend(ltake(3, args), l2(guard, solved)));
}
/* replace every statement φ by  simplify′ ε⌜⌝ ⌜φ⌝, every set S by  set′ ε⌜⌝ ⌜S⌝ */
/* the statement that a verdict v without a symbol makes: true or false when it is decided, else the statement that is written (docs/spec Definition
   13.4: a search whose budget does not decide it is a neutral term); a value, as `undetermined`, is no statement */
static Term *written(Quoter *q, QS *st, Term *v, L *loc) {
  Term *code = try_code(q, st, v, NULL, loc);
  Term *made = quote_replace(q, st, v, loc);
  return code && !is_head(code, "dt_gd") ? a2("writtenⱽ", made, code) : a1("code_rd", a1("propⱽ", made));
}
/* does the term contain a statement that a verdict makes, or one for every element of a list? */
int has_verdict(Term *t) {
  if (t->tag == T_LAM) return has_verdict(t->body);
  if (t->tag != T_APP) return 0;
  if (is_head(t, "propⱽ") || is_head(t, "∀ᴸ") || is_head(t, "∃ᴸ") || has_verdict(t->f)) return 1;
  for (L *a = t->args; a; a = a->t) if (has_verdict((Term *)a->h)) return 1;
  return 0;
}
/* the term with every statement φ replaced by  simplify′ ε⌜⌝ ⌜φ⌝, every set S by  set′ ε⌜⌝ ⌜S⌝.  loc: the classes of the variables around t */
Term *quote_replace(Quoter *q, QS *st, Term *t, L *loc) {
  switch (t->tag) {
    case T_QUOTE: { Term *cd = formula(q, st, t->body, NULL, t->loc, 1); return with_table(q, is_set_term(q, t->body) ? "set′" : "simplify′", cd); }
    case T_VAR: return view(t) ? with_table(q, view(t), NULL) : t;
    case T_APP: {                            /* a view of a statement reads the statement as it is written, not its normal form */
      if (is_head(t, CODED)) {               /* a set about a parameter is printed as its set term (docs/spec Definition 13.3) */
        Term *s = set_code(q, st, (Term *)t->args->h, NULL, NULL);
        if (!s) print_err("a set about a free parameter that is not written with set-builders, enumerations and their operations has no value to print");
        return with_table(q, "set′", s);
      }
      if (is_setb(t)) return set_builder(q, st, t->args, loc);
      if (is_head(t, "propⱽ") && llen(t->args) == 1 && !mentions(q->c, (Term *)t->args->h, names_of(NULL, loc))) {
        Term *s = written(q, st, (Term *)t->args->h, loc);
        return is_head(s, "code_rd") ? (Term *)s->args->h : with_table(q, "simplify′", s);
      }
      if (is_head(t, "∀ᴸ") || is_head(t, "∃ᴸ")) {
        L *as = NULL;
        for (L *a = t->args; a; a = a->t) as = cons(quote_replace(q, st, (Term *)a->h, loc), as);
        return with_table(q, "simplify′", a1("code_rd", t_app(t->f, lrev(as))));
      }
      int v = view(t->f) != NULL;
      Term *f2 = quote_replace(q, st, t->f, loc);
      L *as = NULL;
      for (L *a = t->args; a; a = a->t) {
        Term *x = (Term *)a->h, *y = v && x->tag == T_QUOTE ? q_term(q, st, x->body, NULL, x->loc, 1) : quote_replace(q, st, x, loc);
        Ty *k = v && x->tag != T_QUOTE ? class_of(q->c, x, loc) : NULL;
        as = cons(k && is_prop(q->c, k) ? a1("code_rd", y) : y, as);
      }
      return t_app(f2, lrev(as));
    }
    case T_LAM: {
      for (L *p = t->ps; p; p = p->t) { Param *x = (Param *)p->h; loc = loc_insert(loc, x->name, x->ty ? x->ty : ty_f()); }
      return t_lam(t->ps, quote_replace(q, st, t->body, loc));
    }
    default: return t;
  }
}
/* the one table of definitions for the whole program */
Term *quote_table(Quoter *q, QS *st) {
  L *entries = NULL;   /* (name, term) pairs */
  for (int k = 0; k < llen(st->needed); k++) {           /* quoting a definition can need more definitions */
    const char *name = (const char *)lnth(st->needed, k);
    Term *cd = q_code(st, name);
    Term *dc = definition_code(q, st, name);
    entries = cons(l2((void *)name, a2("⊗", cd, dc)), entries);
  }
  entries = lrev(entries);
  L *first = NULL, *rest = NULL;
  int nun = llen(q->frees);
  /* in declaration order, the names that set-builders bind before them: {x in D | x + y == 3} is written so */
  for (int pass = 0; pass < 2; pass++) for (int u = 0; u < nun; u++) if (is_binder(((FreeP *)lnth(q->frees, u))->name) == !pass)
    for (L *e = entries; e; e = e->t) if (!strcmp((const char *)((L *)e->h)->h, ((FreeP *)lnth(q->frees, u))->name)) first = cons(((L *)e->h)->t->h, first);
  for (L *e = entries; e; e = e->t) if (!q_free(q, (const char *)((L *)e->h)->h)) rest = cons(((L *)e->h)->t->h, rest);
  return list_term(lappend(lrev(first), lrev(rest)));
}
