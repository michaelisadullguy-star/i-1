/* program.c -- loader / driver for i-1 programs (counterpart of pymo/imo.py).
   A file is read in the notation chosen by its extension (x.bin.imo, x.hum.imo, x.imo = spec) or by section headers (@bin @spec @hum); every
   section is translated to spec statements, the whole program is checked by the class checker, and the definitions are run by the evaluator.
   A symbol defined by  (sym "x")  is a FREE PARAMETER (docs/predicates.md §2): its value cannot be demanded (E_DEMAND).  A symbol defined by
   (unknown "x")  is a placeholder: demanding it ends the run with  x unknown  (E_PLACEHOLDER). */
#include "cimo.h"
#include <sys/stat.h>

static Program *new_program(void) {
  Program *p = NEW(Program);
  Doc1 *d1 = doc1_parse(DOC1);
  Doc2 *d2 = doc2_remap(doc2_parse(DOC2), d1);
  p->doc1 = d1; p->doc2 = d2; p->hum = mk_hum(d2);
  p->checker = new_checker();
  Hash *ov = overload_table(d2);
  for (int i = 0; i < ov->n; i++) hset(p->checker->overloads, ov->keys[i], ov->vals[i]);
  for (L *l = d2->entries; l; l = l->t) {
    Entry *e = (Entry *)l->h;
    if (!strcmp(e->role, "class") && llen(e->rhs) == 1) hset(p->checker->class_names, e->hum, e->rhs->h);
  }
  /* spec symbol -> its human name (reverse doc 2: the first entry that has it on its right) */
  for (L *l = d2->entries; l; l = l->t) {
    Entry *e = (Entry *)l->h;
    if (strcmp(e->role, "value") && strcmp(e->role, "infixl") && strcmp(e->role, "infixr") && strcmp(e->role, "infix") && strcmp(e->role, "prefix")) continue;
    for (L *x = e->rhs; x; x = x->t) if (!hhas(p->checker->human, (const char *)x->h)) hset(p->checker->human, (const char *)x->h, (void *)e->hum);
  }
  p->notation_of = hnew(); p->defined = hnew();
  p->cstat = 1024; p->statements = NEWN(Triple, p->cstat);
  return p;
}
static void add_stmt(Program *p, const char *file, Stmt *st, int trusted) {
  if (p->nstat >= p->cstat) {
    Triple *n = NEWN(Triple, p->cstat * 2);
    memcpy(n, p->statements, sizeof(Triple) * (size_t)p->nstat);
    p->statements = n; p->cstat *= 2;
  }
  Triple *t = &p->statements[p->nstat++];
  t->file = file; t->st = st; t->trusted = trusted;
}
/* the last complete state of a trace, if the text is a trace */
static char *last_state(const char *text) {
  int start = -1;
  if (!starts_with(text, "@state ")) return NULL;
  int end = rfind_sub(text, "\n@end");
  if (end >= 0) start = rfind_sub(ssub(text, 0, end), "@state ");
  if (start < 0) return NULL;
  char *body = ssub(text, start, end - start), *nl = strchr(body, '\n');
  return nl ? nl + 1 : "";
}
/* a state of a trace (docs/spec Definition 10.12): a program of the core calculus, which is not class-checked again */
static void add_state(Program *p, const char *state, const char *name) {
  int k = find_sub(state, "\n@symbols", 0);
  const char *text = k < 0 ? state : ssub(state, 0, k), *symbols = k < 0 ? "" : state + k + 9;
  for (L *l = split_on(symbols, "\n"); l; l = l->t) {
    int i = find_sub((const char *)l->h, " := ", 0);
    if (i < 0) continue;
    char *a = ssub((const char *)l->h, 0, i), *b = strip((const char *)l->h + i + 4);
    doc1_add_local(p->doc1, a, b);
    p->doc1->local = cons(l2(a, b), p->doc1->local);
  }
  L *lines = NULL;
  for (L *l = split_on(text, "\n"); l; l = l->t)
    if (starts_with((const char *)l->h, "@out ")) p->out_mode = strip((const char *)l->h + 5); else lines = cons(l->h, lines);
  for (L *x = parse_statements(bin_to_spec_text(sjoin(lrev(lines), "\n"), p->doc1)); x; x = x->t) add_stmt(p, name, (Stmt *)x->h, 0);
  p->checker->unchecked = 1;
}
/* add the text of a file (or of a string) in the given default notation */
static void add_text(Program *p, const char *text, const char *name, int trusted, const char *notation) {
  const char *out_mode = p->out_mode, *state = last_state(text);
  if (state) { add_state(p, state, name); return; }
  L *lines = NULL;
  for (L *l = split_on(text, "\n"); l; l = l->t) {
    const char *ln = (const char *)l->h;
    L *words = split_ws(ln);
    if (llen(words) == 2 && !strcmp((const char *)words->h, "@notation")) {      /* docs/spec, section 18.3, M3 */
      const char *w = (const char *)words->t->h;
      if (!strcmp(w, "1")) parse_err(xfmt("%s is written for the notation 1, in which != is the inequality; now /= is the inequality and != compares the codes: write /= for !=, then say @notation 2", name));
      if (strcmp(w, "2")) parse_err(xfmt("%s: @notation takes 1 or 2, not %s", name, w));
      lines = cons("", lines);
      continue;
    }
    if (llen(words) == 2 && !strcmp((const char *)words->h, "@out")) {
      const char *w = (const char *)words->t->h;
      if (!strcmp(w, "bin") || !strcmp(w, "spec") || !strcmp(w, "hum")) { out_mode = w; lines = cons("", lines); continue; }
      parse_err(xfmt("%s: @out takes bin, spec or hum, not %s", name, w));
    }
    if (llen(words) == 2 && !strcmp((const char *)words->h, "@system")) {
      if (p->sys_name) parse_err(xfmt("%s: a program installs at most one system: %s is in force", name, p->sys_name));
      p->sys_file = name; p->sys_name = (const char *)words->t->h;
      lines = cons("", lines);
      continue;
    }
    lines = cons((void *)ln, lines);
  }
  char *text2 = sjoin(lrev(lines), "\n");
  p->out_mode = out_mode;
  for (L *s = split_sections(text2, notation); s; s = s->t) {
    Section *sec = (Section *)s->h;
    L *sts;
    if (!strcmp(sec->mode, "spec")) sts = parse_statements(sec->text);
    else if (!strcmp(sec->mode, "bin")) sts = parse_statements(bin_to_spec_text(sec->text, p->doc1));
    else sts = hum_statements(p->hum, sec->text);
    if (!trusted) for (L *x = sts; x; x = x->t) if (((Stmt *)x->h)->kind == S_DEF) hset(p->notation_of, ((Stmt *)x->h)->name, (void *)sec->mode);
    for (L *x = sts; x; x = x->t) add_stmt(p, name, (Stmt *)x->h, trusted);
  }
}
static int is_file_p(const char *path) { struct stat sb; return stat(path, &sb) == 0 && S_ISREG(sb.st_mode); }
static char *replace_all(const char *s, const char *a, const char *b) { return sjoin(split_on(s, a), b); }
/* add a file; a bin program brings its local symbol table (x.sbl next to x.bin.imo) */
static void add_file(Program *p, SourceFile *f, int trusted) {
  const char *path = f->path;
  int k = rfind_sub(path, ".imo");
  char *before = k >= 0 ? ssub(path, 0, k) : (char *)path;
  char *local = scat(replace_all(replace_all(replace_all(before, ".bin", ""), ".hum", ""), ".spec", ""), ".sbl");
  int uses_bin = !strcmp(default_notation(path), "bin") || contains_sub(scat("\n", f->text), "\n@bin");
  if (uses_bin && is_file_p(local)) {
    extern char *read_utf8_file(const char *path, char **err);
    char *err = NULL;
    char *tbl = read_utf8_file(local, &err);
    if (!tbl) parse_err(xfmt("%s: %s", local, err));
    for (L *l = split_on(tbl, "\n"); l; l = l->t) {
      const char *line = (const char *)l->h;
      if (contains_sub(line, " := ") && !starts_with(line, "⍝")) {
        L *parts = split_on(line, " := ");
        if (llen(parts) != 2) parse_err(xfmt("bad line in %s", basename_of(local)));
        char *a = strip((const char *)parts->h), *b = strip((const char *)parts->t->h);
        if (hhas(p->doc1->s2b, a)) continue;
        const char *other = (const char *)hget(p->doc1->b2s, b);
        if (other)
          parse_err(xfmt("%s: local code %s for %s is already doc 1's code for %s (doc 1 grew: regenerate the local table with  i1.py translate … --to bin)", basename_of(local), b, a, other));
        doc1_add_local(p->doc1, a, b);
      }
    }
  }
  add_text(p, f->text, path, trusted, default_notation(path));
}

/* ------------------------------------------------------------------ checking */
static int class_or_stmt(Ty *ty) {
  Ty *cur = ty;
  while (cur->tag == TY_K && !strcmp(cur->name, "→") && llen(cur->args) == 2) cur = (Ty *)cur->args->t->h;
  return ty_eq(cur, kk("𝒦")) || ty_eq(cur, kk("𝒮"));
}
#define SYMBOL_G "((sym …) in …)"       /* stands for an ascribed name in the estimate of free_of */
/* names referenced by a term (outside bound), with overloads expanded; added to the hash */
static void refs(Term *t, Hash *bound, Hash *overloads, Hash *out) {
  switch (t->tag) {
    case T_VAR:
      if (hhas(bound, t->s)) return;
      if (hhas(overloads, t->s)) { for (L *l = (L *)hget(overloads, t->s); l; l = l->t) hset(out, (const char *)l->h, out); }
      else hset(out, t->s, out);
      return;
    case T_APP: refs(t->f, bound, overloads, out); for (L *a = t->args; a; a = a->t) refs((Term *)a->h, bound, overloads, out); return;
    case T_LAM: {
      Hash *bd = hcopy(bound);
      for (L *p = t->ps; p; p = p->t) hset(bd, ((Param *)p->h)->name, bd);
      refs(t->body, bd, overloads, out);
      return;
    }
    case T_ASC:
      if (applied_to(t->body, "sym") && !ty_is_k(t->ty, "Param")) hset(out, SYMBOL_G, out);
      refs(t->body, bound, overloads, out);
      return;
    case T_EMBED: {
      Hash *bd = hcopy(bound);
      for (L *p = t->ps; p; p = p->t) hset(bd, ((Param *)p->h)->name, bd);
      refs(t->body, bd, overloads, out);
      return;
    }
    default: return;
  }
}
/* before checking: what the program defines, which of its names are free parameters (defined by sym, of a class other than Param), which it declares
   and never defines, and a first estimate of which definitions need the value of a free parameter */
static void free_of(Checker *c, Triple *stmts, int n) {
  Hash *defined = hnew(), *classes = hnew(), *by_sym = hnew();
  hclear(c->program); hclear(c->undefined); hclear(c->raw_taint); hclear(c->taint);
  c->embedded = NULL; c->frees = NULL;
  Hash *uses = hnew();   /* name -> Hash of referenced names */
  for (int i = 0; i < n; i++) {
    Stmt *s = stmts[i].st;
    if (s->kind == S_DEF) {
      hset(defined, s->name, defined);
      if (stmts[i].trusted) continue;
      if (applied_to(s->body, "sym")) hset(by_sym, s->name, by_sym);
      Hash *bound = hnew(), *out = hnew();
      for (L *p = s->params; p; p = p->t) hset(bound, (const char *)p->h, bound);
      refs(s->body, bound, c->overloads, out);
      hset(uses, s->name, out);
    } else if (s->kind == S_DECL && !stmts[i].trusted && !hhas(classes, s->name)) hset(classes, s->name, s->ty);
  }
  Hash *tainted = hnew();
  hset(tainted, SYMBOL_G, tainted);
  for (int i = 0; i < classes->n; i++) {     /* in declaration order */
    const char *name = classes->keys[i];
    if (!hhas(by_sym, name) || ty_is_k((Ty *)classes->vals[i], "Param")) continue;
    FreeP *f = NEW(FreeP); f->name = name; f->dom = -1;
    c->frees = cons(f, c->frees);
    hset(tainted, name, tainted);
  }
  c->frees = lrev(c->frees);
  for (int i = 0; i < n; i++) {
    Stmt *s = stmts[i].st;
    if (stmts[i].trusted) continue;
    if (s->kind == S_DECL && !hhas(defined, s->name) && !class_or_stmt(s->ty)) hset(c->undefined, s->name, c);
    if (s->kind == S_DEF && hhas(classes, s->name)) {
      ProgEnt *e = (ProgEnt *)hget(c->program, s->name);
      if (!e) { e = NEW(ProgEnt); e->ty = (Ty *)hget(classes, s->name); hset(c->program, s->name, e); }
      e->ndefs++;
    }
  }
  for (int i = 0; i < n; i++) {              /* (the definition of a library name counts: the program's is then its second) */
    ProgEnt *e = stmts[i].trusted && stmts[i].st->kind == S_DEF ? (ProgEnt *)hget(c->program, stmts[i].st->name) : NULL;
    if (e) e->ndefs++;
  }
  for (int go = 1; go;) {
    go = 0;
    for (int i = 0; i < uses->n; i++) {
      if (hhas(tainted, uses->keys[i])) continue;
      Hash *u = (Hash *)uses->vals[i];
      int hit = 0;
      for (int j = 0; j < u->n && !hit; j++) if (hhas(tainted, u->keys[j])) hit = 1;
      if (hit) { hset(tainted, uses->keys[i], tainted); go = 1; }
    }
  }
  for (int i = 0; i < tainted->n; i++) if (!is_free(c, tainted->keys[i])) hset(c->raw_taint, tainted->keys[i], c);
}
/* the 'files' of the statements the checker adds: the table of definitions, the symbols of embedded declarations */
#define QUOTE_F "<quote>"
#define EMBED_F "<embed>"
/* main is evaluated, so its value may not need that of a free parameter (docs/spec, Definition 13.3): a main about one is a statement.  The error names
   the first free parameter that its value needs. */
typedef struct Todo { Term *t; Hash *bound; struct Todo *next; } Todo;
static Todo **enqueue(Todo **tail, Term *t, Hash *bound) { Todo *x = NEW(Todo); x->t = t; x->bound = bound; *tail = x; return &x->next; }
static void ground_main(Program *p) {
  Checker *c = p->checker;
  int *b = (int *)hget(c->taint, "main");
  if (p->errors || c->unchecked || !b || !*b) return;
  if (ty_is_k((Ty *)sigs_of(c, "main")->h, CODED)) return;      /* (a set term is printed as it stands) */
  Hash *defs = hnew(), *seen = hnew();
  const char *file = "", *found = "";
  for (int i = p->nstat - 1; i >= 0; i--) {
    Stmt *s = p->statements[i].st, *r = p->resolved[i];
    if (p->statements[i].trusted) continue;
    if (r && r->kind == S_DEF && !hhas(defs, r->name)) hset(defs, r->name, r);
    if (s->kind == S_DEF && !strcmp(s->name, "main")) file = p->statements[i].file;
  }
  Todo *todo = NULL, **tail = &todo;
#define ENTER(n) do { Stmt *d_ = (Stmt *)hget(defs, n); if (d_) { Hash *bd_ = hnew(); for (L *q_ = d_->params; q_; q_ = q_->t) hset(bd_, (const char *)q_->h, bd_); tail = enqueue(tail, d_->body, bd_); } } while (0)
  ENTER("main");
  for (; todo; todo = todo->next) {
    Term *t = todo->t;
    if (t->tag == T_VAR && !hhas(todo->bound, t->s) && !hhas(seen, t->s)) {
      hset(seen, t->s, seen);
      if (is_free(c, t->s)) { found = t->s; break; }
      int *q = (int *)hget(c->taint, t->s);
      if (q && *q) ENTER(t->s);
    } else if (t->tag == T_APP) {
      tail = enqueue(tail, t->f, todo->bound);
      for (L *a = t->args; a; a = a->t) tail = enqueue(tail, (Term *)a->h, todo->bound);
    } else if (t->tag == T_LAM) {
      Hash *bd = hcopy(todo->bound);
      for (L *q = t->ps; q; q = q->t) hset(bd, ((Param *)q->h)->name, bd);
      tail = enqueue(tail, t->body, bd);
    }
  }
#undef ENTER
  L *sg = sigs_of(c, "main");
  ErrRec *er = NEW(ErrRec);
  er->file = file; er->what = "main";
  er->msg = xfmt("its value needs the free parameter %s, which has no value: a main about a free parameter is a statement (class Prop), not a %s",
                 c_hum_name(c, found), sg ? show_type((Ty *)sg->h) : "");
  p->errors = l1(er);
}
static int is_app(Term *t, const char *h, int n) { return t->tag == T_APP && t->f->tag == T_VAR && !strcmp(t->f->s, h) && llen(t->args) == n; }
/* the names of the functions in the table of a translated program: a row (code, nat_gd … f …) is that of f at one class */
static void function_rows(Program *p, Term *t) {
  for (; is_app(t, "∷", 2); t = (Term *)t->args->t->h) {
    Term *pair = (Term *)t->args->h;
    if (pair->tag != T_APP || llen(pair->args) != 2) continue;
    Term *code = (Term *)pair->args->h, *row = (Term *)pair->args->t->h;
    if (!is_app(row, "nat_gd", 4) || code->tag != T_APP || ((Term *)code->args->h)->tag != T_NUM) continue;
    Term *f = (Term *)lnth(row->args, 2);
    L *classes = NULL;
    if (f->tag == T_LAM) { for (L *x = lrev(f->ps); x; x = x->t) classes = cons(((Param *)x->h)->ty, classes); f = f->body->f; }
    const char *name = doc1_name_code(p->doc1, ((Term *)code->args->h)->s, f->s);
    if (classes) hset(p->checker->taken, name, classes);
  }
}
/* program-local codes (doc 1 format) for the program's own symbols, assigned when the program is checked and in a fixed order */
static void codes_of(Program *p) {
  Checker *c = p->checker;
  for (L *u = c->frees; u; u = u->t) doc1_code(p->doc1, ((FreeP *)u->h)->name, 1);
  for (int i = 0; i < p->nstat; i++) {
    Stmt *s = p->statements[i].st;
    if (s->kind == S_DECL && !p->statements[i].trusted && strcmp(s->name, ENV_NAME) && hhas(c->sigs, s->name)) doc1_code(p->doc1, s->name, 1);
  }
  for (int i = 0; i < p->nstat; i++) {
    Stmt *s = p->resolved[i];
    if (s && s->kind == S_DEF && !strcmp(s->name, ENV_NAME)) { function_rows(p, s->body); break; }
  }
}
static void quote_program(Program *p) {
  L *sts = NULL;
  for (int i = p->nstat - 1; i >= 0; i--) { StTrust *e = NEW(StTrust); e->trusted = p->statements[i].trusted; e->st = p->resolved[i]; sts = cons(e, sts); }
  Doc1 *d1;
  Quoter *qr = mk_quoter(p->checker, sts, p->doc1, &d1);
  QS *st = NEW(QS); st->doc = d1; st->needed = NULL;
  Stmt **repl = NEWN(Stmt *, p->nstat);
  for (int i = 0; i < p->nstat; i++) {
    Stmt *r = p->resolved[i];
    if (!r || r->kind != S_DEF) continue;
    Term *body = p->statements[i].trusted ? r->body : at_closed_arguments(qr, r->params, r->body);
    if (!has_quote(body) && (p->statements[i].trusted || !has_verdict(body))) continue;
    L *sg = sigs_of(p->checker, r->name), *classes = NULL, *loc = NULL;
    Ty *res;
    if (sg && !sg->t) ty_chain((Ty *)sg->h, &classes, &res);
    for (L *x = r->params; x; x = x->t) { loc = loc_insert(loc, (const char *)x->h, classes ? (Ty *)classes->h : ty_f()); if (classes) classes = classes->t; }
    repl[i] = s_def(r->name, r->params, quote_replace(qr, st, body, loc));
  }
  Term *tab = quote_table(qr, st);
  for (int i = 0; i < p->nstat; i++) if (repl[i]) p->resolved[i] = repl[i];
  p->doc1 = st->doc;
  Ty *env_ty = ty_k("𝔏", l1(ty_k("𝔓", l2(kk("𝔇"), kk("𝔔")))));
  Handler h;
  if (TRY(h)) { declare(p->checker, ENV_NAME, env_ty); ENDTRY(h); }
  else { if (cur_err.kind == E_CLASS) eval_err(xfmt("quote: ε⌜⌝ declaration: %s", cur_err.msg)); raise_err(cur_err.kind, cur_err.msg); }
  int at = 0;
  while (at < p->nstat && p->statements[at].trusted) at++;
  Stmt *decl_st = s_decl(ENV_NAME, env_ty), *def_st = s_def(ENV_NAME, NULL, tab);
  /* insert (decl_st, def_st) at `at` in both arrays */
  Triple *ns = NEWN(Triple, p->nstat + 2 + 16);
  Stmt **nr = NEWN(Stmt *, p->nstat + 2 + 16);
  memcpy(ns, p->statements, sizeof(Triple) * (size_t)at);
  memcpy(nr, p->resolved, sizeof(Stmt *) * (size_t)at);
  ns[at].file = QUOTE_F; ns[at].st = decl_st; ns[at].trusted = 0; nr[at] = decl_st;
  ns[at + 1].file = QUOTE_F; ns[at + 1].st = def_st; ns[at + 1].trusted = 0; nr[at + 1] = def_st;
  memcpy(ns + at + 2, p->statements + at, sizeof(Triple) * (size_t)(p->nstat - at));
  memcpy(nr + at + 2, p->resolved + at, sizeof(Stmt *) * (size_t)(p->nstat - at));
  p->statements = ns; p->resolved = nr; p->nstat += 2; p->cstat = p->nstat + 16;
}
/* check one statement: 1 and the resolved statement (or the statement as written), or 0 and the class error */
static int check_one(Checker *c, Triple *tr, Stmt **out, Err *err) {
  Handler h;
  Stmt *nw = NULL;
  if (TRY(h)) { nw = check_statement(c, tr->st, tr->trusted); ENDTRY(h); *out = nw ? nw : tr->st; return 1; }
  if (cur_err.kind != E_CLASS) raise_err(cur_err.kind, cur_err.msg);
  *err = cur_err;
  return 0;
}
static L *args_of(Term *t, const char *h) { return t && t->tag == T_APP && t->f->tag == T_VAR && !strcmp(t->f->s, h) ? t->args : NULL; }
/* the names that  data T = K(…) | …  defines besides T:  K, is_K, K_1, …  (they stand in the record of T), with the name of the record */
static void made_by_data(Stmt *st, Hash *made) {
  if (st->kind != S_DEF) return;
  L *xs = args_of(st->body, "dataᴷ");
  while (xs && xs->t) xs = xs->t;
  for (L *k = xs ? args_of((Term *)xs->h, "∷") : NULL; k; k = args_of((Term *)k->t->h, "∷")) {
    L *con = args_of((Term *)k->h, "⊗");
    if (!con || !con->t || ((Term *)con->h)->tag != T_STR) continue;
    const char *n = ((Term *)con->h)->s;
    hset(made, n, (void *)st->name); hset(made, scat("is_", n), (void *)st->name);
    int j = 0;
    for (L *f = args_of((Term *)con->t->h, "∷"); f; f = args_of((Term *)f->t->h, "∷")) hset(made, xfmt("%s_%d", n, ++j), (void *)st->name);
  }
}
/* check the program: class errors are collected in `errors`; the statements that mention a relation on ℝ[i] or a free parameter are then written as codes */
typedef struct Checked { Triple tr; Stmt *res; } Checked;
static L *checked(L *l, const char *file, Stmt *st, int trusted, Stmt *res) {
  Checked *x = NEW(Checked);
  x->tr.file = file; x->tr.st = st; x->tr.trusted = trusted; x->res = res;
  return cons(x, l);
}
static ErrRec *err_rec(const char *file, const char *what, const char *msg) { ErrRec *e = NEW(ErrRec); e->file = file; e->what = what; e->msg = msg; return e; }
/* the system of the  @system  line: a constant of the class System or FormalSystem, of the program or of the library; an error record, or NULL */
static ErrRec *install_system(Program *p) {
  Checker *c = p->checker;
  const char *name = p->sys_name;
  Ty *cls = NULL;
  if (!name) return NULL;
  for (int i = 0; i < p->nstat && !cls; i++) if (!p->statements[i].trusted && p->statements[i].st->kind == S_DECL && !strcmp(p->statements[i].st->name, name)) cls = p->statements[i].st->ty;
  if (!cls) {
    L *o = (L *)hget(c->overloads, name);
    if (o) name = (const char *)o->h;
    L *sg = sigs_of(c, name);
    if (sg) cls = (Ty *)sg->h;
  }
  if (!cls) return err_rec(p->sys_file, "@system", scat("undeclared symbol ", p->sys_name));
  int formal = ty_eq(cls, kk("FormalSystem"));
  if (!formal && !ty_eq(cls, kk("System"))) return err_rec(p->sys_file, "@system", xfmt("%s has the class %s, not System or FormalSystem", p->sys_name, show_type(cls)));
  install(c, name, formal);
  p->sys_name = name;
  return NULL;
}
static int is_main(Stmt *s) { return s && s->kind == S_DEF && !strcmp(s->name, "main") && !s->params; }
/* a main of the class Cls(C) that contains a symbol is printed as its set term (docs/spec Definition 13.3): for a class C that is not a number class its
   value is the code of this term */
static void set_main(Program *p) {
  Checker *c = p->checker;
  L *sg = sigs_of(c, "main");
  Ty *k = sg ? norm(c, (Ty *)sg->h) : NULL;
  if (!k || !ty_is_k(k, "Dset") || !datum(c, (Ty *)k->args->h)) return;
  int symbolic = 0;
  for (int i = 0; i < p->nstat && !symbolic; i++) symbolic = is_main(p->resolved[i]) && is_symbolic(c, p->resolved[i]->body);
  if (!symbolic) return;
  Ty *coded = ty_k(CODED, k->args);
  for (int i = 0; i < p->nstat; i++) {
    Stmt *s = p->resolved[i];
    if (is_main(s)) p->resolved[i] = s_def("main", NULL, app_s(CODED, l1(s->body)));
    else if (s && s->kind == S_DECL && !strcmp(s->name, "main")) p->resolved[i] = s_decl("main", coded);
  }
  hset(c->sigs, "main", l1(coded));
}
/* main demands the specifications of the definitions that it uses.  duties: the definition with it, its message, the name of its statement */
static void specified_main(Program *p, L *duties) {
  if (!duties) return;
  Hash *bodies = hnew(), *seen = hnew();
  for (int i = 0; i < p->nstat; i++) if (p->resolved[i] && p->resolved[i]->kind == S_DEF) hset(bodies, p->resolved[i]->name, p->resolved[i]->body);
  for (L *todo = l1("main"); todo;) {
    const char *n = (const char *)todo->h;
    todo = todo->t;
    if (hhas(seen, n)) continue;
    hset(seen, n, seen);
    Term *b = (Term *)hget(bodies, n);
    if (!b) continue;
    Hash *used = hnew();
    names_in(b, used);
    for (int j = 0; j < used->n; j++) todo = cons(used->keys[j], todo);
  }
  for (int i = 0; i < p->nstat; i++) {
    if (!is_main(p->resolved[i])) continue;
    Term *body = p->resolved[i]->body;
    for (L *d = duties; d; d = d->t) {
      L *x = (L *)d->h;
      if (hhas(seen, (const char *)x->h)) body = app_s("specᴷ", l3(t_str((const char *)x->t->h), app_s("truthⱽ", l1(t_var((const char *)x->t->t->h))), body));
    }
    p->resolved[i] = s_def("main", NULL, body);
  }
}
/* a main of the class Verdict that contains a symbol or a quantifier has the class Prop (docs/spec Definition 13.3) */
static void statement_main(Program *p) {
  set_main(p);
  Checker *c = p->checker;
  L *sg = sigs_of(c, "main");
  if (!sg || !ty_is_k(norm(c, (Ty *)sg->h), "Verdict")) return;
  for (int i = 0; i < p->nstat; i++) {
    Stmt *s = p->resolved[i];
    Term *t = s && s->kind == S_DEF && !strcmp(s->name, "main") && !s->params ? applied_to(s->body, "truthⱽ") : NULL;
    if (!t || !is_open(c, t)) continue;
    p->resolved[i] = s_def("main", NULL, t);
    for (int j = 0; j < p->nstat; j++) if (p->resolved[j] && p->resolved[j]->kind == S_DECL && !strcmp(p->resolved[j]->name, "main")) p->resolved[j] = s_decl("main", prop_ty);
    hset(c->sigs, "main", l1(prop_ty));
    return;
  }
}
/* the symbols of the embedded declarations of a statement are declared in front of it */
static L *with_symbols(Checker *c, L *all) {
  for (L *m = lrev(c->embedded); m; m = m->t) {
    const char *nm = (const char *)((L *)m->h)->h;
    Stmt *d = s_decl(nm, (Ty *)((L *)m->h)->t->h), *f = s_def(nm, NULL, app_s("sym", l1(t_str(base_name(nm)))));
    all = checked(all, EMBED_F, d, 0, d);
    all = checked(all, EMBED_F, f, 0, f);
  }
  c->embedded = NULL;
  return all;
}
static void check(Program *p) {
  int k = 0;
  for (int i = 0; i < p->nstat; i++) if (strcmp(p->statements[i].file, QUOTE_F) && strcmp(p->statements[i].file, EMBED_F)) p->statements[k++] = p->statements[i];
  p->nstat = k;
  Checker *c = p->checker;
  free_of(c, p->statements, p->nstat);
  L *errors = NULL, *all = NULL, *duties = NULL;
  Hash *made = hnew();                         /* the functions that a class declaration makes, with the record of the class */
  c->duties = NULL;
  for (int i = 0; i < p->nstat; i++) {
    Triple *tr = &p->statements[i];
    Stmt *out = NULL; Err e;
    if (!tr->trusted && !p->own) {             /* the first statement of the program itself */
      p->own = 1;
      ErrRec *er = install_system(p);
      if (er) errors = cons(er, errors);
    }
    if (!tr->trusted) made_by_data(tr->st, made);
    if (!check_one(c, tr, &out, &e)) {
      ErrRec *er = NEW(ErrRec);
      er->file = tr->file; er->msg = e.msg;
      er->what = tr->st->kind == S_DEF || tr->st->kind == S_DECL ? tr->st->name : pp_statement(tr->st);
      if (hhas(made, er->what)) er->what = (const char *)hget(made, er->what);
      int again = 0;                           /* one mistake in a class declaration is one error, not one for each function that it makes */
      for (L *x = errors; x; x = x->t) { ErrRec *o = (ErrRec *)x->h; if (!strcmp(o->file, er->file) && !strcmp(o->what, er->what) && !strcmp(o->msg, er->msg)) again = 1; }
      if (!again) errors = cons(er, errors);
      out = NULL;
    }
    all = with_symbols(c, all);
    L *owed = c->duties;
    c->duties = NULL;
    for (L *d = out ? owed : NULL; d; d = d->t) {      /* the statement that the domain of a specification is inside the declared one */
      char *name = xfmt("⊆‹%d›", llen(duties) + 1);
      Triple parts[2] = { { EMBED_F, s_decl(name, prop_ty), 0 }, { EMBED_F, s_def(name, NULL, (Term *)((L *)d->h)->t->h), 0 } };
      Stmt *res[2];
      int ok = check_one(c, &parts[0], &res[0], &e) && check_one(c, &parts[1], &res[1], &e);
      if (!ok) { errors = cons(err_rec(tr->file, tr->st->name, e.msg), errors); continue; }
      all = with_symbols(c, all);
      for (int j = 0; j < 2; j++) all = checked(all, EMBED_F, parts[j].st, 0, res[j]);
      duties = lappend(duties, l1(l3((void *)tr->st->name, ((L *)d->h)->h, name)));
    }
    all = checked(all, tr->file, tr->st, tr->trusted, out);
  }
  int n = llen(all);
  p->nstat = n; p->cstat = n + 16;
  p->statements = NEWN(Triple, p->cstat);
  p->resolved = NEWN(Stmt *, p->cstat);
  for (L *l = all; l; l = l->t) { n--; p->statements[n] = ((Checked *)l->h)->tr; p->resolved[n] = ((Checked *)l->h)->res; }
  n = p->nstat;
  /* the free parameters in declaration order */
  L *order = NULL; Hash *placed = hnew();
  for (int i = 0; i < n; i++) {
    Stmt *s = p->statements[i].st;
    if (s->kind != S_DECL || hhas(placed, s->name)) continue;
    for (L *f = c->frees; f; f = f->t) if (!strcmp(((FreeP *)f->h)->name, s->name)) { hset(placed, s->name, placed); order = cons(f->h, order); break; }
  }
  for (L *f = c->frees; f; f = f->t) if (!hhas(placed, ((FreeP *)f->h)->name)) order = cons(f->h, order);
  c->frees = lrev(order);
  L *dft = NULL;
  for (int i = 0; i < n; i++) if (!p->statements[i].trusted && p->resolved[i] && p->resolved[i]->kind == S_DEF) dft = cons(p->resolved[i], dft);
  settle_taint(c, lrev(dft));
  p->errors = lrev(errors);
  statement_main(p);
  ground_main(p);
  if (p->errors) return;
  specified_main(p, duties);
  codes_of(p);
  int any = 0, translated = hhas(c->sigs, ENV_NAME);      /* (it has its table already) */
  for (int i = 0; i < p->nstat; i++)
    if (p->resolved[i] && p->resolved[i]->kind == S_DEF && (has_quote(p->resolved[i]->body) || (!translated && !p->statements[i].trusted && has_verdict(p->resolved[i]->body)))) any = 1;
  if (any && !c->unchecked) quote_program(p);
  /* the definitions of the program, in de Bruijn form (those of the embedded prelude are erased when they are first needed) */
  hclear(p->defined);
  L *ud = NULL;
  for (int i = 0; i < p->nstat; i++) {
    Stmt *r = p->resolved[i];
    if (r && r->kind == S_DEF) {
      hset(p->defined, r->name, p->defined);
      if (i >= p->pre_count && !is_free(c, r->name)) { DefSrc *d = NEW(DefSrc); d->name = r->name; d->src = NEW(Source); d->src->core = erase_def(r->params, r->body); ud = cons(d, ud); }
    }
  }
  p->user_defs = lrev(ud);
}

/* ------------------------------------------------------------------ building */
L *user_statements(Program *p) {
  L *out = NULL;
  for (int i = 0; i < p->nstat; i++) if (!p->statements[i].trusted && p->resolved[i]) out = cons(p->resolved[i], out);
  return lrev(out);
}
/* the names that a term binds, and names with digits, written as they are in the spec and the binary notation: z1 is z₁ */
static void add_undigit(Hash *m, const char *n) { char *u = undigit(n); if (strcmp(u, n)) hset(m, n, u); }
static void binders(Term *t, Hash *m) {
  if (t->tag == T_APP) { binders(t->f, m); for (L *a = t->args; a; a = a->t) binders((Term *)a->h, m); }
  if (t->tag == T_LAM) { for (L *p = t->ps; p; p = p->t) add_undigit(m, ((Param *)p->h)->name); binders(t->body, m); }
}
static const char *renamed(const char *n, Hash *m) { const char *r = (const char *)hget(m, n); return r ? r : n; }
static Ty *rename_class(Ty *c, Hash *m) {
  if (!c || c->tag != TY_K) return c;
  L *as = NULL;
  for (L *a = c->args; a; a = a->t) as = cons(rename_class((Ty *)a->h, m), as);
  return ty_k(renamed(c->name, m), lrev(as));
}
static Term *rename_names(Term *t, Hash *m) {
  L *as = NULL;
  switch (t->tag) {
    case T_VAR: return hhas(m, t->s) ? t_var(renamed(t->s, m)) : t;
    case T_APP: for (L *a = t->args; a; a = a->t) as = cons(rename_names((Term *)a->h, m), as); return t_app(rename_names(t->f, m), lrev(as));
    case T_LAM:
      for (L *p = t->ps; p; p = p->t) { Param *q = NEW(Param); q->name = renamed(((Param *)p->h)->name, m); q->ty = rename_class(((Param *)p->h)->ty, m); as = cons(q, as); }
      return t_lam(lrev(as), rename_names(t->body, m));
    default: return t;
  }
}
static L *spelled(Program *p) {
  Hash *m = hnew();
  L *sts = user_statements(p), *out = NULL;
  for (L *l = sts; l; l = l->t) {
    Stmt *s = (Stmt *)l->h;
    if (s->kind == S_DECL) add_undigit(m, s->name);
    if (s->kind == S_DEF) { for (L *q = s->params; q; q = q->t) add_undigit(m, (const char *)q->h); binders(s->body, m); }
  }
  if (!m->n) return sts;
  doc1_rename(p->doc1, m);
  for (L *l = sts; l; l = l->t) {
    Stmt *s = (Stmt *)l->h;
    L *ps = NULL;
    for (L *q = s->params; q; q = q->t) ps = cons((void *)renamed((const char *)q->h, m), ps);
    out = cons(s->kind == S_DECL ? s_decl(renamed(s->name, m), rename_class(s->ty, m)) : s->kind == S_DEF ? s_def(renamed(s->name, m), lrev(ps), rename_names(s->body, m)) : s_fact(rename_names(s->body, m)), out);
  }
  return lrev(out);
}
char *spec_text(Program *p) {
  Buf *b = bnew();
  for (L *s = spelled(p); s; s = s->t) { badd(b, pp_statement((Stmt *)s->h)); baddc(b, '\n'); }
  return bstr(b);
}
char *bin_text(Program *p) { L *sts = spelled(p); return spec_statements_to_bin_text(sts, p->doc1, 1); }
char *local_table(Program *p) { return doc1_render(p->doc1, l1("program-local symbols (same format as doc 1)")); }
/* the modules that implement the primitive operations of the calculus (docs/spec §10.1, §10.5): their functions are total, and an application of one
   of them is a single step of a run */
static int primitive_module(const char *file) {
  static const char *names[] = { "logic.imo", "number.imo", "algebra.imo", "arith.imo", "text.imo", "code.imo", "verdict.imo", "class.imo", "prove.imo", NULL };
  for (int i = 0; names[i]; i++) if (!strcmp(names[i], basename_of(file))) return 1;
  return 0;
}
/* build the evaluator: the definitions of the embedded prelude are compiled when they are first needed */
void program_build(Program *p, int64_t steps, int dominate) {
  L *defs = NULL;
  for (int i = 0; i < p->pre_count; i++) {
    Stmt *r = p->resolved[i];
    if (r && r->kind == S_DEF) {
      DefSrc *d = NEW(DefSrc); d->name = r->name; d->src = NEW(Source);
      d->src->is_term = 1; d->src->primitive = primitive_module(p->statements[i].file); d->src->ps = r->params; d->src->term = r->body;
      defs = cons(d, defs);
    }
  }
  defs = lrev(defs);
  defs = lappend(defs, p->user_defs);
  L *extra = NULL;
  for (L *u = p->checker->frees; u; u = u->t) {
    const char *n = ((FreeP *)u->h)->name, *h = c_hum_name(p->checker, n);
    Extra *e = NEW(Extra); e->name = n;
    e->th = th_fail(E_DEMAND, xfmt("%s is a free parameter, so it has no value; use it in a statement — a relation such as %s == 1 — which is simplified, not evaluated", h, h));
    extra = cons(e, extra);
  }
  /* the placeholders of the program: every (unknown "x") is a global of its own (erase), whose value is the error  x unknown */
  Hash *lits = hnew();
  for (int i = 0; i < p->checker->program->n; i++) {
    const char *n = p->checker->program->keys[i];
    hset(lits, n, lits); hset(lits, c_hum_name(p->checker, n), lits); hset(lits, base_name(n), lits);
  }
  for (int i = 0; i < lits->n; i++) {
    Extra *e = NEW(Extra); e->name = scat(UNKNOWN_G, lits->keys[i]); e->th = th_fail(E_PLACEHOLDER, scat(lits->keys[i], " unknown"));
    extra = cons(e, extra);
  }
  p->machine = machine_build(defs, lrev(extra), dominate);
  if (steps >= 0) machine_bound(p->machine, (uint64_t)steps);
}
void set_index(Program *p, int n) { machine_set(p->machine, "indexᴷ", t_num(int_numeral_text(n))); }
/* a system is registered before the program runs: what is wrong with it is a static error (docs/spec Proposition 10.17 (ii)) */
void program_register(Program *p) {
  Handler h;
  if (!p->sys_name) return;
  if (TRY(h)) { m_apply_whnf(p->machine, program_val(p, p->sys_name), NULL, 0); ENDTRY(h); return; }
  if (cur_err.kind != E_REFUSED) raise_err(cur_err.kind, cur_err.msg);
  p->errors = lappend(p->errors, l1(err_rec(p->sys_file, p->sys_name, cur_err.msg)));
}
/* the globals that some definition of the program uses and nothing defines (checked programs only), sorted */
L *program_missing(Program *p) {
  if (p->errors) return NULL;
  Hash *out = hnew();
  for (L *d = p->user_defs; d; d = d->t) {
    L *stack = l1(((DefSrc *)d->h)->src->core);
    while (stack) {
      Core *c = (Core *)stack->h;
      stack = stack->t;
      if (c->tag == C_G) {
        if (!hhas(p->defined, c->g) && !starts_with(c->g, UNKNOWN_G)) hset(out, c->g, out);
      } else if (c->tag == C_L) stack = cons(c->f, stack);
      else if (c->tag == C_A) stack = cons(c->f, cons(c->x, stack));
    }
  }
  /* sort by bytes */
  int n = out->n;
  char **ks = NEWN(char *, n);
  for (int i = 0; i < n; i++) ks[i] = out->keys[i];
  for (int i = 1; i < n; i++) { char *x = ks[i]; int j = i - 1; while (j >= 0 && strcmp(ks[j], x) > 0) { ks[j + 1] = ks[j]; j--; } ks[j + 1] = x; }
  L *r = NULL;
  for (int i = n - 1; i >= 0; i--) r = cons(ks[i], r);
  return r;
}
Th *program_val(Program *p, const char *n) { return machine_global(p->machine, n); }

/* load the prelude and the files and check them */
Program *load_program(L *files, L *trusted_paths, int with_prelude) {
  Program *p = new_program();
  if (with_prelude) {
    for (int i = 0; LIB_NAMES[i]; i++) { SourceFile f = { LIB_NAMES[i], LIB_TEXTS[i] }; SourceFile *pf = NEW(SourceFile); *pf = f; add_file(p, pf, 1); }
    p->pre_count = p->nstat;
  }
  for (L *l = files; l; l = l->t) {
    SourceFile *f = (SourceFile *)l->h;
    add_file(p, f, lmem_str(f->path, trusted_paths));
  }
  check(p);
  return p;
}
