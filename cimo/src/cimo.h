/* cimo.h -- Cimo, the C interpreter of i-1: common declarations.  (The memory is managed by the Boehm collector.) */
#ifndef CIMO_H
#define CIMO_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <setjmp.h>
#include <gc.h>

#define NEW(T) ((T *)GC_MALLOC(sizeof(T)))
#define NEWN(T, n) ((T *)GC_MALLOC(sizeof(T) * (size_t)((n) > 0 ? (n) : 1)))

/* ------------------------------------------------------------------ lists (immutable singly linked) and strings */
typedef struct L { void *h; struct L *t; } L;
L *cons(void *h, L *t);
int llen(L *l);
L *lrev(L *l);
L *lappend(L *a, L *b);
void *lnth(L *l, int i);
L *ltake(int n, L *l);
L *ldrop(int n, L *l);
L *l1(void *x);
L *l2(void *x, void *y);
L *l3(void *x, void *y, void *z);
int lmem_str(const char *s, L *l);

typedef struct Buf { char *s; int n, cap; } Buf;
Buf *bnew(void);
void badd(Buf *b, const char *s);
void baddn(Buf *b, const char *s, int n);
void baddc(Buf *b, char c);
void baddcp(Buf *b, int cp);
char *bstr(Buf *b);

char *xfmt(const char *fmt, ...);
char *scat(const char *a, const char *b);
char *scat3(const char *a, const char *b, const char *c);
char *ssub(const char *s, int from, int len);
char *sjoin(L *parts, const char *sep);
int starts_with(const char *s, const char *p);
int ends_with(const char *s, const char *p);
int find_sub(const char *s, const char *p, int start);   /* -1 if none (byte offset) */
int rfind_sub(const char *s, const char *p);
int contains_sub(const char *s, const char *p);
L *split_on(const char *s, const char *sep);
L *split_ws(const char *s);
char *strip(const char *s);
const char *basename_of(const char *p);
int cp_is_ws(int c);

int *decode(const char *s, int *n);      /* the code points of a UTF-8 string */
char *encode_range(const int *cs, int lo, int hi);
char *cp_string(int c);
int utf8_error_at(const char *s, int n);   /* byte offset of the first invalid sequence, or -1 */

/* hash tables with string keys; iteration in insertion order */
typedef struct Hash { char **keys; void **vals; int n, cap; int *slots; int nslots; } Hash;
Hash *hnew(void);
void *hget(Hash *h, const char *k);
int hhas(Hash *h, const char *k);
void hset(Hash *h, const char *k, void *v);
Hash *hcopy(Hash *h);
void hclear(Hash *h);

/* ------------------------------------------------------------------ errors of the host (try/catch with setjmp) */
/* E_DEMAND: the value of a free parameter was demanded; E_PLACEHOLDER: a definition by `unknown` was (the text is the whole diagnostic: x unknown);
   E_REFUSED: the program failed with this reason (err); E_UNDEFINED: the result is undefined (⊥); E_HALTED: a resource bound ended the run */
enum { E_PARSE = 1, E_DEMAND, E_PLACEHOLDER, E_PRINT, E_EVAL, E_CLASS, E_UTF8, E_REFUSED, E_UNDEFINED, E_HALTED };
typedef struct Err { int kind; char *msg; } Err;
typedef struct Handler { jmp_buf jb; struct Handler *prev; } Handler;
extern Handler *hstack;
extern Err cur_err;
void raise_err(int kind, const char *msg) __attribute__((noreturn));
void parse_err(const char *msg) __attribute__((noreturn));
void print_err(const char *msg) __attribute__((noreturn));
void eval_err(const char *msg) __attribute__((noreturn));
void class_err(const char *msg) __attribute__((noreturn));
#define TRY(h) (((h).prev = hstack), (hstack = &(h)), setjmp((h).jb) == 0)
#define ENDTRY(h) (hstack = (h).prev)

/* ------------------------------------------------------------------ big integers */
typedef struct Big { int neg; int n; uint32_t *d; } Big;   /* magnitude little endian, no high zero limbs; zero: n = 0, neg = 0 */
Big *big_zero(void);
Big *big_one(void);
Big *big_of_i64(int64_t v);
Big *big_add(Big *a, Big *b);
Big *big_sub(Big *a, Big *b);
Big *big_mul(Big *a, Big *b);
Big *big_neg(Big *a);
int big_is_zero(Big *a);
int big_is_neg(Big *a);
int big_is_odd(Big *a);
Big *big_half(Big *a);                       /* exact half of an even number */
int big_cmp(Big *a, Big *b);
void big_divrem(Big *a, Big *b, Big **q, Big **r);
Big *big_gcd(Big *a, Big *b);
Big *big_parse_dec(const char *s);
Big *big_pow10(int k);
char *big_to_dec(Big *a);
int big_to_i64(Big *a, int64_t *out);        /* 1 if it fits */
double big_ratio_to_double(Big *num, Big *den);

/* ------------------------------------------------------------------ the base i-1 */
typedef struct GI { Big *re, *im; } GI;
typedef struct Digits { int n; unsigned char *d; } Digits;   /* least significant digit first */
GI val_digits(Digits ds);
int val_digits_small(Digits ds, int64_t *re, int64_t *im);   /* 1 when it fits (at most 100 significant digits) */
Digits to_digits(GI g);
Digits to_digits_i64(int64_t x, int64_t y);
char *numeral(Digits ds);
char *int_numeral_text(int64_t n);
Big *natural_of_numeral(const char *bits);   /* the natural number that a numeral of base i − 1 writes, NULL if it is none */
char *big_numeral_text(Big *n);
Digits trim_digits(Digits ds);
char *py_repr(const char *s);
char *fmt_g(int p, double x);

/* ------------------------------------------------------------------ syntax: classes, terms, statements, de Bruijn terms */
enum { TY_K, TY_V, TY_F };
typedef struct Ty { int tag; const char *name; L *args; } Ty;
Ty *ty_k(const char *name, L *args);
Ty *ty_v(const char *name);
Ty *ty_f(void);
Ty *kk(const char *name);
int ty_eq(Ty *a, Ty *b);
int has_var(Ty *t);      /* is there a class variable in it? */
int ty_is_k(Ty *t, const char *name);

enum { T_NUM, T_CHR, T_STR, T_VAR, T_APP, T_LAM, T_ASC, T_EMBED, T_QUOTE };
typedef struct Param { const char *name; Ty *ty; } Param;     /* ty may be NULL */
typedef struct LocEnt { const char *name; Ty *ty; } LocEnt;
typedef struct Term {
  int tag; const char *s; int c;
  struct Term *f; L *args;      /* App: f applied to args (Term*) */
  L *ps; struct Term *body;     /* Lam: params (Param*), body; Asc/Quote: body = the term; Embed ([{(sym "x") in D, …}] φ): names (Param*), φ */
  Ty *ty; L *loc;               /* Asc: class; Quote: LocEnt* list */
} Term;
Term *t_num(const char *s);
Term *t_chr(int c);
Term *t_str(const char *s);
Term *t_var(const char *n);
Term *t_app(Term *f, L *args);
Term *t_lam(L *ps, Term *body);
Term *t_asc(Term *e, Ty *ty);
Term *t_embed(L *names, Term *body);
Term *t_quote(Term *e, L *loc);
Term *app_s(const char *f, L *args);       /* (f args) with f a variable */
int term_eq(Term *a, Term *b);
Ty *label_class(const char *text, Term *set);     /* a set in the place of a class (docs/spec Definition 7.1) */
Term *label_set(Ty *c);                    /* the set of a label, NULL for a class */
char *label_text(Ty *c);                   /* the text of the set of a label, as it is written */

#define NO_CHAR 0x110000                /* the empty character '' (docs/spec Definition 11.5): the number after the last code point */
int is_static(const char *n);           /* is n the name of a static parameter of a class, that is, a numeral? */
int escaped(const int *cs, int n, int j, int *next);     /* what stands at j, after a backslash in a literal, and the next position */
char *char_text(int q, int c);          /* a character as it is written between the quotes q */
Term *text_term(const int *cs, int n, const char *nil, const char *conss);
enum { S_DEF, S_DECL, S_FACT };
typedef struct Stmt { int kind; const char *name; L *params; Term *body; Ty *ty; } Stmt;   /* Def name params body | Decl name ty | Fact body */
Stmt *s_def(const char *n, L *params, Term *body);
Stmt *s_decl(const char *n, Ty *ty);
Stmt *s_fact(Term *t);

enum { C_V, C_L, C_A, C_G };
typedef struct Core { int tag; int k; struct Core *f, *x; const char *g; } Core;
Core *c_v(int k);
Core *c_l(Core *b);
Core *c_a(Core *f, Core *x);
Core *c_g(const char *g);

L *loc_insert(L *loc, const char *n, Ty *t);
Ty *loc_lookup(L *loc, const char *n);
int loc_member(L *loc, const char *n);
int is_class_var(const char *n);
Ty *parse_class(const char *text);
char *show_type(Ty *t);
char *pp_type(Ty *t);
char *pp_term(Term *t);
char *pp_statement(Stmt *s);
char *repr_term(Term *t);
char *hs_show_list_str(L *xs);
L *parse_statements(const char *text);
char *str_literal(Term *t);              /* the text of a string literal, as written or as the binary notation writes it; NULL for any other term */
Term *applied_to(Term *t, const char *f);   /* the argument of (f a), f by its spec or its human name; NULL when t is not of that form */
#define UNKNOWN_G "unknown "             /* (unknown "x") is a global of its own, UNKNOWN_G x, whose value is the error  x unknown */
Core *erase(L *scope, Term *t);          /* scope: names, innermost first */
Core *erase_def(L *params, Term *body);

/* tokens of the spec notation */
enum { K_NL, K_OPEN, K_CLOSE, K_NUM, K_CHR, K_STR, K_NAME };
typedef struct Tok { int kind; const char *s; int c; int *cs; int n; } Tok;      /* K_STR: also its code points */
L *lex_spec(const char *text);

/* ------------------------------------------------------------------ layers: doc 1, bin notation */
typedef struct Doc1 { Hash *s2b, *b2s; L *local; const char *top; int size; } Doc1;     /* local: (name, code) pairs, newest first; top: the greatest code of size codes */
Doc1 *doc1_parse(const char *text);
Doc1 *doc1_copy(Doc1 *d);
const char *doc1_name_code(Doc1 *d, const char *digits, const char *f);
const char *doc1_code(Doc1 *d, const char *name, int allow_new);
void doc1_add_local(Doc1 *d, const char *a, const char *b);
void doc1_rename(Doc1 *d, Hash *m);                          /* other names (name -> new name) for local symbols, with the same codes */
char *doc1_render(Doc1 *d, L *header);
int is_bin_sym(const char *s);
char *bin_to_spec_text(const char *text, Doc1 *d);
char *spec_statements_to_bin_text(L *sts, Doc1 *d, int allow_new);
char *spec_term_to_bin(const char *text, Doc1 *d);
typedef struct Section { const char *mode; char *text; } Section;
L *split_sections(const char *text, const char *def);
const char *default_notation(const char *path);

/* ------------------------------------------------------------------ hum: doc 2 and the human notation */
typedef struct Entry { const char *hum; L *rhs; const char *role; int has_prec; int prec; } Entry;
typedef struct Doc2 { L *entries; Hash *by_hum; } Doc2;
typedef struct Hum { Doc2 *doc; Hash *infix; Hash *prefix; Hash *classes; } Hum;     /* infix: hum -> Entry*; prefix: hum -> Entry*; classes: those the program declares */
Doc2 *doc2_parse(const char *text);
Entry *doc2_find(Doc2 *d, const char *hum, const char **roles);       /* roles: NULL terminated */
Hash *overload_table(Doc2 *d);
Doc2 *doc2_remap(Doc2 *d, Doc1 *d1);
Hum *mk_hum(Doc2 *d);
typedef struct HTok { int kind; const char *s; int c; int *cs; int n; } HTok;          /* kinds: 1 num 2 str 3 chr 4 id 5 op */
L *lex_hum(const char *line);
char *show_htok(HTok *t);
Term *hum_expr_top(Hum *h, L *ts, L *scope, L **rest);                 /* hum_expr at minprec 0; scope: names */
L *hum_statements(Hum *h, const char *text);
const char *spec_name(Hum *h, const char *name);
int all_bin_chars(const char *s);
Term *type_to_term(Ty *t);

/* ------------------------------------------------------------------ the class checker */
typedef struct Checker {
  Hash *classes;    /* name -> int* arity */
  Hash *formers;
  Hash *sigs;       /* name -> L of Ty* */
  L *facts;         /* (Ty*, Ty*) pairs in order */
  L *fact_idx;      /* (normalised sub, L of supers) pairs */
  Hash *eqs;        /* atom -> Ty* */
  L *coercions;     /* names, in order */
  Hash *cov;
  Hash *defined;
  Hash *overloads;  /* key -> L of names */
  L *frees;         /* FreeP*: the free parameters, in declaration order */
  Hash *program;    /* name the program defines -> ProgEnt* */
  Hash *undefined;  /* names the program declares and nothing defines: an error */
  L *embedded;      /* (name, Ty*) pairs: the symbols x‹D› built while the current statement is checked, the last first */
  Hash *human;      /* spec symbol -> its human name (reverse doc 2), set by the program */
  Hash *raw_taint, *taint;
  Hash *digits;       /* z₁ of the spec notation -> z1 */
  Hash *class_names;  /* human class name -> class (its spec name) */
  Hash *statics;      /* class constructor -> char*: '1' for each of its arguments that is a static parameter */
  L *instances;       /* the registered class records, (⊩ r) with r ∶ 𝔎 C or r ∶ 𝔎 α → … → 𝔎 (C α …)   (lib/class.imo) */
  L *records;         /* RecEnt*: the records that the definition being checked takes as parameters */
  int written;         /* does the definition that is checked write its parameters for the records itself (a translated program)? */
  L *pending;         /* (name, Ty*) pairs: the binder symbols x‹∈D› that the definition being checked needs and that are not registered yet */
  int widen;          /* is a finite set or a mapping taken for the element of a larger class? */
  const char *why;    /* why the last application was refused, when the reason is a class without a record */
  const char *sys;    /* the axiomatic system that the program installs, or NULL; formal: is it a FormalSystem?   (lib/system.imo) */
  int formal;
  Hash *labelled;     /* the declarations (Ty*) with a set in the place of a class, as they are written */
  Hash *guards;       /* free parameter -> Guard*: the label and the set of its domain (docs/spec Definition 13.2) */
  Hash *taken;        /* a function in a statement, h or h‹C› -> the list of the classes of its arguments (quote.c), for the printer; NULL: not known */
  Hash *states;       /* the functions of the program that are not recursive and whose bodies contain a statement */
  Hash *refused;      /* the names whose declaration has an error */
  L *duties;          /* (char*, Term*) pairs, the specifications of occupied names: the message of a refuted one, and the statement that the narrower domain is inside */
  int specified;
  Hash *binders;      /* the names bound in the definition that is being checked */
  L *locals;          /* LocEnt*: the classes of the variables around the term that is being elaborated */
  int unchecked;      /* the program is a state of a trace, whose definitions are terms of the calculus without classes */
} Checker;
typedef struct Guard { const char *label; Term *set; } Guard;
#define CODED "Clsᶜ"                    /* a set over any other class that is written with a parameter: the code of its set term, as the sets over the number classes are */
typedef struct RecEnt { Ty *cls; const char *name; } RecEnt;
typedef struct FreeP { const char *name; int dom; } FreeP;     /* a free parameter and its domain code (0 ℂ … 6 ℕ, 7 𝔹 and Prop, 8 another class; -1: not known yet) */
typedef struct ProgEnt { Ty *ty; int ndefs; } ProgEnt;         /* the declared class, the number of definitions */
Checker *new_checker(void);
Checker *checker_copy(Checker *c);
Ty *norm(Checker *c, Ty *t);
int leq(Checker *c, Ty *a, Ty *b);
int is_prop(Checker *c, Ty *t);
extern Ty *prop_ty, *bool_ty, *num_ty;
void declare(Checker *c, const char *name, Ty *t);
Stmt *check_statement(Checker *c, Stmt *st, int trusted);     /* NULL: as written; raises on a class error */
void settle_taint(Checker *c, L *defs);
typedef struct TyTerm { Ty *ty; Term *term; } TyTerm;
TyTerm synth(Checker *c, L *loc, Term *t);
TyTerm synthw(Checker *c, L *loc, Term *t, Ty *want);        /* want: the class that the term is declared to have, or NULL */
Term *fit(Checker *c, Term *term, Ty *got, Ty *want);         /* NULL when it does not fit */
int is_free(Checker *c, const char *name);
int needs_free(Checker *c, const char *name);
const char *base_name(const char *n);                         /* the name x of a symbol x‹D› or x‹∈D› (any other name is its own) */
const char *binder_name(const char *x, Ty *d);                /* the symbol x‹∈D› of the name that a set-builder { x in D | φ } binds */
int is_binder(const char *n);
const char *c_hum_name(Checker *c, const char *n);
typedef struct EnvEnt { const char *name, *sym; } EnvEnt;     /* sym NULL: bound by a λ or a parameter */
Term *elaborate(Checker *c, L *env, Term *t);                 /* env: EnvEnt* */
int mentions(Checker *c, Term *t, Hash *bound);
int domain_of(Checker *c, Ty *t);                             /* the domain code of a number class; -1 for any other class */
int datum(Checker *c, Ty *t);                                 /* a class other than the number classes whose values are written as literals in a statement */
int64_t class_size(Checker *c, Ty *t);                        /* the number of its values when that is known to be at most a million, else -1 */
int records_of(Checker *c, const char *h, int n);             /* the number of records in front of the n arguments of a checked application of h */
Ty *class_of(Checker *c, Term *t, L *loc);                    /* the class of a checked term, NULL when it has none */
int has_name(Term *t, const char *x);                         /* does the name occur in the term? */
int is_setb(Term *t);                                         /* a set-builder over a class of codes with its statement */
int is_symbolic(Checker *c, Term *t);                         /* does the value of the checked term depend on a symbol? */
int is_open(Checker *c, Term *t);                             /* does the (checked) statement contain a symbol or a quantifier? */
extern const char *rel_r[];
int is_conn_o(const char *n);
/* definition sets (lib/sets.imo): a set term is a code, simplified as a statement is */
int is_set_op(const char *n);                                 /* setb enum enumᴿ ∈ᶜ ∪ᶜ ∩ᶜ ∖ᶜ ∁ᶜ ≐ᶜ ≠ᶜ ⊆ᶜ */
int is_set_rel(const char *n);                                /* ∈ᶜ ≐ᶜ ≠ᶜ ⊆ᶜ: the operations on sets whose value is a statement */
int is_quantify(const char *n);                               /* ∀Ω ∃Ω: the statement quantifiers over a domain (lib/decide.imo) */
Term *try_record(Checker *c, Ty *t);                          /* the same, NULL when it has none */
Term *record_of(Checker *c, Ty *t);                           /* the record of the class t, built from the registered ones; raises when it has none */
int is_text_class(Checker *c, Ty *t);                         /* are the values of the class words over the code points? */
void install(Checker *c, const char *name, int formal);       /* the program installs a system */
char *undigit(const char *n);                                 /* z₁ for z1: a digit belongs to a numeral in the spec and the binary notation */
int is_enum_op(const char *n);                                /* enum enumᴿ */
Ty *set_elem(Checker *c, Ty *t);                              /* the class of the elements of a set class (Cls D); NULL for any other class */
const char *conn_o_real(const char *n);
L *sigs_of(Checker *c, const char *n);
Ty *class_domain_check(Checker *c, Ty *t);
void ty_chain(Ty *t, L **ps, Ty **r);

/* ------------------------------------------------------------------ quote */
typedef struct QS { Doc1 *doc; L *needed; } QS;
typedef struct Quoter Quoter;
extern const char *ENV_NAME;
int has_quote(Term *t);
typedef struct StTrust { int trusted; Stmt *st; } StTrust;
Quoter *mk_quoter(Checker *c, L *sts, Doc1 *d0, Doc1 **d1);
Term *quote_replace(Quoter *q, QS *st, Term *t, L *loc);
int has_verdict(Term *t);
Term *quote_table(Quoter *q, QS *st);
Term *at_closed_arguments(Quoter *q, L *params, Term *body);  /* a definition with the bodies of the functions it calls at closed arguments */
void names_in(Term *t, Hash *out);

/* ------------------------------------------------------------------ core: the evaluator */
typedef struct Th Th;
typedef struct Val Val;
typedef struct Code Code;
typedef struct Arg Arg;
typedef struct LamInfo LamInfo;
typedef struct ThunkInfo ThunkInfo;
typedef struct PapSpec PapSpec;
typedef struct Machine Machine;
enum { P_CONS, P_PAIR, P_CODEN, P_CODES, P_CODEA, P_CODEL, P_CODEV };
enum { P_RAISE = 7, P_UNSURE, P_RESET, P_ASSERT, P_BOTH };         /* the primitives of the results of an evaluation (lib/verdict.imo) */
enum { V_FUN, V_T, V_F, V_CONS, V_NIL, V_PAIR, V_INT, V_CN, V_CS, V_CA, V_CL, V_CV };
struct Val { int tag; Th *a, *b; int k; };
enum { ST_DONE, ST_DELAYED, ST_CLO, ST_PAP, ST_LAZY, ST_PRIM, ST_RUNNING, ST_FAIL, ST_UNSURE };      /* ST_UNSURE: evaluated, with the certified bit U */
struct Th { int st; Val *val; void *info; Th **caps; int ncaps; Th *base; int idx; int prim; Err *err; };
typedef struct Source { int is_term, primitive; Core *core; L *ps; Term *term; } Source;   /* Source: a core term, or a checked definition to erase when first needed */
typedef struct DefSrc { const char *name; Source *src; } DefSrc;
typedef struct Extra { const char *name; Th *th; } Extra;
Machine *machine_build(L *defs, L *extra, int dominate);     /* dominate: strict operations evaluate all their arguments (err dominates ⊥) */
void machine_bound(Machine *m, uint64_t steps);              /* the step bound of the run */
int machine_unsure(Machine *m);                              /* is the certified bit of what has been evaluated U? */
Th *machine_term(Machine *m, Term *t);                       /* the value of a closed term over the globals of the program */
void machine_set(Machine *m, const char *g, Term *t);        /* the global g, if there is one, gets the value of t */
int machine_char(Machine *m, Th *v);                         /* the code point of a 𝕮 value, NO_CHAR for '', -1 when it is none */
Th *machine_global(Machine *m, const char *g);               /* raises when undefined */
Th *th_fail(int kind, const char *msg);
Val *m_apply_whnf(Machine *m, Th *f, Th **args, int n);
Th *m_app(Machine *m, Th *f, Th **args, int n);
Th *m_call_g(Machine *m, const char *f, Th **args, int n);
int m_to_bool(Machine *m, Th *v);
Val *m_cell_or_nil(Machine *m, Th *v);
int m_to_ord(Machine *m, Th *v);
Digits m_to_list(Machine *m, Th *v);
void m_to_pair(Machine *m, Th *v, Th **a, Th **b);
Th *m_stream_nth(Machine *m, Th *v, int n);
Th *m_list_value(Machine *m, Digits ds);
GI m_gi_of(Machine *m, Th *v);
Th *m_vt(Machine *m);
Th *m_vf(Machine *m);
Th **m_code_cbs(Machine *m);

/* ------------------------------------------------------------------ program */
typedef struct Triple { const char *file; Stmt *st; int trusted; } Triple;
typedef struct ErrRec { const char *file; const char *what; const char *msg; } ErrRec;
typedef struct Program {
  Doc1 *doc1; Doc2 *doc2; Hum *hum;
  Triple *statements; int nstat, cstat;
  Checker *checker;
  Stmt **resolved;
  L *errors;                  /* ErrRec*, in order */
  Hash *notation_of;
  const char *out_mode;
  int pre_count;
  L *user_defs;               /* Core* with names: DefSrc* */
  const char *sys_file, *sys_name;      /* of the  @system NAME  line, or NULL */
  int own;                    /* the first statement of the program itself has been checked */
  Hash *defined;
  Machine *machine;
} Program;
typedef struct SourceFile { const char *path; const char *text; } SourceFile;
Program *load_program(L *files, L *trusted_paths, int with_prelude);
void program_build(Program *p, int64_t steps, int dominate);   /* steps < 0: no step bound */
void program_register(Program *p);                              /* evaluate the installed system: what is wrong with it is a static error */
void set_index(Program *p, int n);                              /* the index of the approximation that the printers of the library use */
L *program_missing(Program *p);
L *user_statements(Program *p);
char *spec_text(Program *p);
char *bin_text(Program *p);
char *local_table(Program *p);
Th *program_val(Program *p, const char *n);

/* ------------------------------------------------------------------ output */
/* aliases: (x‹D›, its name in a text that is read again) pairs; opened: the symbols of the set-builders around the code that is being spelled;
   renamed: (the symbol that the name of a set-builder in a text is read as, its symbol) pairs, the last first */
typedef struct Printer { Program *p; const char *mode; int n; L *aliases, *opened, *renamed; } Printer;
extern const char *MODES[];
char *show_value(Printer *pr, Th *v, Ty *cls);
typedef void (*Writer)(const char *s, int n);
const char *run_main(Program *p, const char *mode0, int n, Writer write);   /* n < 0: not given */

/* ------------------------------------------------------------------ settings of a run */
typedef struct Settings { const char *out; int n; int verdict, strict; int64_t steps; double timeout; } Settings;     /* n, steps, timeout < 0: not given */
char *parse_settings(L *args, Settings *s, L **rest);        /* the message of a usage error, or NULL */
void out_write(const char *s, int n);                        /* write to the standard output (buffered; the clock writes the buffer out) */
void out_flush(void);
void start_clock(double seconds);
int finish(Settings *s, int kind, const char *msg, int unsure);     /* how the run ended: the messages and the exit status; kind 0: a result */
char *text_of(Printer *pr, Th *v);

/* data_gen.c */
extern const char *DOC1, *DOC2;
extern const char *LIB_NAMES[];
extern const char *LIB_TEXTS[];
#endif
