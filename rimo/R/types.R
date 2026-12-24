# types.R -- the class checker of i-1 (port of schimo/src/types.rkt).
# Rules: every symbol must be DECLARED (name ∶ class) before it is defined or used; classes are terms (atoms and constructors); a symbol may carry several declarations (overloads);
# facts (⊆ A B) subclass, (≣ A B) class equation, (↪ f) f is a canonical (widening) coercion; lambda binders must be annotated; numerals get the smallest class containing their value;
# 'trusted' files (the prelude) have their signatures recorded but their bodies are NOT checked.  A class error is raised as a class_err (the host's own exceptions are host_err).
# Declarations of a program (docs/predicates.md §2; the rules are those of pymo/imotypes.py): every declaration has a definition;  x ≔ (sym "x")  makes x a FREE PARAMETER,
# x ≔ (unknown "x")  a placeholder; an embedded declaration and an ascribed name ((sym "x") in D) build the symbol σ(x, D), written x‹D›; the errors are  name mismatch  and  name occupied.
cerr <- function(s) stop(structure(class = c("class_err", "error", "condition"), list(message = s, call = NULL, msg = s)))

arrow <- "→"
rel_r <- c("≐ᴿ", "≠ᴿ", "≺ᴿ", "⩽ᴿ", "≻ᴿ", "⩾ᴿ")
conn_o <- c("∧Ω", "∨Ω", "¬Ω", "⇒Ω", "⇔Ω")
# definition sets (lib/sets.imo): a set term is a code, simplified as a statement is
sets <- c("setb", "enum", "enumᴿ", "∈ᶜ", "∪ᶜ", "∩ᶜ", "∖ᶜ", "∁ᶜ")
enums <- c("enum", "enumᴿ")
set_of <- function(d) K_("Cls", list(d))
coercion_cost <- function(name) if (name == "decide") 2L else 1L
domains <- list(list("ℕ", 6L), list("ℤ", 5L), list("ℚ", 3L), list("ℤ[i]", 4L), list("ℚ[i]", 2L), list("ℝ", 1L), list("ℝ[i]", 0L))
prop_ty <- K_("Ω"); bool_ty <- K_("𝔹"); num_ty <- K_("ℚ[i]")
flip <- function(m) if (m == "pos") "neg" else if (m == "neg") "pos" else "eq"

# the key of a class term (for hashing)
tkey <- function(t) switch(t[[1L]], V = paste0("'", t[[2L]]), F = "⊥", K = { a <- t[[3L]]; if (length(a) == 0L) t[[2L]] else paste0(t[[2L]], "(", paste(vapply(a, tkey, ""), collapse = ","), ")") })

# class variable -> class: a named list; insertion keeps the order
subst_get <- function(s, n) s[[n]]
subst_insert <- function(s, n, t) { s[[n]] <- t; s }

chain <- function(t) {
  ps <- list()
  while (t[[1L]] == "K" && t[[2L]] == arrow && length(t[[3L]]) == 2L) { ps[[length(ps) + 1L]] <- t[[3L]][[1L]]; t <- t[[3L]][[2L]] }
  list(ps, t)
}
mk_chain <- function(ps, r) { for (i in rev(seq_along(ps))) r <- K_(arrow, list(ps[[i]], r)); r }

# the same class, where the flexible class ⊥ equals anything
flex_eq <- function(x, y) {
  if (identical(x, y) || x[[1L]] == "F" || y[[1L]] == "F") return(TRUE)
  if (x[[1L]] == "K" && y[[1L]] == "K") {
    xs <- x[[3L]]; ys <- y[[3L]]
    if (x[[2L]] != y[[2L]] || length(xs) != length(ys)) return(FALSE)
    for (i in seq_along(xs)) if (!flex_eq(xs[[i]], ys[[i]])) return(FALSE)
    return(TRUE)
  }
  FALSE
}
has_var <- function(t) switch(t[[1L]], V = TRUE, K = { for (a in t[[3L]]) if (has_var(a)) return(TRUE); FALSE }, FALSE)

# substitute class variables; with flex, the unbound ones become the flexible class ⊥
apply_subst <- function(t, s, flex) switch(t[[1L]],
  V = { r <- s[[t[[2L]]]]; if (!is.null(r)) r else if (flex) F_ else t },
  K = if (length(t[[3L]]) == 0L) t else list("K", t[[2L]], lapply(t[[3L]], function(x) apply_subst(x, s, flex))),
  F_)

comma_sep <- function(xs) paste(xs, collapse = ", ")
semi_sep <- function(xs) paste(xs, collapse = "; ")

# the smallest class containing the value of a numeral written in base i-1
num_class <- function(text) {
  k0 <- regexpr(".", text, fixed = TRUE)[1L]
  bits <- if (k0 > 0L) paste0(substr(text, 1L, k0 - 1L), substr(text, k0 + 1L, nchar(text))) else text
  k <- if (k0 > 0L) nchar(text) - k0 else 0L
  ds <- rev(as.integer(strsplit(bits, "")[[1]]))
  z <- val_digits(ds)
  den <- list(as.bigz(1), as.bigz(0))
  for (i in seq_len(k)) den <- list(-(den[[1]] + den[[2]]), den[[1]] - den[[2]])
  d0 <- den[[1]]; d1 <- den[[2]]
  nn <- d0 * d0 + d1 * d1
  re_num <- z[[1]] * d0 + z[[2]] * d1
  im_num <- z[[2]] * d0 - z[[1]] * d1
  divisible <- function(x) x %% nn == 0
  if (im_num == 0) { if (divisible(re_num)) { if (re_num >= 0) K_("ℕ") else K_("ℤ") } else K_("ℚ") }
  else if (divisible(re_num) && divisible(im_num)) K_("ℤ[i]") else K_("ℚ[i]")
}

# ---------------------------------------------------------------- the checker: an environment
# free: the free parameters, a list of list(name, domain code or NULL while it is not known), in declaration order; program: name the program defines -> list(declared class, number of
# definitions); undefined: the names it declares and nothing defines (an error); embedded: the symbols x‹D› built while the current statement is checked, a list of list(name, class);
# human: spec symbol -> its human name (reverse doc 2), set by the program
new_checker <- function() {
  c <- new.env(hash = FALSE, parent = emptyenv())
  e <- function() new.env(hash = TRUE, parent = emptyenv())
  c$classes <- e(); c$formers <- e(); c$sigs <- e(); c$facts <- list(); c$fact_idx <- e(); c$eqs <- e(); c$coercions <- character(0); c$cov <- e(); c$defined <- e()
  c$overloads <- e(); c$free <- list(); c$program <- e(); c$undefined <- e(); c$embedded <- list(); c$human <- e(); c$raw_taint <- e(); c$taint <- e(); c$has_eqs <- FALSE
  assign("→", 2L, envir = c$classes); assign("𝒦", 0L, envir = c$classes); assign("𝒮", 0L, envir = c$classes)
  for (s in c("𝔏", "𝔖", "𝔗", "𝔓")) assign(s, TRUE, envir = c$cov)
  c
}
copy_env <- function(e) list2env(as.list(e, all.names = TRUE), hash = TRUE, parent = emptyenv())
copy_checker <- function(c) {
  r <- new.env(hash = FALSE, parent = emptyenv())
  for (n in c("classes", "formers", "sigs", "fact_idx", "eqs", "cov", "defined", "overloads", "program", "undefined", "human", "raw_taint", "taint")) assign(n, copy_env(get(n, envir = c)), envir = r)
  r$facts <- c$facts; r$coercions <- c$coercions; r$free <- c$free; r$embedded <- c$embedded; r$has_eqs <- c$has_eqs
  r
}

# ---------------------------------------------------------------- class terms
term_to_type <- function(t) {
  if (t[[1L]] == "TVar") { if (class_var(t[[2L]])) V_(t[[2L]]) else K_(t[[2L]]) }
  else if (t[[1L]] == "TApp" && t[[2L]][[1L]] == "TVar") K_(t[[2L]][[2L]], lapply(t[[3L]], term_to_type))
  else cerr(paste0("not a class expression: ", repr_term(t)))
}

# ---------------------------------------------------------------- classes
norm <- function(c, t) {
  if (t[[1L]] != "K") return(t)
  a <- t[[3L]]
  if (length(a) == 0L) { if (!c$has_eqs) return(t); e <- c$eqs[[t[[2L]]]]; if (is.null(e)) t else norm(c, e) }
  else list("K", t[[2L]], lapply(a, function(x) norm(c, x)))
}
wf <- function(c, t) {
  if (t[[1L]] == "K") {
    name <- t[[2L]]; args <- t[[3L]]; k <- c$classes[[name]]
    if (is.null(k)) cerr(paste0("undeclared class ", name))
    if (k != length(args)) cerr(sprintf("class %s takes %d argument(s), got %d", name, k, length(args)))
    for (a in args) wf(c, a)
  }
  invisible(NULL)
}

leq <- function(c, a, b) {
  seen <- character(0)
  leq_s <- function(a0, b0) {
    a <- norm(c, a0); b <- norm(c, b0)
    if (identical(a, b) || a[[1L]] == "F") return(TRUE)
    s <- FALSE
    if (a[[1L]] == "K" && b[[1L]] == "K") {
      n <- a[[2L]]; xs <- a[[3L]]; ys <- b[[3L]]
      if (n == b[[2L]] && length(xs) > 0L && length(xs) == length(ys)) {
        if (n == arrow) s <- leq_s(ys[[1L]], xs[[1L]]) && leq_s(xs[[2L]], ys[[2L]])
        else if (!is.null(c$cov[[n]])) { s <- TRUE; for (i in seq_along(xs)) if (!leq_s(xs[[i]], ys[[i]])) { s <- FALSE; break } }
        else s <- flex_eq(a, b)
      }
    }
    if (s) return(TRUE)
    ka <- tkey(a); supers <- c$fact_idx[[ka]]
    if (is.null(supers)) return(FALSE)
    for (y in supers) {
      key <- paste0(ka, "\t", tkey(y))
      if (key %in% seen) next
      seen <<- c(seen, key)
      r <- leq_s(y, b)
      seen <<- seen[-length(seen)]
      if (r) return(TRUE)
    }
    FALSE
  }
  leq_s(a, b)
}

# a and every class that contains it, by the declared subclass facts
ups <- function(c, a) {
  todo <- list(norm(c, a)); out <- list()
  while (length(todo) > 0L) {
    x <- todo[[1L]]
    if (any(vapply(out, function(o) identical(o, x), TRUE))) { todo <- todo[-1L]; next }
    supers <- c$fact_idx[[tkey(x)]]
    todo <- c(rev(lapply(supers, function(y) norm(c, y))), todo[-1L])
    out[[length(out) + 1L]] <- x
  }
  out
}
mem_class <- function(x, l) any(vapply(l, function(o) identical(o, x), TRUE))

# the least class containing both a and b (e.g. ℤ[i] and ℚ give ℚ[i]); NULL if there is none or it is not unique
join <- function(c, a0, b0) {
  a <- norm(c, a0); b <- norm(c, b0)
  if (a[[1L]] == "K" && b[[1L]] == "K") {
    n <- a[[2L]]; xs <- a[[3L]]; ys <- b[[3L]]
    if (n == b[[2L]] && !is.null(c$cov[[n]]) && length(xs) > 0L && length(xs) == length(ys)) {
      js <- vector("list", length(xs))
      for (i in seq_along(xs)) {
        j <- if (leq(c, ys[[i]], xs[[i]])) xs[[i]] else if (leq(c, xs[[i]], ys[[i]])) ys[[i]] else join(c, xs[[i]], ys[[i]])
        if (is.null(j)) return(NULL)
        js[[i]] <- j
      }
      return(list("K", n, js))
    }
  }
  ub <- ups(c, b)
  common <- Filter(function(x) mem_class(x, ub), ups(c, a))
  least <- Filter(function(x) !any(vapply(common, function(d) !identical(d, x) && leq(c, d, x), TRUE)), common)
  if (length(least) == 1L) least[[1L]] else NULL
}

# ---------------------------------------------------------------- matching a pattern against an actual class
# returns the new substitution (a list) or NULL
do_match <- function(c, p0, a0, s, mode) {
  p <- norm(c, p0); a <- norm(c, a0)
  if (p[[1L]] == "V") {
    pn <- p[[2L]]; b <- s[[pn]]
    if (is.null(b)) return(subst_insert(s, pn, a))
    if (a[[1L]] == "F") return(s)
    if (b[[1L]] == "F") return(subst_insert(s, pn, a))
    if (mode == "eq") return(if (flex_eq(b, a)) s else NULL)
    if (leq(c, a, b)) return(s)
    if (leq(c, b, a)) return(if (mode == "pos") subst_insert(s, pn, a) else s)
    if (mode == "pos") { j <- join(c, a, b); return(if (!is.null(j)) subst_insert(s, pn, j) else NULL) }
    return(NULL)
  }
  if (!has_var(p)) {
    if (a[[1L]] == "F") return(s)
    ok <- if (mode == "pos") leq(c, a, p) else if (mode == "neg") leq(c, p, a) else flex_eq(p, a)
    return(if (ok) s else NULL)
  }
  if (a[[1L]] == "F") return(s)
  structural <- NULL
  if (p[[1L]] == "K" && a[[1L]] == "K" && p[[2L]] == a[[2L]] && length(p[[3L]]) == length(a[[3L]])) {
    pn <- p[[2L]]; pas <- p[[3L]]; aas <- a[[3L]]; cur <- s; cov <- !is.null(c$cov[[pn]])
    for (i in seq_along(pas)) {
      m <- if (pn == arrow) { if (i == 1L) flip(mode) else mode } else if (cov) mode else "eq"
      cur <- do_match(c, pas[[i]], aas[[i]], cur, m)
      if (is.null(cur)) break
    }
    structural <- cur
  }
  if (!is.null(structural)) return(structural)
  if (mode == "pos") {
    supers <- c$fact_idx[[tkey(a)]]
    for (y in supers) { r <- do_match(c, p, y, s, mode); if (!is.null(r)) return(r) }
  }
  NULL
}

# the domain code of a free parameter of class t: the first number class, in the order ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i], that contains t
domain <- function(c, t0) {
  t <- norm(c, t0)
  if (t[[1L]] == "K" && !has_var(t)) for (d in domains) if (!is.null(c$classes[[d[[1L]]]]) && leq(c, t, K_(d[[1L]]))) return(d[[2L]])
  NULL
}
# ---------------------------------------------------------------- free parameters
# the symbol of the name x that a set-builder { x in D | φ } binds
binder_name <- function(x, d) sprintf("%s‹∈%s›", x, show_type(d))
is_binder <- function(n) ends_with(n, "›") && !is.null(find_sub(n, "‹∈"))
# the name x of a symbol x‹D› or x‹∈D› (any other name is its own)
base_name <- function(n) { k <- if (ends_with(n, "›")) find_sub(n, "‹") else NULL; if (!is.null(k) && k > 1L) substr(n, 1L, k - 1L) else n }
# the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x)
c_hum_name <- function(c, n) { h <- c$human[[n]]; if (is.null(h)) base_name(n) else h }
free_index <- function(c, name) { for (i in seq_along(c$free)) if (c$free[[i]][[1L]] == name) return(i); NULL }
is_free <- function(c, name) !is.null(free_index(c, name))
# the class of the elements of a set class (Cls D); NULL for any other class
set_elem <- function(c, t) { n <- norm(c, t); if (n[[1L]] == "K" && n[[2L]] == "Cls" && length(n[[3L]]) == 1L) n[[3L]][[1L]] else NULL }
is_set <- function(c, t) !is.null(set_elem(c, t))
check_domain <- function(c, t, what = "a free parameter ranges over") {
  k <- domain(c, t)
  if (is.null(k)) cerr(sprintf("%s a number class (a class below ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] — human \\NN \\ZZ \\QQ \\Z \\Q \\RR \\CC), not over %s", what, show_type(t)))
  k
}
# is the string the name of the declared symbol?  (its spec or its human name; x for x‹D›)
names_it <- function(c, name, literal) !is.null(literal) && literal %in% c(name, c_hum_name(c, name), base_name(name))
mismatch <- function(c, name, f) cerr(sprintf("name mismatch: %s takes the literal of the name that is declared:  %s \"%s\"", f, f, c_hum_name(c, base_name(name))))
# is there a registered embedding of the class a in the class b — a chain of subclass facts, or one canonical coercion that loses nothing (ℚ → ℝ) between two such chains?
embeds <- function(c, a, b) {
  if (leq(c, a, b)) return(TRUE)
  for (f in c$coercions) if (coercion_cost(f) == 1L) for (e in sigs_of(c, f)) {
    cr <- chain(e); ps <- cr[[1L]]
    if (length(ps) == 1L && leq(c, a, ps[[1L]]) && leq(c, cr[[2L]], b)) return(TRUE)
  }
  FALSE
}
same_class <- function(c, a, b) leq(c, a, b) && leq(c, b, a)
# the symbol σ(name, d) of an embedded declaration or an ascribed name: its spec name (x, or x‹D›); for the name that a set-builder binds (binder) x‹∈D›, which is never a free parameter
symbol_for <- function(c, name, d, binder = FALSE) {
  wf(c, d)
  k <- check_domain(c, d); pe <- c$program[[name]]
  if (!is.null(pe)) {
    if (is_free(c, name) && same_class(c, pe[[1L]], d) && !binder) return(name)      # the registered parameter itself
    if (!embeds(c, d, pe[[1L]]))
      cerr(sprintf("name occupied: %s is %s in %s, which does not contain %s", name, if (is_free(c, name)) "a free parameter" else "defined", show_type(pe[[1L]]), show_type(d)))
  }
  for (f in c$free) {                                                      # one symbol for each name and class
    n <- f[[1L]]
    if (has_key(c$program, n) || base_name(n) != name || is_binder(n) != binder) next
    sg <- sigs_of(c, n)
    if (length(sg) > 0L && same_class(c, sg[[1L]], d)) return(n)
  }
  n <- if (binder) binder_name(name, d) else sprintf("%s‹%s›", name, show_type(d))
  c$free[[length(c$free) + 1L]] <- list(n, k)
  assign(n, list(d), envir = c$sigs)
  c$embedded[[length(c$embedded) + 1L]] <- list(n, d)
  n
}
# the raw term t with its symbols built, before any class is inferred: an ascribed name ((sym "x") in D) becomes the symbol σ(x, D), and the names of an embedded declaration are replaced by
# their symbols in its statement — a TEmbed without names remains, so that synth can check that φ is one.  env: a named character vector, name -> the symbol it stands for, or NA where a λ or a
# parameter binds it (the first entry of a name counts)
bind_names <- function(env, ns) c(structure(rep(NA_character_, length(ns)), names = ns), env)
elaborate <- function(c, env, t) switch(t[[1L]],
  TVar = { i <- match(t[[2L]], names(env)); if (is.na(i) || is.na(env[[i]])) t else var_(env[[i]]) },
  TApp = {
    f <- elaborate(c, env, t[[2L]]); as <- t[[3L]]
    for (i in seq_along(as)) as[[i]] <- elaborate(c, env, as[[i]])
    list("TApp", f, as)
  },
  TLam = list("TLam", t[[2L]], elaborate(c, bind_names(env, vapply(t[[2L]], function(p) p[[1L]], "")), t[[3L]])),
  TEmbed = {
    own <- character(0); b <- t[[3L]]
    binder <- length(t[[2L]]) == 1L && b[[1L]] == "TApp" && b[[2L]][[1L]] == "TVar" && b[[2L]][[2L]] %in% c("setb", "hum:setb") && length(b[[3L]]) > 0L &&
      identical(b[[3L]][[1L]], var_(t[[2L]][[1L]][[1L]]))
    for (q in t[[2L]]) {
      if (q[[1L]] %in% names(own)) cerr(sprintf("name occupied: the embedded declaration names %s twice", q[[1L]]))
      own <- c(own, structure(symbol_for(c, q[[1L]], q[[2L]], binder), names = q[[1L]]))
    }
    list("TEmbed", list(), elaborate(c, c(own, env), t[[3L]]))
  },
  TAsc = {
    a <- applied_to(t[[2L]], "sym")
    if (!is.null(a) && !("sym" %in% names(env)) && !identical(norm(c, t[[3L]]), K_("Param"))) {
      n <- str_literal(a)
      if (is.null(n)) cerr("name mismatch: the name of a symbol is written as a string literal:  (sym \"x\") in <class>")
      var_(symbol_for(c, n, t[[3L]]))
    } else list("TAsc", elaborate(c, env, t[[2L]]), t[[3L]])
  },
  t)
# every use of `unknown` in the definition of `name` names it by its literal
placeholders <- function(c, name, t) {
  a <- applied_to(t, "unknown")
  if (!is.null(a)) { if (!names_it(c, name, str_literal(a))) mismatch(c, name, "unknown") }
  else switch(t[[1L]],
    TVar = if (t[[2L]] == "unknown") mismatch(c, name, "unknown"),
    TApp = { placeholders(c, name, t[[2L]]); for (x in t[[3L]]) placeholders(c, name, x) },
    TLam = placeholders(c, name, t[[3L]]),
    TQuote = placeholders(c, name, t[[2L]]))
  invisible(NULL)
}

# is `name` a free parameter, or a program symbol whose value needs the value of one?
needs_free <- function(c, name) {
  if (is_free(c, name)) return(TRUE)
  b <- c$taint[[name]]
  if (is.null(b)) has_key(c$raw_taint, name) else b
}
# does the (checked) term t mention a free parameter (or a symbol that needs one) — outside quoted statements?  bound: a character vector of names
mentions <- function(c, t, bound) switch(t[[1L]],
  TVar = !(t[[2L]] %in% bound) && needs_free(c, t[[2L]]),
  TApp = { if (mentions(c, t[[2L]], bound)) return(TRUE); for (a in t[[3L]]) if (mentions(c, a, bound)) return(TRUE); FALSE },
  TLam = mentions(c, t[[3L]], c(bound, vapply(t[[2L]], function(p) p[[1L]], ""))),
  FALSE)
is_prop <- function(c, t) identical(norm(c, t), prop_ty)

# ---------------------------------------------------------------- declarations and facts
declare <- function(c, name, t) {
  cr <- chain(t); ps <- cr[[1L]]; r <- cr[[2L]]
  if (identical(r, K_("𝒦"))) {
    for (p in ps) if (!identical(p, K_("𝒦"))) cerr(paste0(name, ": a class constructor takes classes only"))
    assign(name, length(ps), envir = c$classes)
  } else if (identical(r, K_("𝒮"))) assign(name, TRUE, envir = c$formers)
  else {
    wf(c, t)
    old <- c$sigs[[name]]
    if (is.null(old)) old <- list()
    if (!mem_class(t, old)) old[[length(old) + 1L]] <- t
    assign(name, old, envir = c$sigs)
  }
}
reindex <- function(c) {
  idx <- new.env(hash = TRUE, parent = emptyenv())
  for (f in c$facts) { k <- tkey(norm(c, f[[1L]])); cur <- idx[[k]]; assign(k, c(if (is.null(cur)) list() else cur, list(f[[2L]])), envir = idx) }
  c$fact_idx <- idx
}
# a declared statement: raises class_err for class errors, host_err for the exceptions of the host
fact <- function(c, term) {
  if (term[[1L]] == "TApp" && term[[2L]][[1L]] == "TVar" && !is.null(c$formers[[term[[2L]][[2L]]]])) {
    h <- term[[2L]][[2L]]; args <- term[[3L]]
    arg <- function(i) if (i <= length(args)) args[[i]] else parse_err("Prelude.!!: index too large")
    if (h == "⊆" || h == "≣") {
      a0 <- arg(1L); b0 <- arg(2L); a <- term_to_type(a0); b <- term_to_type(b0)
      wf(c, a); wf(c, b)
      if (h == "⊆") { c$facts[[length(c$facts) + 1L]] <- list(a, b); reindex(c) }
      else if (a[[1L]] == "K" && length(a[[3L]]) == 0L) { assign(a[[2L]], b, envir = c$eqs); c$has_eqs <- TRUE; reindex(c) }
      else parse_err("class equation: left side must be an atomic class")
    } else if (h == "↗") {
      if (length(args) >= 1L && args[[1L]][[1L]] == "TVar") {
        n <- args[[1L]][[2L]]; k <- c$classes[[n]]
        if (!is.null(k) && k >= 1L) assign(n, TRUE, envir = c$cov) else cerr(sprintf("covariant: %s is not a class constructor", n))
      } else cerr("covariant:  is not a class constructor")
    } else if (h == "↪") {
      if (length(args) >= 1L && args[[1L]][[1L]] == "TVar") {
        f <- args[[1L]][[2L]]
        if (has_key(c$sigs, f)) c$coercions <- c(c$coercions, f) else cerr(sprintf("coercion %s is not declared", f))
      } else cerr("coercion  is not declared")
    } else cerr(paste0("unknown statement ", h))
  } else cerr(paste0("not a declared statement: ", repr_term(term)))
  invisible(NULL)
}

# ---------------------------------------------------------------- terms
# candidate list(symbol, class) pairs for a head symbol
entries_for <- function(c, hd) {
  names <- c$overloads[[hd]]
  if (is.null(names)) names <- hd
  out <- list()
  for (n in names) {
    es <- c$sigs[[n]]
    if (is.null(es)) cerr(paste0("undeclared symbol ", n))
    for (e in es) out[[length(out) + 1L]] <- list(n, e)
  }
  out
}
sigs_of <- function(c, cn) { r <- c$sigs[[cn]]; if (is.null(r)) list() else r }

best_coercion <- function(c, p, a_ty, s) {
  best <- NULL                                     # list(name, class, subst)
  for (cn in c$coercions) for (ce in sigs_of(c, cn)) {
    cr <- chain(ce); cps <- cr[[1L]]; cres <- cr[[2L]]
    if (length(cps) == 1L && leq(c, a_ty, cps[[1L]])) {
      s1 <- do_match(c, p, apply_subst(cres, list(), FALSE), s, "pos")
      if (!is.null(s1)) best <- if (is.null(best)) list(cn, cres, s1) else if (leq(c, cres, best[[2L]])) list(cn, cres, s1) else best
    }
  }
  if (is.null(best)) NULL else list(best[[1L]], best[[3L]])
}

# apply a class `entry` to args (a list of list(class, term)).  -> list(result class, new args, cost) or NULL
try_apply <- function(c, entry, args) {
  t <- entry; s <- list(); cost <- 0L; nw <- vector("list", length(args)); k <- 0L
  for (arg in args) {
    a_ty <- arg[[1L]]; term <- arg[[2L]]
    nt <- norm(c, t)
    if (!(nt[[1L]] == "K" && nt[[2L]] == arrow && length(nt[[3L]]) == 2L)) return(NULL)
    p <- nt[[3L]][[1L]]; r <- nt[[3L]][[2L]]
    s2 <- do_match(c, p, a_ty, s, "pos")
    k <- k + 1L
    if (!is.null(s2)) { s <- s2; nw[[k]] <- term }
    else {
      bc <- best_coercion(c, p, a_ty, s)
      if (is.null(bc)) return(NULL)
      s <- bc[[2L]]; cost <- cost + coercion_cost(bc[[1L]]); nw[[k]] <- list("TApp", var_(bc[[1L]]), list(term))
    }
    t <- r
  }
  list(apply_subst(t, s, TRUE), nw, cost)
}

resolve_app <- function(c, hd, args, label) {
  ents <- entries_for(c, hd)
  cands <- list()
  for (e in ents) { r <- try_apply(c, e[[2L]], args); if (!is.null(r)) cands[[length(cands) + 1L]] <- list(e[[1L]], e[[2L]], r) }
  if (length(cands) == 0L)
    cerr(sprintf("no declaration of %s accepts (%s);  candidates: %s", label, comma_sep(vapply(args, function(a) show_type(a[[1L]]), "")),
                 comma_sep(vapply(ents, function(e) paste0(e[[1L]], " ∶ ", show_type(e[[2L]])), ""))))
  cost_of <- function(cd) cd[[3L]][[3L]]
  mn <- min(vapply(cands, cost_of, 0L))
  cands2 <- Filter(function(cd) cost_of(cd) == mn, cands)
  more_specific <- function(x, y) {
    p1 <- chain(x[[2L]])[[1L]]; p2 <- chain(y[[2L]])[[1L]]
    n <- min(length(args), length(p1), length(p2))
    for (i in seq_len(n)) if (!leq(c, p1[[i]], p2[[i]])) return(FALSE)
    TRUE
  }
  best <- Filter(function(x) all(vapply(cands2, function(y) more_specific(x, y), TRUE)), cands2)
  pool <- if (length(best) == 0L) cands2 else best
  if (length(best) != 1L) {
    keys <- unique(vapply(pool, function(cd) paste0(cd[[1L]], "\t", tkey(cd[[3L]][[1L]])), ""))
    if (length(keys) != 1L)
      cerr(sprintf("ambiguous use of %s: %s", label, semi_sep(vapply(cands2, function(cd) paste0(cd[[1L]], " ∶ ", show_type(cd[[2L]])), ""))))
  }
  cd <- pool[[1L]]
  list(cd[[1L]], cd[[3L]][[1L]], cd[[3L]][[2L]])
}

# the symbol of an enumeration of elements of class d: elements of ℝ and ℝ[i] are compared by ≐ᴿ
enum_name <- function(c, d) if (!is.null(d) && d[[1L]] != "F" && !leq(c, d, num_ty)) "enumᴿ" else "enum"

# the checked application (name new…) of class rt — marked as a quoted statement (class Ω), or as a set, when it is one
statement_of <- function(c, loc, name, rt, nw) {
  d <- set_elem(c, rt)
  if (name %in% enums) name <- enum_name(c, d)
  if (!(name %in% sets) && (is.null(d) || !has_key(c$program, name))) return(relation(c, loc, name, rt, nw))
  x <- if (length(nw) > 0L && nw[[1L]][[1L]] == "TVar") nw[[1L]][[2L]] else NULL             # a set is its code, simplified as a statement is
  if (name == "setb" && !(!is.null(x) && is_free(c, x) && is.null(loc[[x]]))) cerr("the first part of a set-builder is a symbol:  { x in <Class> | statement }")
  if (!is.null(d) && d[[1L]] != "F") check_domain(c, d, "a set has its elements in")
  list(rt, list("TQuote", list("TApp", var_(name), nw), loc))
}

# one class D that all the parts list(class of its elements, class, term) of a set term fit, and the terms made to fit: list(D, terms); NULL when there is none.  The candidates are the
# classes of the parts, in their order, and the least class that contains them all.
common_class <- function(c, els) {
  ds <- list()
  for (e in els) if (e[[1L]][[1L]] != "F" && !any(vapply(ds, function(d) identical(d, e[[1L]]), TRUE))) ds[[length(ds) + 1L]] <- e[[1L]]
  whole <- if (length(ds) > 0L) ds[[1L]] else NULL
  for (d in ds[-1L]) if (!is.null(whole)) whole <- join(c, whole, d)
  if (!is.null(whole)) ds[[length(ds) + 1L]] <- whole
  for (d in ds) {
    nw <- lapply(els, function(e) fit(c, e[[3L]], e[[2L]], if (is_set(c, e[[2L]])) set_of(d) else d))
    if (!any(vapply(nw, is.null, TRUE))) return(list(d, nw))
  }
  NULL
}

# the arguments list(class, term) of an operation on sets (α ∈ S, S ∪ T, …) made to have one class of elements, those of a function with one declaration made to fit its classes;
# NULL when no argument is a set, or that is not possible
join_sets <- function(c, hd, args) {
  if (!any(vapply(args, function(a) is_set(c, a[[1L]]), TRUE))) return(NULL)
  ents <- entries_for(c, hd); n <- length(args)
  if (any(vapply(ents, function(e) e[[1L]] %in% sets, TRUE))) {
    r <- common_class(c, lapply(args, function(a) { d <- set_elem(c, a[[1L]]); list(if (is.null(d)) norm(c, a[[1L]]) else d, a[[1L]], a[[2L]]) }))
    if (is.null(r)) return(NULL)
    return(lapply(seq_len(n), function(i) list(if (is_set(c, args[[i]][[1L]])) set_of(r[[1L]]) else r[[1L]], r[[2L]][[i]])))
  }
  ps <- chain(ents[[1L]][[2L]])[[1L]]
  if (length(ents) != 1L || length(ps) < n || any(vapply(ps[seq_len(n)], has_var, TRUE))) return(NULL)
  nw <- lapply(seq_len(n), function(i) fit(c, args[[i]][[2L]], args[[i]][[1L]], ps[[i]]))
  if (any(vapply(nw, is.null, TRUE))) NULL else lapply(seq_len(n), function(i) list(ps[[i]], nw[[i]]))
}
cons_list <- function(items, end) { for (x in rev(items)) end <- list("TApp", var_("∷"), list(x, end)); end }
# the elements of a list that is written out, and its end
list_parts <- function(loc, tl) {
  items <- list()
  while (tl[[1L]] == "TApp" && tl[[2L]][[1L]] == "TVar" && (tl[[2L]][[2L]] == "∷" || tl[[2L]][[2L]] == "hum:cons") && length(tl[[3L]]) == 2L && is.null(loc[[tl[[2L]][[2L]]]])) {
    items[[length(items) + 1L]] <- tl[[3L]][[1L]]; tl <- tl[[3L]][[2L]]
  }
  list(items, tl)
}
# { a, b, … } whose elements meet in one class; NULL for a list that is not written out
enumeration <- function(c, loc, args) {
  if (length(args) != 1L) return(NULL)
  lp <- list_parts(loc, args[[1L]]); els <- lapply(lp[[1L]], function(x) synth(c, loc, x)); tl <- lp[[2L]]
  if (length(els) == 0L || tl[[1L]] != "TVar" || !(tl[[2L]] %in% c("⊘", "hum:nil"))) return(NULL)
  r <- common_class(c, lapply(els, function(e) list(norm(c, e[[1L]]), e[[1L]], e[[2L]])))
  if (is.null(r)) cerr(paste0("the elements of a set have one class, not ", comma_sep(vapply(els, function(e) show_type(e[[1L]]), ""))))
  statement_of(c, loc, "enum", set_of(r[[1L]]), list(cons_list(r[[2L]], var_("⊘"))))
}

# the checked application (name new…) of class rt that is not a set
relation <- function(c, loc, name, rt, nw) {
  app_t <- list("TApp", var_(name), nw)
  bound <- names(loc); r <- norm(c, rt)
  if (name %in% rel_r && length(nw) == 2L) return(list(prop_ty, list("TQuote", app_t, loc)))
  if (name %in% conn_o && is_prop(c, rt)) return(list(prop_ty, list("TQuote", app_t, loc)))
  if ((identical(r, prop_ty) || identical(r, bool_ty)) && any(vapply(nw, function(a) mentions(c, a, bound), TRUE))) return(list(prop_ty, list("TQuote", app_t, loc)))
  list(rt, app_t)
}

# returns list(class, term)
synth <- function(c, loc, t) {
  switch(t[[1L]],
    TNum = list(num_class(t[[2L]]), t),
    TChr = list(K_("𝕮"), t),
    TStr = list(K_("𝕊"), t),
    TVar = {
      n <- t[[2L]]; ty <- loc[[n]]
      if (!is.null(ty)) list(ty, t)
      else {
        ents <- entries_for(c, n)
        if (length(ents) == 1L) list(apply_subst(ents[[1L]][[2L]], list(), TRUE), var_(ents[[1L]][[1L]]))
        else cerr(sprintf("%s is overloaded (%d declarations): use it applied to arguments", n, length(ents)))
      }
    },
    TAsc = {
      ty <- t[[3L]]; wf(c, ty); r <- synth(c, loc, t[[2L]]); fixed <- fit(c, r[[2L]], r[[1L]], ty)
      if (!is.null(fixed)) list(ty, fixed) else cerr(sprintf("ascription: a term of class %s is not in %s", show_type(r[[1L]]), show_type(ty)))
    },
    TLam = {
      ps <- t[[2L]]; loc2 <- loc; ptys <- list()
      for (p in ps) {
        n <- p[[1L]]; mty <- p[[2L]]
        if (is.null(mty)) cerr(sprintf("binder %s has no class: write (%s ∶ class ↦ …)", n, n))
        wf(c, mty); loc2[[n]] <- mty; ptys[[length(ptys) + 1L]] <- mty
      }
      r <- synth(c, loc2, t[[3L]])
      list(mk_chain(ptys, r[[1L]]), list("TLam", ps, r[[2L]]))
    },
    TQuote = list(prop_ty, t),
    TEmbed = {                                      # what elaborate leaves of [{…}] φ
      r <- synth(c, loc, t[[3L]]); k <- norm(c, r[[1L]])
      if (!identical(k, prop_ty) && !identical(k, bool_ty) && !is_set(c, k)) cerr(sprintf("an embedded declaration stands in front of a statement or a set, not of a term of class %s", show_type(r[[1L]])))
      r
    },
    TApp = {
      f <- t[[2L]]; as <- t[[3L]]
      if (f[[1L]] == "TVar" && f[[2L]] %in% c("hum:enum", enums) && is.null(loc[[f[[2L]]]])) { e <- enumeration(c, loc, as); if (!is.null(e)) return(e) }
      args <- vector("list", length(as))
      for (i in seq_along(as)) args[[i]] <- synth(c, loc, as[[i]])
      if (f[[1L]] == "TVar" && is.null(loc[[f[[2L]]]])) {
        h <- f[[2L]]
        resolved <- function(args) tryCatch(resolve_app(c, h, args, h), class_err = function(e) e)
        r <- resolved(args)
        if (inherits(r, "class_err")) { joined <- join_sets(c, h, args); if (!is.null(joined)) r <- resolved(joined) }
        if (inherits(r, "class_err")) {
          if (h %in% c("setb", "hum:setb") && length(args) == 2L) cerr(paste0("the condition of a set is a statement, not a term of class ", show_type(args[[2L]][[1L]])))
          j <- join_list(c, loc, t)
          if (!is.null(j)) j else stop(r)
        } else statement_of(c, loc, r[[1L]], r[[2L]], r[[3L]])
      } else {
        ft <- synth(c, loc, f)
        res <- try_apply(c, ft[[1L]], args)
        if (!is.null(res)) list(res[[1L]], list("TApp", ft[[2L]], res[[2L]]))
        else cerr(sprintf("cannot apply a function of class %s to (%s)", show_type(ft[[1L]]), comma_sep(vapply(args, function(a) show_type(a[[1L]]), ""))))
      }
    })
}

# a cons chain (a list literal) whose elements are truth values and statements is a list of statements: the truth values are made statements (prop);
# one whose elements are sets is a list of sets with one class of elements.  NULL when neither is the case.
join_list <- function(c, loc, t) {
  lp <- list_parts(loc, t); items <- lp[[1L]]; tl <- lp[[2L]]
  if (length(items) == 0L || !has_key(c$sigs, "∷")) return(NULL)
  el <- lapply(items, function(x) synth(c, loc, x))
  tct <- synth(c, loc, tl); tc <- tct[[1L]]
  if (identical(tct[[2L]], var_("⊘")) && all(vapply(el, function(e) is_set(c, e[[1L]]), TRUE))) {
    r <- common_class(c, lapply(el, function(e) list(set_elem(c, e[[1L]]), e[[1L]], e[[2L]])))
    return(if (is.null(r)) NULL else list(K_("𝔏", list(set_of(r[[1L]]))), cons_list(r[[2L]], tct[[2L]])))
  }
  list_prop <- K_("𝔏", list(prop_ty))
  if (!(any(vapply(el, function(e) is_prop(c, e[[1L]]), TRUE)) || identical(norm(c, tc), list_prop)) || !leq(c, tc, list_prop)) return(NULL)
  out <- tct[[2L]]
  for (e in rev(el)) {
    cl <- e[[1L]]; x <- e[[2L]]
    if (is_prop(c, cl)) out <- list("TApp", var_("∷"), list(x, out))
    else if (leq(c, cl, bool_ty)) out <- list("TApp", var_("∷"), list(list("TApp", var_("prop"), list(x)), out))
    else return(NULL)
  }
  list(list_prop, out)
}

# term (of class got) made to fit the class want: as it is, through one coercion, element by element for a list or pair literal, or — for a λ — by fitting its body.  NULL when it does not fit.
fit <- function(c, term, got, want) {
  if (leq(c, got, want)) return(term)
  g <- norm(c, got); w <- norm(c, want)
  via <- NULL                                      # through one coercion (the last one that fits wins)
  for (cn in c$coercions) for (ce in sigs_of(c, cn)) {
    cr <- chain(ce); cps <- cr[[1L]]
    if (length(cps) == 1L && leq(c, got, cps[[1L]]) && leq(c, cr[[2L]], want)) via <- list("TApp", var_(cn), list(term))
  }
  if (!is.null(via)) return(via)
  if (term[[1L]] == "TQuote" && term[[2L]][[1L]] == "TApp" && term[[2L]][[2L]][[1L]] == "TVar" && term[[2L]][[2L]][[2L]] %in% sets[-1L]) {     # {a, b, …} and the operations on sets
    ge <- set_elem(c, g); we <- set_elem(c, w); h <- term[[2L]][[2L]][[2L]]
    if (!is.null(ge) && !is.null(we)) {                                                          # each element made to fit
      cls <- function(d) if (h %in% enums) K_("𝔏", list(d)) else set_of(d)
      nw <- lapply(term[[2L]][[3L]], function(x) fit(c, x, cls(ge), cls(we)))
      if (any(vapply(nw, is.null, TRUE))) return(NULL)
      return(list("TQuote", list("TApp", var_(if (h %in% enums) enum_name(c, we) else h), nw), term[[3L]]))
    }
  }
  if (identical(term, var_("⊘")) && w[[1L]] == "K" && w[[2L]] == "𝔏") return(term)
  if (term[[1L]] == "TApp" && term[[2L]][[1L]] == "TVar" && length(term[[3L]]) == 2L && g[[1L]] == "K" && w[[1L]] == "K" && g[[2L]] == w[[2L]]) {
    h <- term[[2L]][[2L]]; a0 <- term[[3L]][[1L]]; a1 <- term[[3L]][[2L]]; gargs <- g[[3L]]; wargs <- w[[3L]]
    if (h == "∷" && g[[2L]] == "𝔏") {
      h2 <- fit(c, a0, gargs[[1L]], wargs[[1L]])
      if (!is.null(h2)) { t2 <- fit(c, a1, got, want); if (!is.null(t2)) return(list("TApp", var_("∷"), list(h2, t2))) }
    }
    if (h == "⊗" && g[[2L]] == "𝔓") {
      x <- fit(c, a0, gargs[[1L]], wargs[[1L]])
      if (!is.null(x)) { y <- fit(c, a1, gargs[[2L]], wargs[[2L]]); if (!is.null(y)) return(list("TApp", var_("⊗"), list(x, y))) }
    }
  }
  if (term[[1L]] == "TLam") {
    ps <- term[[2L]]; n <- length(ps)
    cg <- chain(g); pg <- cg[[1L]]; rg <- cg[[2L]]; cw <- chain(w); pw <- cw[[1L]]; rw <- cw[[2L]]
    if (length(pg) >= n && length(pw) >= n) {
      for (i in seq_len(n)) if (!leq(c, pw[[i]], pg[[i]])) return(NULL)
      nb <- fit(c, term[[3L]], mk_chain(pg[-seq_len(n)], rg), mk_chain(pw[-seq_len(n)], rw))
      if (!is.null(nb)) return(list("TLam", ps, nb))
    }
  }
  NULL
}

# after checking: which program symbols need the value of a free parameter (the least fixed point over their checked bodies).  defs: a list of list(name, params, body)
settle_taint <- function(c, defs) {
  defs <- Filter(function(d) !is_free(c, d[[1L]]), defs)                 # without the definitions of the free parameters
  rm(list = ls(c$taint, all.names = TRUE), envir = c$taint)
  for (d in defs) assign(d[[1L]], FALSE, envir = c$taint)
  repeat {
    changed <- FALSE
    for (d in defs) if (!c$taint[[d[[1L]]]] && mentions(c, d[[3L]], unlist(d[[2L]]))) { assign(d[[1L]], TRUE, envir = c$taint); changed <- TRUE }
    if (!changed) break
  }
}
check_entry <- function(c, name, params, body, entry) {
  cr <- chain(entry); ps <- cr[[1L]]; r <- cr[[2L]]
  if (length(params) > length(ps)) cerr(sprintf("%s has %d parameters but its class %s has only %d", name, length(params), show_type(entry), length(ps)))
  loc <- list()
  for (i in seq_along(params)) loc[[params[[i]]]] <- ps[[i]]
  want <- mk_chain(if (length(params) > 0L) ps[-seq_along(params)] else ps, r)
  gn <- synth(c, loc, body)
  fixed <- fit(c, gn[[2L]], gn[[1L]], want)
  if (is.null(fixed) && identical(norm(c, gn[[1L]]), K_("Param")) && !is.null(domain(c, want))) mismatch(c, name, "sym")
  if (is.null(fixed)) cerr(sprintf("%s: the body has class %s but %s was declared", name, show_type(gn[[1L]]), show_type(want)))
  fixed
}

# ---------------------------------------------------------------- statements
# check one statement; the checker keeps the effects it has before an error and the resolved statement is returned (NULL: the statement is as it was written).
check_statement <- function(c, st, trusted) {
  switch(st[[1L]],
    SDecl = {
      name <- st[[2L]]; ty <- st[[3L]]
      declare(c, name, ty)
      if (!trusted && has_key(c$undefined, name)) {
        h <- c_hum_name(c, name)
        cerr(sprintf("%s is declared and never defined; every declaration needs a definition:  sym \"%s\"  makes it a free parameter, unknown \"%s\" a placeholder", name, h, h))
      }
      fi <- free_index(c, name); pe <- c$program[[name]]
      if (!trusted && !is.null(fi) && !(!is.null(pe) && pe[[2L]] > 1L)) {      # (a second definition reports  name occupied)
        if (length(sigs_of(c, name)) > 1L) cerr(paste0(name, " is a free parameter, and a free parameter has one class"))
        c$free[[fi]] <- list(name, check_domain(c, ty))
      }
      NULL
    },
    SFact = { fact(c, st[[2L]]); NULL },
    SDef = {
      name <- st[[2L]]; params <- st[[3L]]; body <- st[[4L]]
      fi <- free_index(c, name)
      if (has_key(c$defined, name)) cerr(sprintf(if (is.null(fi)) "%s is defined twice" else "name occupied: %s is a free parameter of the project, or already defined, and is defined again", name))
      if (!has_key(c$sigs, name)) cerr(sprintf("%s is defined before it is declared:  write  %s ∶ <class>  first", name, name))
      assign(name, TRUE, envir = c$defined)
      sym_arg <- if (is.null(fi)) NULL else applied_to(body, "sym")
      if (trusted) NULL
      else if (!is.null(sym_arg)) {                 # x ≔ (sym "x"): x is bound to the symbol σ(x, its class)
        if (length(params) > 0L && !is.null(c$free[[fi]][[2L]])) cerr(paste0(name, " is a free parameter, and a free parameter takes no parameters"))
        l <- str_literal(sym_arg)
        if (!names_it(c, name, l)) mismatch(c, name, "sym")
        list("SDef", name, list(), app_("sym", list(list("TStr", l))))
      } else {
        body <- elaborate(c, bind_names(character(0), as.character(unlist(params))), body)
        entries <- sigs_of(c, name); out <- NULL
        for (entry in entries) {
          newbody <- check_entry(c, name, params, body, entry)
          if (is.null(out)) { assign(name, mentions(c, newbody, unlist(params)), envir = c$taint); placeholders(c, name, newbody); out <- list("SDef", name, params, newbody) }
        }
        if (is.null(out)) cerr("no declaration")
        out
      }
    })
}
