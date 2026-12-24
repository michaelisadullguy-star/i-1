# program.R -- loader / driver for i-1 programs (port of schimo/src/program.rkt).
# A file is read in the notation chosen by its extension (x.bin.imo, x.hum.imo, x.imo = spec) or by section headers (@bin @spec @hum on a line of their own).  Every section is translated
# to spec statements, the whole program is checked by the class checker, and the definitions are run by the evaluator (lazy, call-by-need).  A symbol defined by
# (sym "x")  is a FREE PARAMETER (docs/predicates.md §2): its value cannot be demanded (kind "demand").  A symbol defined by  (unknown "x")  is a placeholder: demanding it ends the run
# with  x unknown  (kind "placeholder").
# The program is an environment: doc1, doc2, hum, statements (a list of list(file, statement, trusted)), checker, resolved (a list aligned with statements; NULL: the statement had an error),
# errors (list of list(file, what, message)), notation_of (env), out_mode, pre_count, pre_checked, user_defs (list of list(name, core)), defined (env), machine.

# ---------------------------------------------------------------- the prelude: read from the repository, parsed and checked once, kept in a cache file
rimo_root <- function() get("RIMO_ROOT", envir = globalenv())
prelude_files <- function(root) {
  man <- split_on(read_utf8(file.path(root, "lib", "MANIFEST")), "\n")
  man <- man[nchar(man) > 0L & !startsWith(man, "⍝")]
  file.path(root, "lib", man)
}
new_program_bare <- function(d1, d2, hum, checker) {
  p <- new.env(hash = FALSE, parent = emptyenv())
  p$doc1 <- d1; p$doc2 <- d2; p$hum <- hum; p$statements <- list(); p$checker <- checker; p$resolved <- list(); p$errors <- list()
  p$notation_of <- new.env(hash = TRUE, parent = emptyenv()); p$out_mode <- NULL; p$pre_count <- 0L; p$pre_checked <- 0L; p$user_defs <- list()
  p$defined <- new.env(hash = TRUE, parent = emptyenv()); p$machine <- NULL
  p
}
new_program <- function(root = rimo_root()) {
  d1 <- doc1_parse(read_utf8(file.path(root, "docs", "doc1.sbl")))
  d2 <- doc2_remap(doc2_parse(read_utf8(file.path(root, "docs", "doc2.sbl"))), d1)
  checker <- new_checker()
  ov <- overload_table(d2)
  for (k in ls(ov, all.names = TRUE)) assign(k, get(k, envir = ov), envir = checker$overloads)
  # spec symbol -> its human name (reverse doc 2: the first entry that has it on its right)
  for (e in d2[[1L]]) if (e[[3L]] %in% c("value", "infixl", "infixr", "infix", "prefix")) for (x in e[[2L]]) if (!has_key(checker$human, x)) assign(x, e[[1L]], envir = checker$human)
  new_program_bare(d1, d2, mk_hum(d2), checker)
}
cache_dir <- function() { d <- Sys.getenv("RIMO_CACHE", file.path(path.expand("~"), ".cache", "rimo")); dir.create(d, recursive = TRUE, showWarnings = FALSE); d }
prelude_key <- function(root) {
  fs <- c(prelude_files(root), file.path(root, "docs", "doc1.sbl"), file.path(root, "docs", "doc2.sbl"), file.path(root, "lib", "MANIFEST"),
          file.path(rimo_src, c("base.R", "syntax.R", "layers.R", "hum.R", "types.R", "program.R")))
  tf <- tempfile(); writeLines(paste(unname(tools::md5sum(fs)), collapse = ""), tf)
  k <- unname(tools::md5sum(tf)); unlink(tf); k
}
# a program with the prelude loaded and its statements checked (from the cache when there is one)
prelude_program <- function(root) {
  key <- prelude_key(root)
  file <- file.path(cache_dir(), paste0("prelude-", key, ".rds"))
  if (file.exists(file)) {
    st <- tryCatch(readRDS(file), error = function(e) NULL)
    if (!is.null(st)) {
      p <- new_program_bare(st$doc1, st$doc2, st$hum, st$checker)
      p$statements <- st$statements; p$pre_count <- st$pre_count; p$pre_checked <- st$pre_count
      return(p)
    }
  }
  p <- new_program(root)
  for (f in prelude_files(root)) add_file(p, f, read_utf8(f), TRUE)
  p$pre_count <- length(p$statements)
  for (e in p$statements) check_statement(p$checker, e[[2L]], TRUE)
  p$pre_checked <- p$pre_count
  tmp <- paste0(file, ".", Sys.getpid())
  saveRDS(list(doc1 = p$doc1, doc2 = p$doc2, hum = p$hum, checker = p$checker, statements = p$statements, pre_count = p$pre_count), tmp, compress = FALSE)
  file.rename(tmp, file)
  p
}

# add the text of a file (or of a string) in the given default notation
add_text <- function(p, text, name, trusted, notation) {
  out_mode <- p$out_mode
  lines <- split_on(text, "\n")
  for (i in seq_along(lines)) {
    words <- split_ws(lines[i])
    if (length(words) == 2L && words[1L] == "@out") {
      w <- words[2L]
      if (w %in% c("bin", "spec", "hum")) { out_mode <- w; lines[i] <- "" } else parse_err(sprintf("%s: @out takes bin, spec or hum, not %s", name, w))
    }
  }
  text2 <- paste(lines, collapse = "\n")
  p$out_mode <- out_mode
  for (sec in split_sections(text2, notation)) {
    mode <- sec[[1L]]; chunk <- sec[[2L]]
    sts <- if (mode == "spec") parse_statements(chunk) else if (mode == "bin") parse_statements(bin_to_spec_text(chunk, p$doc1)) else hum_statements(p$hum, chunk)
    if (!trusted) for (st in sts) if (st[[1L]] == "SDef") assign(st[[2L]], mode, envir = p$notation_of)
    for (st in sts) p$statements[[length(p$statements) + 1L]] <- list(name, st, trusted)
  }
}

# add a file; a bin program brings its local symbol table (x.sbl next to x.bin.imo)
add_file <- function(p, path, text, trusted) {
  k <- rfind_sub(path, ".imo")
  before <- if (!is.null(k)) substr(path, 1L, k - 1L) else path
  replace_all <- function(s, a, b) paste(split_on(s, a), collapse = b)
  local <- paste0(replace_all(replace_all(replace_all(before, ".bin", ""), ".hum", ""), ".spec", ""), ".sbl")
  uses_bin <- default_notation(path) == "bin" || contains_sub(paste0("\n", text), "\n@bin")
  if (uses_bin && file.exists(local) && !dir.exists(local)) {
    tbl <- tryCatch(read_utf8(local), bad_utf8 = function(e) stop(host_err("parse", sprintf("%s: %s", local, conditionMessage(e)))))
    for (line in split_on(tbl, "\n")) {
      if (contains_sub(line, " := ") && !starts_with(line, "⍝")) {
        parts <- split_on(line, " := ")
        if (length(parts) != 2L) parse_err(sprintf("bad line in %s", basename_of(local)))
        a <- strip(parts[1L]); b <- strip(parts[2L])
        if (!has_key(p$doc1$s2b, a)) {
          other <- getk(p$doc1$b2s, b)
          if (!is.null(other)) parse_err(sprintf("%s: local code %s for %s is already doc 1's code for %s (doc 1 grew: regenerate the local table with  i1.py translate … --to bin)", basename_of(local), b, a, other))
          doc1_add_local(p$doc1, a, b)
        }
      }
    }
  }
  add_text(p, text, path, trusted, default_notation(path))
}

# ---------------------------------------------------------------- checking
class_or_stmt <- function(ty) {
  r <- ty
  while (r[[1L]] == "K" && r[[2L]] == "→" && length(r[[3L]]) == 2L) r <- r[[3L]][[2L]]
  identical(r, K_("𝒦")) || identical(r, K_("𝒮"))
}
symbol_g <- "((sym …) in …)"                       # stands for an ascribed name in the estimate of free_of
# the names a term refers to (an overloaded name stands for all its candidates)
refs <- function(t, bound, overloads) {
  switch(t[[1L]],
    TVar = { n <- t[[2L]]; if (n %in% bound) character(0) else { o <- getk(overloads, n); if (!is.null(o)) o else n } },
    TApp = { s <- refs(t[[2L]], bound, overloads); for (a in t[[3L]]) s <- union(s, refs(a, bound, overloads)); s },
    TLam = refs(t[[3L]], c(bound, vapply(t[[2L]], function(p) p[[1L]], "")), overloads),
    TAsc = c(if (!is.null(applied_to(t[[2L]], "sym")) && !identical(t[[3L]], K_("Param"))) symbol_g else character(0), refs(t[[2L]], bound, overloads)),
    TEmbed = refs(t[[3L]], c(bound, vapply(t[[2L]], function(q) q[[1L]], "")), overloads),
    character(0))
}
# before checking: what the program defines, which of its names are free parameters (defined by sym, of a class other than Param), which it declares and never defines, and a first estimate of
# which definitions need the value of a free parameter
clear_env <- function(e) rm(list = ls(e, all.names = TRUE), envir = e)
free_of <- function(c, stmts, from) {
  new <- function() new.env(hash = TRUE, parent = emptyenv())
  defined <- new(); classes <- new(); by_sym <- new(); order <- character(0); uses <- list()
  clear_env(c$program); clear_env(c$undefined); clear_env(c$raw_taint); clear_env(c$taint)
  c$embedded <- list()
  for (e in stmts) { s <- e[[2L]]; if (s[[1L]] == "SDef") assign(s[[2L]], TRUE, envir = defined) }
  own <- lapply(Filter(function(e) !e[[3L]], drop_first(stmts, from)), function(e) e[[2L]])
  for (s in own) {
    n <- s[[2L]]
    if (s[[1L]] == "SDef") {
      if (!is.null(applied_to(s[[4L]], "sym"))) assign(n, TRUE, envir = by_sym)
      uses[[n]] <- refs(s[[4L]], unlist(s[[3L]]), c$overloads)
    } else if (s[[1L]] == "SDecl" && !has_key(classes, n)) { assign(n, s[[3L]], envir = classes); order <- c(order, n) }
  }
  free <- Filter(function(n) has_key(by_sym, n) && !identical(getk(classes, n), K_("Param")), order)
  c$free <- lapply(free, function(n) list(n, NULL))
  for (s in own) {
    n <- s[[2L]]
    if (s[[1L]] == "SDecl" && !has_key(defined, n) && !class_or_stmt(s[[3L]])) assign(n, TRUE, envir = c$undefined)
    if (s[[1L]] == "SDef" && has_key(classes, n)) { old <- c$program[[n]]; assign(n, list(getk(classes, n), if (is.null(old)) 1L else old[[2L]] + 1L), envir = c$program) }
  }
  library <- ls(c$program, all.names = TRUE)         # the definition of a library name counts: the program's is then its second
  if (length(library) > 0L) for (e in stmts) if (e[[3L]] && e[[2L]][[1L]] == "SDef" && e[[2L]][[2L]] %in% library) {
    n <- e[[2L]][[2L]]; old <- c$program[[n]]; assign(n, list(old[[1L]], old[[2L]] + 1L), envir = c$program)
  }
  tainted <- c(symbol_g, free)
  repeat {
    nw <- character(0)
    for (n in names(uses)) if (!(n %in% tainted) && any(uses[[n]] %in% tainted)) nw <- c(nw, n)
    if (length(nw) == 0L) break
    tainted <- c(tainted, nw)
  }
  for (n in tainted) if (!(n %in% free)) assign(n, TRUE, envir = c$raw_taint)
}

# the 'files' of the statements the checker adds: the table of definitions, the symbols of embedded declarations
quote_f <- "<quote>"
embed_f <- "<embed>"

# main is evaluated, so its value may not need that of a free parameter (docs/spec, Definition 13.3): a main about one is a statement.  The error names the first free parameter that its value
# needs (breadth first).
ground_main <- function(p) {
  c <- p$checker
  if (length(p$errors) > 0L || !isTRUE(c$taint[["main"]])) return(invisible(NULL))
  defs <- new.env(hash = TRUE, parent = emptyenv()); file <- NULL
  for (i in seq_along(p$statements)) {
    e <- p$statements[[i]]; r <- p$resolved[[i]]
    if (!e[[3L]] && is.list(r) && r[[1L]] == "SDef") { if (r[[2L]] == "main" && is.null(file)) file <- e[[1L]]; assign(r[[2L]], r, envir = defs) }
  }
  enter <- function(n) { d <- getk(defs, n); if (is.null(d)) list() else list(list(d[[4L]], as.character(unlist(d[[3L]])))) }
  seen <- character(0); found <- ""; todo <- enter("main")
  while (length(todo) > 0L && found == "") {
    nxt <- list()
    for (x in todo) {
      t <- x[[1L]]; bound <- x[[2L]]
      if (t[[1L]] == "TVar" && !(t[[2L]] %in% bound) && !(t[[2L]] %in% seen)) {
        seen <- c(seen, t[[2L]])
        if (is_free(c, t[[2L]])) { found <- t[[2L]]; break }
        if (isTRUE(c$taint[[t[[2L]]]])) nxt <- c(nxt, enter(t[[2L]]))
      } else if (t[[1L]] == "TApp") nxt <- c(nxt, lapply(c(list(t[[2L]]), t[[3L]]), function(a) list(a, bound)))
      else if (t[[1L]] == "TLam") nxt <- c(nxt, list(list(t[[3L]], c(bound, vapply(t[[2L]], function(q) q[[1L]], "")))))
    }
    todo <- nxt
  }
  sg <- sigs_of(c, "main")
  p$errors <- list(list(file, "main", sprintf("its value needs the free parameter %s, which has no value: a main about a free parameter is a statement (class Prop), not a %s",
                                              c_hum_name(c, found), if (length(sg) > 0L) show_type(sg[[1L]]) else "")))
}

# program-local codes (doc 1 format) for the program's own symbols, assigned when the program is checked and in a fixed order
codes_of <- function(p) {
  order <- vapply(p$checker$free, function(u) u[[1L]], "")
  for (e in p$statements) {
    s <- e[[2L]]
    if (s[[1L]] == "SDecl" && !e[[3L]] && s[[2L]] != env_name && has_key(p$checker$sigs, s[[2L]])) order <- c(order, s[[2L]])
  }
  for (n in order) doc1_code(p$doc1, n, TRUE)
}

# replace every statement φ by  simplify′ ε⌜⌝ ⌜φ⌝  and add the table of definitions
quote_program <- function(p) {
  sts <- vector("list", length(p$statements))
  for (i in seq_along(p$statements)) sts[[i]] <- list(p$statements[[i]][[3L]], p$resolved[[i]])
  qd <- mk_quoter(p$checker, sts, p$doc1); qr <- qd[[1L]]
  st <- new.env(hash = FALSE, parent = emptyenv()); st$doc <- qd[[2L]]; st$needed <- character(0)
  replaced <- list()
  for (i in seq_along(p$resolved)) {
    r <- p$resolved[[i]]
    if (is.list(r) && r[[1L]] == "SDef" && has_quote(r[[4L]])) replaced[[length(replaced) + 1L]] <- list(i, list("SDef", r[[2L]], r[[3L]], quote_replace(qr, st, r[[4L]])))
  }
  tab <- quote_table(qr, st)
  for (e in replaced) p$resolved[[e[[1L]]]] <- e[[2L]]
  p$doc1 <- st$doc
  env_ty <- K_("𝔏", list(K_("𝔓", list(K_("𝔇"), K_("𝔔")))))
  tryCatch(declare(p$checker, env_name, env_ty), class_err = function(e) eval_err(sprintf("quote: ε⌜⌝ declaration: %s", e$msg)))
  at <- 0L
  while (at < length(p$statements) && p$statements[[at + 1L]][[3L]]) at <- at + 1L
  decl_st <- list("SDecl", env_name, env_ty); def_st <- list("SDef", env_name, list(), tab)
  ins <- function(lst, x) append(lst, list(x), after = at)
  p$statements <- ins(ins(p$statements, list(quote_f, def_st, FALSE)), list(quote_f, decl_st, FALSE))
  p$resolved <- ins(ins(p$resolved, def_st), decl_st)
}

# check the program: class errors are collected in `errors`; the statements that mention a relation on ℝ[i] or a free parameter are then written as codes
check_program <- function(p) {
  given <- Filter(function(e) !(e[[1L]] %in% c(quote_f, embed_f)), p$statements)
  c <- p$checker
  free_of(c, given, p$pre_checked)
  stmts <- given[seq_len(p$pre_checked)]; resolved <- lapply(stmts, function(e) e[[2L]]); errors <- list()
  push <- function(e, r) { k <- length(stmts) + 1L; stmts[[k]] <<- e; resolved[k] <<- list(r) }      # (r may be NULL)
  for (e in drop_first(given, p$pre_checked)) {
    st <- e[[2L]]
    r <- tryCatch({ nw <- check_statement(c, st, e[[3L]]); if (is.null(nw)) st else nw }, class_err = function(x) x)
    if (inherits(r, "class_err")) {
      what <- switch(st[[1L]], SDef = st[[2L]], SDecl = st[[2L]], pp_statement(st))
      errors[[length(errors) + 1L]] <- list(e[[1L]], what, r$msg); r <- NULL
    }
    for (m in c$embedded) {                         # the symbols of its embedded declarations are declared in front of it
      d <- list("SDecl", m[[1L]], m[[2L]]); f <- list("SDef", m[[1L]], list(), app_("sym", list(list("TStr", base_name(m[[1L]])))))
      push(list(embed_f, d, FALSE), d); push(list(embed_f, f, FALSE), f)
    }
    c$embedded <- list()
    push(e, r)
  }
  p$statements <- stmts; n <- length(stmts)
  # the free parameters in declaration order
  decls <- vapply(stmts, function(e) if (e[[2L]][[1L]] == "SDecl") e[[2L]][[2L]] else "", "")
  c$free <- c$free[order(match(vapply(c$free, function(f) f[[1L]], ""), decls))]
  defs_for_taint <- list()
  for (i in seq_len(n)) { e <- p$statements[[i]]; r <- resolved[[i]]; if (!e[[3L]] && is.list(r) && r[[1L]] == "SDef") defs_for_taint[[length(defs_for_taint) + 1L]] <- list(r[[2L]], r[[3L]], r[[4L]]) }
  settle_taint(c, defs_for_taint)
  p$resolved <- resolved; p$errors <- errors
  ground_main(p)
  if (length(p$errors) == 0L) {
    codes_of(p)
    if (any(vapply(p$resolved, function(r) is.list(r) && r[[1L]] == "SDef" && has_quote(r[[4L]]), TRUE))) quote_program(p)
    rm(list = ls(p$defined, all.names = TRUE), envir = p$defined)
    ud <- list()
    for (i in seq_along(p$resolved)) {
      r <- p$resolved[[i]]
      if (is.list(r) && r[[1L]] == "SDef") { assign(r[[2L]], TRUE, envir = p$defined); if (i > p$pre_count && !is_free(c, r[[2L]])) ud[[length(ud) + 1L]] <- erase_def(r[[2L]], unlist(r[[3L]]), r[[4L]]) }
    }
    p$user_defs <- ud
  }
}

# ---------------------------------------------------------------- building
user_statements <- function(p) {
  out <- list()
  for (i in seq_along(p$statements)) if (!p$statements[[i]][[3L]] && !is.null(p$resolved[[i]])) out[[length(out) + 1L]] <- p$resolved[[i]]
  out
}
spec_text <- function(p) paste0(vapply(user_statements(p), function(s) paste0(pp_statement(s), "\n"), ""), collapse = "")
bin_text <- function(p) spec_statements_to_bin_text(user_statements(p), p$doc1, TRUE)
local_table <- function(p) doc1_render(p$doc1, "program-local symbols (same format as doc 1)")

# build the evaluator: the definitions of the embedded prelude are compiled when they are first needed
build_machine <- function(p) {
  defs <- list()
  for (i in seq_len(p$pre_count)) { d <- p$resolved[[i]]; if (is.list(d) && d[[1L]] == "SDef") defs[[length(defs) + 1L]] <- list(d[[2L]], list("term", d[[3L]], d[[4L]])) }
  for (d in p$user_defs) defs[[length(defs) + 1L]] <- list(d[[1L]], list("core", d[[2L]]))
  extra <- lapply(p$checker$free, function(u) {
    h <- c_hum_name(p$checker, u[[1L]])
    list(u[[1L]], new_th(list(S_FAIL, host_err("demand", sprintf("%s is a free parameter, so it has no value; use it in a statement — a relation such as %s == 1 — which is simplified, not evaluated", h, h)))))
  })
  # the placeholders of the program: every (unknown "x") is a global of its own (erase), whose value is the error  x unknown
  lits <- unique(unlist(lapply(ls(p$checker$program, all.names = TRUE), function(n) c(n, c_hum_name(p$checker, n), base_name(n)))))
  for (x in lits) extra[[length(extra) + 1L]] <- list(paste0(unknown_g, x), new_th(list(S_FAIL, host_err("placeholder", paste0(x, " unknown")))))
  p$machine <- machine_build(defs, extra)
}
# the globals that some definition of the program uses and nothing defines (checked programs only)
missing_globals <- function(p) {
  if (length(p$errors) > 0L) return(character(0))
  isdef <- function(n) has_key(p$defined, n) || starts_with(n, unknown_g)
  out <- character(0)
  for (d in p$user_defs) {
    stack <- list(d[[2L]])
    while (length(stack) > 0L) {
      c <- stack[[length(stack)]]; stack[[length(stack)]] <- NULL
      switch(c[[1L]], CG = if (!isdef(c[[2L]])) out <- c(out, c[[2L]]), CL = stack[[length(stack) + 1L]] <- c[[2L]], CA = { stack[[length(stack) + 1L]] <- c[[3L]]; stack[[length(stack) + 1L]] <- c[[2L]] })
    }
  }
  sort(unique(out), method = "radix")
}
val <- function(p, n) global(p$machine, n)

# load the prelude and the files and check them.  files: a list of list(path, text)
load_program <- function(files, trusted_paths, with_prelude) {
  p <- if (with_prelude) prelude_program(rimo_root()) else new_program()
  for (f in files) add_file(p, f[[1L]], f[[2L]], f[[1L]] %in% trusted_paths)
  check_program(p)
  p
}
