(* program.ml -- loader / driver for i-1 programs (port of rustimo/src/program.rs).
   A file is read in the notation chosen by its extension (x.bin.imo, x.hum.imo, x.imo = spec) or by section headers (@bin @spec @hum on a
   line of their own).  Every section is translated to spec statements, the whole program is checked by the class checker, and the
   definitions are run by the evaluator (lazy, call-by-need).
   A symbol that the program defines by  (sym "x")  is a FREE PARAMETER (docs/predicates.md §2): its class must be a number class, a statement
   about it is simplified by lib/solve.imo, and its value cannot be demanded (Err (Demand _)).  A symbol defined by  (unknown "x")  is a
   placeholder: demanding it ends the run with  x unknown  (Err (Placeholder _)). *)
open Base
open Core
open Hum
open Layers
open Quote
open Syntax
open Types

type program = {
  mutable doc1 : doc1;
  doc2 : doc2;
  hum : hum;
  mutable statements : (string * stmt * bool) array; (* file, statement, trusted *)
  checker : checker;
  mutable resolved : stmt option array; (* aligned with `statements` (None: the statement had an error) *)
  mutable errors : (string * string * string) list; (* file, what, message *)
  notation_of : (string, string) Hashtbl.t; (* defined symbol -> the notation of the section that defines it *)
  mutable out_mode : string option; (* set by an  @out bin|spec|hum  line *)
  mutable pre_count : int; (* the number of statements that came from the embedded prelude (they are first, and trusted) *)
  mutable user_defs : (string * core) list; (* the definitions of the program itself, erased to de Bruijn terms (made by `check`) *)
  defined : (string, unit) Hashtbl.t; (* every name that is defined (prelude and program), made by `check` *)
  mutable machine : machine option;
}

type source_file = { path : string; text : string }

let new_program () : program =
  let d1 = doc1_parse Data_gen.doc1 in
  let d2 = remap (doc2_parse Data_gen.doc2) d1 in
  let checker = new_checker () in
  Hashtbl.iter (fun k v -> Hashtbl.replace checker.overloads k v) (overload_table d2);
  (* spec symbol -> its human name (reverse doc 2: the first entry that has it on its right) *)
  List.iter
    (fun (e : entry) ->
       if List.mem e.role [ "value"; "infixl"; "infixr"; "infix"; "prefix" ] then
         List.iter (fun x -> if not (Hashtbl.mem checker.human x) then Hashtbl.replace checker.human x e.hum) e.rhs)
    d2.entries;
  {
    doc1 = d1; doc2 = d2; hum = mk_hum d2; statements = [||]; checker; resolved = [||]; errors = []; notation_of = Hashtbl.create 64;
    out_mode = None; pre_count = 0; user_defs = []; defined = Hashtbl.create 16384; machine = None;
  }

(* add the text of a file (or of a string) in the given default notation *)
let add_text (p : program) (text : string) (name : string) (trusted : bool) (notation : string) : unit =
  let out_mode = ref p.out_mode in
  let lines = ref [] in
  List.iter
    (fun ln ->
       let words = split_ws ln in
       match words with
       | [ "@out"; w ] ->
         if w = "bin" || w = "spec" || w = "hum" then (out_mode := Some w; lines := "" :: !lines)
         else parse_err (Printf.sprintf "%s: @out takes bin, spec or hum, not %s" name w)
       | _ -> lines := ln :: !lines)
    (String.split_on_char '\n' text);
  let text2 = String.concat "\n" (List.rev !lines) in
  p.out_mode <- !out_mode;
  List.iter
    (fun (mode, chunk) ->
       let sts =
         match mode with
         | "spec" -> parse_statements chunk
         | "bin" -> parse_statements (bin_to_spec_text chunk p.doc1)
         | _ -> hum_statements p.hum chunk
       in
       if not trusted then List.iter (function Def (n, _, _) -> Hashtbl.replace p.notation_of n mode | _ -> ()) sts;
       p.statements <- Array.append p.statements (Array.of_list (List.map (fun st -> (name, st, trusted)) sts)))
    (split_sections text2 notation)

(* add a file; a bin program brings its local symbol table (x.sbl next to x.bin.imo) *)
let add_file (p : program) (f : source_file) (trusted : bool) : unit =
  let path = f.path in
  let before = match rfind_sub path ".imo" with Some k -> String.sub path 0 k | None -> path in
  let replace_all s a b = String.concat b (split_on s a) in
  let local = replace_all (replace_all (replace_all before ".bin" "") ".hum" "") ".spec" "" ^ ".sbl" in
  let uses_bin = default_notation path = "bin" || contains_sub ("\n" ^ f.text) "\n@bin" in
  if uses_bin && Sys.file_exists local && not (Sys.is_directory local) then begin
    let tbl = try read_utf8 local with Bad_utf8 e -> raise (Err (Parse (Printf.sprintf "%s: %s" local e))) in
    List.iter
      (fun line ->
         if contains_sub line " := " && not (starts_with line "⍝") then begin
           let parts = split_on line " := " in
           if List.length parts <> 2 then parse_err (Printf.sprintf "bad line in %s" (basename local));
           let a = strip (List.nth parts 0) and b = strip (List.nth parts 1) in
           if Hashtbl.mem p.doc1.s2b a then ()
           else begin
             (match Hashtbl.find_opt p.doc1.b2s b with
              | Some other ->
                parse_err
                  (Printf.sprintf "%s: local code %s for %s is already doc 1's code for %s (doc 1 grew: regenerate the local table with  i1.py translate … --to bin)"
                     (basename local) b a other)
              | None -> ());
             doc1_add_local p.doc1 a b
           end
         end)
      (String.split_on_char '\n' tbl)
  end;
  add_text p f.text path trusted (default_notation path)

(* ------------------------------------------------------------ checking *)
let is_class_or_stmt (ty : ty) : bool =
  let rec go = function K (n, [ _; b ]) when n = "→" -> go b | t -> t in
  let r = go ty in
  r = kk "𝒦" || r = kk "𝒮"

(* stands for an ascribed name in the estimate of free_of *)
let symbol_g = "((sym …) in …)"

let rec refs (t : term) (bound : SS.t) (overloads : (string, string list) Hashtbl.t) : SS.t =
  match t with
  | Var n ->
    if SS.mem n bound then SS.empty
    else (match Hashtbl.find_opt overloads n with Some v -> SS.of_list v | None -> SS.singleton n)
  | App (f, args) -> List.fold_left (fun s a -> SS.union s (refs a bound overloads)) (refs f bound overloads) args
  | Lam (ps, b) -> refs b (List.fold_left (fun bd (n, _) -> SS.add n bd) bound ps) overloads
  | Asc (e, ty) ->
    let r = refs e bound overloads in
    if applied_to e "sym" <> None && ty <> kk "Param" then SS.add symbol_g r else r
  | Embed (ns, b) -> refs b (List.fold_left (fun bd (n, _) -> SS.add n bd) bound ns) overloads
  | _ -> SS.empty

(* before checking: what the program defines, which of its names are free parameters (defined by sym, of a class other than Param), which it
   declares and never defines, and a first estimate of which definitions need the value of a free parameter *)
let free_of (c : checker) (stmts : (string * stmt * bool) array) : unit =
  let each f = Array.iter f stmts in
  let defined = Hashtbl.create 1024 and classes = Hashtbl.create 64 and by_sym = Hashtbl.create 16 in
  List.iter Hashtbl.reset [ c.undefined; c.raw_taint ];
  Hashtbl.reset c.program;
  Hashtbl.reset c.taint;
  c.embedded <- [];
  let order = ref [] and user = ref [] in
  each (fun (_, s, trusted) ->
      match s with
      | Def (n, ps, b) ->
        Hashtbl.replace defined n ();
        if not trusted then begin
          user := (n, ps, b) :: !user;
          if applied_to b "sym" <> None then Hashtbl.replace by_sym n ()
        end
      | Decl (n, ty) when not trusted -> if not (Hashtbl.mem classes n) then (Hashtbl.replace classes n ty; order := n :: !order)
      | _ -> ());
  let user = List.rev !user in
  each (fun (_, s, trusted) ->
      match s with
      | Decl (n, ty) when not (trusted || Hashtbl.mem defined n || is_class_or_stmt ty) -> Hashtbl.replace c.undefined n ()
      | _ -> ());
  let free = List.filter (fun n -> Hashtbl.mem by_sym n && Hashtbl.find classes n <> kk "Param") (List.rev !order) in
  List.iter
    (fun (n, _, _) ->
       match Hashtbl.find_opt classes n with
       | Some t -> Hashtbl.replace c.program n (t, 1 + match Hashtbl.find_opt c.program n with Some (_, k) -> k | None -> 0)
       | None -> ())
    user;
  each (fun (_, s, trusted) ->
      match s with
      | Def (n, _, _) when trusted -> (* the definition of a library name counts: the program's is then its second *)
        (match Hashtbl.find_opt c.program n with Some (t, k) -> Hashtbl.replace c.program n (t, k + 1) | None -> ())
      | _ -> ());
  let uses = Hashtbl.create 64 in
  List.iter (fun (n, ps, b) -> Hashtbl.replace uses n (refs b (SS.of_list ps) c.overloads)) user;
  let tainted = ref (SS.of_list (symbol_g :: free)) in
  let go = ref true in
  while !go do
    let nw = Hashtbl.fold (fun n u acc -> if (not (SS.mem n !tainted)) && SS.exists (fun x -> SS.mem x !tainted) u then n :: acc else acc) uses [] in
    if nw = [] then go := false else tainted := List.fold_left (fun s n -> SS.add n s) !tainted nw
  done;
  c.free <- List.map (fun n -> (n, None)) free;
  SS.iter (fun n -> if not (List.mem n free) then Hashtbl.replace c.raw_taint n ()) !tainted

(* the 'files' of the statements the checker adds: the table of definitions, the symbols of embedded declarations *)
let quote_f = "<quote>"
let embed_f = "<embed>"

(* main is evaluated, so its value may not need that of a free parameter (docs/spec, Definition 13.3): a main about one is a statement.  The
   error names the first free parameter that its value needs. *)
let ground_main (p : program) : unit =
  let c = p.checker in
  let tainted n = Hashtbl.find_opt c.taint n = Some true in
  if p.errors = [] && tainted "main" then begin
    let defs = Hashtbl.create 64 in
    Array.iteri
      (fun i r -> match r with Some (Def (n, ps, b)) when (let _, _, t = p.statements.(i) in not t) -> Hashtbl.replace defs n (ps, b) | _ -> ())
      p.resolved;
    let todo = Queue.create () and seen = Hashtbl.create 16 and found = ref None in
    let enter n = match Hashtbl.find_opt defs n with Some (ps, b) -> Queue.add (b, SS.of_list ps) todo | None -> () in
    enter "main";
    while !found = None && not (Queue.is_empty todo) do
      let t, bound = Queue.pop todo in
      match t with
      | Var n when not (SS.mem n bound || Hashtbl.mem seen n) ->
        Hashtbl.replace seen n ();
        if is_free c n then found := Some n else if tainted n then enter n
      | App (f, args) -> List.iter (fun x -> Queue.add (x, bound) todo) (f :: args)
      | Lam (ps, b) -> Queue.add (b, List.fold_left (fun s (n, _) -> SS.add n s) bound ps) todo
      | _ -> ()
    done;
    let file = Array.fold_left (fun acc (f, s, t) -> match s with Def ("main", _, _) when acc = "" && not t -> f | _ -> acc) "" p.statements in
    let msg =
      Printf.sprintf
        "its value needs the free parameter %s, which has no value: a main about a free parameter is a statement (class Prop), not a %s"
        (match !found with Some n -> c_hum_name c n | None -> "")
        (match sigs_of c "main" with t :: _ -> show_type t | [] -> "")
    in
    p.errors <- [ (file, "main", msg) ]
  end

(* program-local codes (doc 1 format) for the program's own symbols, assigned when the program is checked and in a fixed order *)
let codes_of (p : program) : unit =
  let order = ref (List.rev_map fst p.checker.free) in
  Array.iter
    (fun (_, s, trusted) ->
       match s with Decl (n, _) when (not trusted) && n <> env_name && Hashtbl.mem p.checker.sigs n -> order := n :: !order | _ -> ())
    p.statements;
  List.iter (fun n -> ignore (doc1_code p.doc1 n true)) (List.rev !order)

(* replace every statement φ by  simplify′ ε⌜⌝ ⌜φ⌝  and add the table of definitions *)
let quote_program (p : program) : unit =
  let sts = Array.to_list (Array.mapi (fun i (_, _, t) -> (t, p.resolved.(i))) p.statements) in
  let qr, d1 = mk_quoter p.checker sts p.doc1 in
  let st = { doc = d1; needed = [] } in
  let replaced = ref [] in
  Array.iteri
    (fun i r ->
       match r with
       | Some (Def (n, ps, b)) when has_quote b ->
         let b2 = quote_replace qr st b in
         replaced := (i, Def (n, ps, b2)) :: !replaced
       | _ -> ())
    p.resolved;
  let tab = quote_table qr st in
  List.iter (fun (i, s) -> p.resolved.(i) <- Some s) !replaced;
  p.doc1 <- st.doc;
  let env_ty = K ("𝔏", [ K ("𝔓", [ kk "𝔇"; kk "𝔔" ]) ]) in
  (try declare p.checker env_name env_ty with Class_error e -> raise (Err (Eval (Printf.sprintf "quote: ε⌜⌝ declaration: %s" e))));
  let at = ref 0 in
  while !at < Array.length p.statements && (let _, _, t = p.statements.(!at) in t) do incr at done;
  let at = !at in
  let decl_st = Decl (env_name, env_ty) and def_st = Def (env_name, [], tab) in
  let ins arr x = Array.concat [ Array.sub arr 0 at; [| x |]; Array.sub arr at (Array.length arr - at) ] in
  p.statements <- ins (ins p.statements (quote_f, def_st, false)) (quote_f, decl_st, false);
  p.resolved <- ins (ins p.resolved (Some def_st)) (Some decl_st)

(* check the program: class errors are collected in `errors`; the statements that mention a relation on ℝ[i] or a free parameter are then
   written as codes (quote.ml) *)
let check (p : program) : unit =
  p.statements <- Array.of_list (List.filter (fun (f, _, _) -> f <> quote_f && f <> embed_f) (Array.to_list p.statements));
  let c = p.checker in
  free_of c p.statements;
  let out = ref [] in
  let errors = ref [] in
  Array.iter
    (fun ((file, st, trusted) as x) ->
       let r =
         match (try Ok (check_statement c st trusted) with Class_error e -> Error e) with
         | Ok (Some nw) -> Some nw
         | Ok None -> Some st
         | Error e ->
           let what = match st with Def (n, _, _) -> n | Decl (n, _) -> n | _ -> pp_statement st in
           errors := (file, what, e) :: !errors;
           None
       in
       (* the symbols of its embedded declarations are declared in front of it *)
       List.iter
         (fun (n, d) -> List.iter (fun s -> out := ((embed_f, s, false), Some s) :: !out) [ Decl (n, d); Def (n, [], App (var "sym", [ Str (base_name n) ])) ])
         (List.rev c.embedded);
       c.embedded <- [];
       out := (x, r) :: !out)
    p.statements;
  let all = Array.of_list (List.rev !out) in
  p.statements <- Array.map fst all;
  let resolved = Array.map snd all in
  (* the free parameters in declaration order *)
  let at = Hashtbl.create 16 in
  Array.iteri (fun i (_, s, _) -> match s with Decl (n, _) when is_free c n && not (Hashtbl.mem at n) -> Hashtbl.replace at n i | _ -> ()) p.statements;
  let key (n, _) = match Hashtbl.find_opt at n with Some i -> i | None -> max_int in
  c.free <- List.stable_sort (fun a b -> compare (key a) (key b)) c.free;
  let defs_for_taint = ref [] in
  Array.iteri
    (fun i (_, _, t) -> match resolved.(i) with Some (Def (n, ps, b)) when not t -> defs_for_taint := (n, ps, b) :: !defs_for_taint | _ -> ())
    p.statements;
  settle_taint p.checker (List.rev !defs_for_taint);
  p.resolved <- resolved;
  p.errors <- List.rev !errors;
  ground_main p;
  if p.errors = [] then begin
    codes_of p;
    if Array.exists (function Some (Def (_, _, b)) -> has_quote b | _ -> false) p.resolved then quote_program p;
    (* the definitions of the program, in de Bruijn form (those of the embedded prelude are erased when they are first needed) *)
    Hashtbl.reset p.defined;
    let ud = ref [] in
    Array.iteri
      (fun i r ->
         match r with
         | Some (Def (n, ps, b)) ->
           Hashtbl.replace p.defined n ();
           if i >= p.pre_count && not (is_free c n) then ud := erase_def n ps b :: !ud
         | _ -> ())
      p.resolved;
    p.user_defs <- List.rev !ud
  end

(* ------------------------------------------------------------ building *)
let user_statements (p : program) : stmt list =
  let out = ref [] in
  Array.iteri (fun i (_, _, t) -> if not t then match p.resolved.(i) with Some s -> out := s :: !out | None -> ()) p.statements;
  List.rev !out

let spec_text (p : program) : string = String.concat "" (List.map (fun s -> pp_statement s ^ "\n") (user_statements p))
let bin_text (p : program) : string = spec_statements_to_bin_text (user_statements p) p.doc1 true
let local_table (p : program) : string = doc1_render p.doc1 [ "program-local symbols (same format as doc 1)" ]

(* the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x) *)
let hum_name (p : program) (spec : string) : string = c_hum_name p.checker spec

(* build the evaluator: the definitions of the embedded prelude are compiled when they are first needed *)
let build_machine (p : program) : unit =
  let defs = ref [] in
  for i = 0 to p.pre_count - 1 do
    match p.resolved.(i) with Some (Def (n, ps, b)) -> defs := (n, STerm (ps, b)) :: !defs | _ -> ()
  done;
  List.iter (fun (n, c) -> defs := (n, SCore c) :: !defs) p.user_defs;
  let extra =
    List.map
      (fun (n, _) ->
         let h = hum_name p n in
         let msg =
           Printf.sprintf
             "%s is a free parameter, so it has no value; use it in a statement — a relation such as %s == 1 — which is simplified, not evaluated"
             h h
         in
         (n, mk (Fail (Demand msg))))
      p.checker.free
  in
  (* the placeholders of the program: every (unknown "x") is a global of its own (erase), whose value is the error  x unknown *)
  let placeholders =
    Hashtbl.fold
      (fun n _ acc -> List.map (fun l -> (unknown_g ^ l, mk (Fail (Placeholder (l ^ " unknown"))))) (List.sort_uniq compare [ n; hum_name p n; base_name n ]) @ acc)
      p.checker.program []
  in
  p.machine <- Some (Core.build (List.rev !defs) (extra @ placeholders))

(* the globals that some definition of the program uses and nothing defines (checked programs only) *)
let missing (p : program) : string list =
  if p.errors <> [] then []
  else begin
    let defined n = Hashtbl.mem p.defined n || List.exists (fun (u, _) -> u = n) p.checker.free in
    let out = ref SS.empty in
    List.iter
      (fun (_, c) ->
         (* iterative over the spine of applications to keep the native stack shallow for long numerals *)
         let stack = ref [ c ] in
         while !stack <> [] do
           let c = List.hd !stack in
           stack := List.tl !stack;
           match c with
           | CG g -> if not (defined g || starts_with g unknown_g) then out := SS.add g !out
           | CL b -> stack := b :: !stack
           | CA (f, x) -> stack := f :: x :: !stack
           | CV _ -> ()
         done)
      p.user_defs;
    SS.elements !out
  end

let machine (p : program) : machine = match p.machine with Some m -> m | None -> failwith "the program is not built"
let val_ (p : program) (n : string) : v = Core.global (machine p) n

(* load the prelude and the files and check them *)
let load_program (files : source_file list) (trusted_paths : string list) (with_prelude : bool) : program =
  let p = new_program () in
  if with_prelude then begin
    List.iter (fun (path, text) -> add_file p { path; text } true) Data_gen.lib_files;
    p.pre_count <- Array.length p.statements
  end;
  List.iter (fun f -> add_file p f (List.mem f.path trusted_paths)) files;
  check p;
  p
