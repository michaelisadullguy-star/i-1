(* types.ml -- the class checker of i-1 (port of rustimo/src/types.rs).
   Rules (all enforced here)
     * every symbol must be DECLARED  (name ∶ class)  before it is defined or used;
     * classes are terms: atoms (ℕ ℤ ℚ ℝ ℤ[i] ℚ[i] ℝ[i] 𝔹 𝕮 𝕊 𝔻 …) and constructors (→ A B) (𝔏 A) (𝔖 A) (𝔗 A) (𝔄 A) (𝔓 A B);
     * a symbol may carry several declarations (overloads = an intersection of classes);
     * facts (⊆ A B) subclass, (≣ A B) class equation, (↪ f) f is a canonical (widening) coercion;
     * lambda binders must be annotated; definition parameters take their classes from the declaration;
     * numerals get the smallest class containing their value;
     * 'trusted' files (the prelude) have their signatures recorded but their bodies are NOT checked.
   Declarations of a program (docs/predicates.md §2; the rules are those of pymo/imotypes.py): every declaration has a definition;
   x ≔ (sym "x")  makes x a FREE PARAMETER,  x ≔ (unknown "x")  a placeholder; an embedded declaration and an ascribed name
   ((sym "x") in D) build the symbol σ(x, D), written x‹D›; the errors are  name mismatch  and  name occupied.
   A class error is raised as Class_error (the host's own exceptions are Base.Err): the program is checked statement by statement and
   every error is collected. *)
open Base
open Syntax

exception Class_error of string

let cerr s = raise (Class_error s)

module SS = Set.Make (String)

let arrow = "→"
let rel_r = [ "≐ᴿ"; "≠ᴿ"; "≺ᴿ"; "⩽ᴿ"; "≻ᴿ"; "⩾ᴿ" ]
let conn_o = [ ("∧Ω", "∧"); ("∨Ω", "∨"); ("¬Ω", "¬"); ("⇒Ω", "⇒"); ("⇔Ω", "⇔") ]
let is_conn_o n = List.mem_assoc n conn_o

(* definition sets (lib/sets.imo): a set term is a code, simplified as a statement is *)
let sets = [ "setb"; "enum"; "enumᴿ"; "∈ᶜ"; "∪ᶜ"; "∩ᶜ"; "∖ᶜ"; "∁ᶜ" ]
let enums = [ "enum"; "enumᴿ" ]
let set_of d = K ("Cls", [ d ])
let coercion_cost name = if name = "decide" then 2 else 1

(* the domains of free parameters: the first number class (in this order) that contains the declared class *)
let domains = [ ("ℕ", 6); ("ℤ", 5); ("ℚ", 3); ("ℤ[i]", 4); ("ℚ[i]", 2); ("ℝ", 1); ("ℝ[i]", 0) ]
let prop_ty = kk "Ω"
let bool_ty = kk "𝔹"
let num_ty = kk "ℚ[i]"

type mode = Pos | Neg | Eq

let flip = function Pos -> Neg | Neg -> Pos | Eq -> Eq

(* class variable -> class, small and persistent *)
type subst = (string * ty) list

let subst_get (s : subst) n = List.assoc_opt n s
let subst_insert (s : subst) n t : subst = if List.mem_assoc n s then List.map (fun (m, u) -> if m = n then (m, t) else (m, u)) s else s @ [ (n, t) ]

let chain (t : ty) : ty list * ty =
  let rec go acc = function K (n, [ a; b ]) when n = arrow -> go (a :: acc) b | cur -> (List.rev acc, cur) in
  go [] t

let mk_chain (ps : ty list) (r : ty) : ty = List.fold_right (fun p out -> K (arrow, [ p; out ])) ps r

(* the same class, where the flexible class ⊥ equals anything *)
let rec flex_eq (x : ty) (y : ty) : bool =
  if x = y || x = F || y = F then true
  else match (x, y) with K (n, xs), K (m, ys) -> n = m && List.length xs = List.length ys && List.for_all2 flex_eq xs ys | _ -> false

let rec has_var = function V _ -> true | K (_, a) -> List.exists has_var a | F -> false

(* substitute class variables; with flex, the unbound ones become the flexible class ⊥ *)
let rec apply_subst (t : ty) (s : subst) (flex : bool) : ty =
  match t with
  | V n -> (match subst_get s n with Some r -> r | None -> if flex then F else t)
  | K (n, a) -> K (n, List.map (fun x -> apply_subst x s flex) a)
  | F -> F

let comma_sep xs = String.concat ", " xs
let semi_sep xs = String.concat "; " xs

let nth l i = List.nth l i

(* the smallest class containing the value of a numeral written in base i-1 *)
let num_class (text : string) : ty =
  let bits, k =
    match String.index_opt text '.' with
    | None -> (text, 0)
    | Some p -> (String.sub text 0 p ^ String.sub text (p + 1) (String.length text - p - 1), String.length text - p - 1)
  in
  let n = String.length bits in
  let digits = Array.init n (fun i -> if bits.[n - 1 - i] = '1' then 1 else 0) in
  let z = val_digits digits in
  (* den = b^k, n = |den|^2 = 2^k *)
  let den = ref (Bigint.one, Bigint.zero) in
  for _ = 1 to k do den := (Bigint.neg (Bigint.add (fst !den) (snd !den)), Bigint.sub (fst !den) (snd !den)) done;
  let d0 = fst !den and d1 = snd !den in
  let nn = Bigint.add (Bigint.mul d0 d0) (Bigint.mul d1 d1) in
  let re_num = Bigint.add (Bigint.mul (fst z) d0) (Bigint.mul (snd z) d1) in
  let im_num = Bigint.sub (Bigint.mul (snd z) d0) (Bigint.mul (fst z) d1) in
  let divisible x = Bigint.is_zero (snd (Bigint.divrem x nn)) in
  if Bigint.is_zero im_num then (if divisible re_num then (if not (Bigint.is_neg re_num) then kk "ℕ" else kk "ℤ") else kk "ℚ")
  else if divisible re_num && divisible im_num then kk "ℤ[i]"
  else kk "ℚ[i]"

(* ---------------------------------------------------------------- the checker *)
type checker = {
  classes : (string, int) Hashtbl.t; (* name -> arity *)
  formers : (string, unit) Hashtbl.t; (* symbols whose declared result is 𝒮 *)
  sigs : (string, ty list) Hashtbl.t; (* value symbol -> classes *)
  mutable facts : (ty * ty) list; (* (sub, super) *)
  mutable fact_idx : (ty, ty list) Hashtbl.t; (* normalised sub -> its supers, in order *)
  eqs : (string, ty) Hashtbl.t; (* atom -> class *)
  mutable coercions : string list;
  cov : (string, unit) Hashtbl.t; (* the covariant class constructors *)
  defined : (string, unit) Hashtbl.t;
  overloads : (string, string list) Hashtbl.t; (* human symbol -> spec symbols *)
  mutable free : (string * int option) list; (* free parameter -> its domain code (0 ℂ … 6 ℕ), in declaration order *)
  program : (string, ty * int) Hashtbl.t; (* name the program defines -> (its declared class, the number of its definitions) *)
  undefined : (string, unit) Hashtbl.t; (* names the program declares and nothing defines: an error *)
  mutable embedded : (string * ty) list; (* the symbols x‹D› built while the current statement is checked, the last first *)
  human : (string, string) Hashtbl.t; (* spec symbol -> its human name (reverse doc 2), set by the program *)
  raw_taint : (string, unit) Hashtbl.t; (* program symbols whose definitions mention a free parameter (estimated before checking) *)
  taint : (string, bool) Hashtbl.t; (* program symbol -> does its checked body need the value of a free parameter? *)
}

let new_checker () : checker =
  let classes = Hashtbl.create 1024 in
  Hashtbl.replace classes "→" 2;
  Hashtbl.replace classes "𝒦" 0;
  Hashtbl.replace classes "𝒮" 0;
  let cov = Hashtbl.create 16 in
  List.iter (fun s -> Hashtbl.replace cov s ()) [ "𝔏"; "𝔖"; "𝔗"; "𝔓" ];
  {
    classes; formers = Hashtbl.create 64; sigs = Hashtbl.create 16384; facts = []; fact_idx = Hashtbl.create 64; eqs = Hashtbl.create 16;
    coercions = []; cov; defined = Hashtbl.create 16384; overloads = Hashtbl.create 256; free = []; program = Hashtbl.create 64;
    undefined = Hashtbl.create 16; embedded = []; human = Hashtbl.create 1024;
    raw_taint = Hashtbl.create 16; taint = Hashtbl.create 64;
  }

let copy_checker (c : checker) : checker =
  {
    classes = Hashtbl.copy c.classes; formers = Hashtbl.copy c.formers; sigs = Hashtbl.copy c.sigs; facts = c.facts;
    fact_idx = Hashtbl.copy c.fact_idx; eqs = Hashtbl.copy c.eqs; coercions = c.coercions; cov = Hashtbl.copy c.cov;
    defined = Hashtbl.copy c.defined; overloads = Hashtbl.copy c.overloads; free = c.free;
    program = Hashtbl.copy c.program; undefined = Hashtbl.copy c.undefined; embedded = c.embedded; human = c.human; raw_taint = Hashtbl.copy c.raw_taint; taint = Hashtbl.copy c.taint;
  }

(* ------------------------------------------------------------ class terms *)
let rec term_to_type (t : term) : ty =
  match t with
  | Var n -> if is_class_var n then V n else kk n
  | App (Var n, args) -> K (n, List.map term_to_type args)
  | _ -> cerr ("not a class expression: " ^ repr_term t)

(* ------------------------------------------------------------ classes *)
let rec norm (c : checker) (t : ty) : ty =
  match t with
  | K (n, []) -> (match Hashtbl.find_opt c.eqs n with Some e -> norm c e | None -> t)
  | K (n, a) -> K (n, List.map (norm c) a)
  | _ -> t

let rec wf (c : checker) (t : ty) : unit =
  match t with
  | V _ | F -> ()
  | K (name, args) -> (
      match Hashtbl.find_opt c.classes name with
      | None -> cerr ("undeclared class " ^ name)
      | Some k ->
        if k <> List.length args then cerr (Printf.sprintf "class %s takes %d argument(s), got %d" name k (List.length args))
        else List.iter (wf c) args)

let leq (c : checker) (a : ty) (b : ty) : bool =
  let seen = ref [] in
  let rec leq_s a0 b0 =
    let a = norm c a0 and b = norm c b0 in
    if a = b || a = F then true
    else begin
      let s =
        match (a, b) with
        | K (n, xs), K (m, ys) when n = m && xs <> [] && List.length xs = List.length ys ->
          if n = arrow then leq_s (nth ys 0) (nth xs 0) && leq_s (nth xs 1) (nth ys 1)
          else if Hashtbl.mem c.cov n then List.for_all2 leq_s xs ys
          else flex_eq a b
        | _ -> false
      in
      if s then true
      else
        match Hashtbl.find_opt c.fact_idx a with
        | None -> false
        | Some supers ->
          List.exists
            (fun y ->
               let key = (a, y) in
               if List.mem key !seen then false
               else begin
                 seen := key :: !seen;
                 let r = leq_s y b in
                 seen := List.tl !seen;
                 r
               end)
            supers
    end
  in
  leq_s a b

(* a and every class that contains it, by the declared subclass facts *)
let ups (c : checker) (a : ty) : ty list =
  let todo = ref [ norm c a ] and out = ref [] in
  while !todo <> [] do
    let x = List.hd !todo in
    todo := List.tl !todo;
    if not (List.mem x !out) then begin
      (match Hashtbl.find_opt c.fact_idx x with Some supers -> List.iter (fun y -> todo := norm c y :: !todo) supers | None -> ());
      out := !out @ [ x ]
    end
  done;
  !out

(* the least class containing both a and b (e.g. ℤ[i] and ℚ give ℚ[i]); None if there is none or it is not unique *)
let rec join (c : checker) (a0 : ty) (b0 : ty) : ty option =
  let a = norm c a0 and b = norm c b0 in
  let covcase =
    match (a, b) with
    | K (n, xs), K (m, ys) when n = m && Hashtbl.mem c.cov n && xs <> [] && List.length xs = List.length ys ->
      let js = List.map2 (fun x y -> if leq c y x then Some x else if leq c x y then Some y else join c x y) xs ys in
      if List.for_all (fun j -> j <> None) js then Some (Some (K (n, List.map Option.get js))) else Some None
    | _ -> None
  in
  match covcase with
  | Some r -> r
  | None -> (
      let ub = ups c b in
      let common = List.filter (fun x -> List.mem x ub) (ups c a) in
      let least = List.filter (fun x -> not (List.exists (fun d -> d <> x && leq c d x) common)) common in
      match least with [ x ] -> Some x | _ -> None)

(* ------------------------------------------------------------ matching a pattern against an actual class *)
let rec first_some f = function [] -> None | x :: r -> (match f x with Some y -> Some y | None -> first_some f r)

let rec do_match (c : checker) (p0 : ty) (a0 : ty) (s : subst) (mode : mode) : subst option =
  let p = norm c p0 and a = norm c a0 in
  match p with
  | V pn -> (
      match subst_get s pn with
      | Some b ->
        if a = F then Some s
        else if b = F then Some (subst_insert s pn a)
        else if mode = Eq then (if flex_eq b a then Some s else None)
        else if leq c a b then Some s
        else if leq c b a then Some (if mode = Pos then subst_insert s pn a else s)
        else if mode = Pos then (match join c a b with Some j -> Some (subst_insert s pn j) | None -> None)
        else None
      | None -> Some (subst_insert s pn a))
  | _ ->
    if not (has_var p) then begin
      if a = F then Some s
      else begin
        let ok = match mode with Pos -> leq c a p | Neg -> leq c p a | Eq -> flex_eq p a in
        if ok then Some s else None
      end
    end
    else if a = F then Some s
    else begin
      let structural =
        match (p, a) with
        | K (pn, pas), K (an, aas) when pn = an && List.length pas = List.length aas ->
          let cur = ref (Some s) in
          (try
             List.iteri
               (fun i (pp, aa) ->
                  let m = if pn = arrow then (if i = 0 then flip mode else mode) else if Hashtbl.mem c.cov pn then mode else Eq in
                  cur := (match !cur with Some cs -> do_match c pp aa cs m | None -> None);
                  if !cur = None then raise Exit)
               (List.combine pas aas)
           with Exit -> ());
          !cur
        | _ -> None
      in
      match structural with
      | Some _ -> structural
      | None ->
        if mode = Pos then (match Hashtbl.find_opt c.fact_idx a with Some supers -> first_some (fun y -> do_match c p y s mode) supers | None -> None)
        else None
    end

(* the domain code of a free parameter of class t: the first number class, in the order ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i], that contains t *)
let domain (c : checker) (t0 : ty) : int option =
  let t = norm c t0 in
  match t with
  | K _ when not (has_var t) ->
    (match List.find_opt (fun (name, _) -> Hashtbl.mem c.classes name && leq c t (kk name)) domains with Some (_, k) -> Some k | None -> None)
  | _ -> None

(* ------------------------------------------------------------ free parameters *)
(* the symbol of the name x that a set-builder { x in D | φ } binds *)
let binder_name (x : string) (d : ty) : string = x ^ "‹∈" ^ show_type d ^ "›"
let is_binder (n : string) : bool = ends_with n "›" && find_sub n "‹∈" <> None

(* the name x of a symbol x‹D› or x‹∈D› (any other name is its own) *)
let base_name (n : string) : string =
  if ends_with n "›" then (match find_sub n "‹" with Some k when k > 0 -> String.sub n 0 k | _ -> n) else n

(* the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x) *)
let c_hum_name (c : checker) (n : string) : string = match Hashtbl.find_opt c.human n with Some h -> h | None -> base_name n

(* the class of the elements of a set class (Cls D); None for any other class *)
let set_elem (c : checker) (t : ty) : ty option = match norm c t with K ("Cls", [ d ]) -> Some d | _ -> None

let free_over = "a free parameter ranges over"

let check_domain (c : checker) (t : ty) (what : string) : int =
  match domain c t with
  | Some k -> k
  | None ->
    cerr
      (what ^ " a number class (a class below ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] — human \\NN \\ZZ \\QQ \\Z \\Q \\RR \\CC), not over "
       ^ show_type t)

let is_free (c : checker) (n : string) : bool = List.mem_assoc n c.free

(* is the string the name of the declared symbol?  (its spec or its human name; x for x‹D›) *)
let names_it (c : checker) (name : string) (literal : string) : bool = List.mem literal [ name; c_hum_name c name; base_name name ]

let mismatch (c : checker) (name : string) (f : string) : 'a =
  cerr (Printf.sprintf "name mismatch: %s takes the literal of the name that is declared:  %s \"%s\"" f f (c_hum_name c (base_name name)))

let sigs_of (c : checker) (cn : string) : ty list = match Hashtbl.find_opt c.sigs cn with Some v -> v | None -> []

(* is there a registered embedding of the class a in the class b — a chain of subclass facts, or one canonical coercion that loses nothing
   (ℚ → ℝ) between two such chains? *)
let embeds (c : checker) (a : ty) (b : ty) : bool =
  leq c a b
  || List.exists
       (fun f ->
          coercion_cost f = 1 && List.exists (fun e -> match chain e with [ p ], r -> leq c a p && leq c r b | _ -> false) (sigs_of c f))
       c.coercions

(* the symbol σ(name, d) of an embedded declaration or an ascribed name: its spec name (x, or x‹D›); for the name that a set-builder binds
   (binder) x‹∈D›, which is never a free parameter *)
let symbol ?(binder = false) (c : checker) (name : string) (d : ty) : string =
  wf c d;
  let k = check_domain c d free_over in
  let same t = leq c t d && leq c d t in
  let shared () =
    (* one symbol for each name and class *)
    match
      List.find_opt
        (fun (n, _) -> (not (Hashtbl.mem c.program n)) && base_name n = name && is_binder n = binder && (match sigs_of c n with t :: _ -> same t | [] -> false))
        c.free
    with
    | Some (n, _) -> n
    | None ->
      let n = if binder then binder_name name d else name ^ "‹" ^ show_type d ^ "›" in
      c.free <- c.free @ [ (n, Some k) ];
      Hashtbl.replace c.sigs n [ d ];
      c.embedded <- (n, d) :: c.embedded;
      n
  in
  match Hashtbl.find_opt c.program name with
  | Some (t, _) ->
    if is_free c name && same t && not binder then name (* the registered parameter itself *)
    else if not (embeds c d t) then
      cerr
        (Printf.sprintf "name occupied: %s is %s in %s, which does not contain %s" name
           (if is_free c name then "a free parameter" else "defined")
           (show_type t) (show_type d))
    else shared ()
  | None -> shared ()

let rec map_seq f = function [] -> [] | x :: r -> let y = f x in y :: map_seq f r

(* the raw term t with its symbols built, before any class is inferred: an ascribed name ((sym "x") in D) becomes the symbol σ(x, D), and the
   names of an embedded declaration are replaced by their symbols in its statement — Embed ([], φ) remains, so that synth can check that φ is
   one.  env: name -> the symbol it stands for, or None where a λ or a parameter binds it *)
let rec elaborate (c : checker) (env : (string * string option) list) (t : term) : term =
  match t with
  | Var n -> (match List.assoc_opt n env with Some (Some s) -> var s | _ -> t)
  | App (f, args) ->
    let f = elaborate c env f in
    App (f, map_seq (elaborate c env) args)
  | Lam (ps, b) -> Lam (ps, elaborate c (List.map (fun (n, _) -> (n, None)) ps @ env) b)
  | Embed (names, b) ->
    let binder = match (names, b) with [ (n, _) ], App (Var ("setb" | "hum:setb"), Var x :: _) -> x = n | _ -> false in
    let m =
      List.fold_left
        (fun m (n, d) ->
           if List.mem_assoc n m then cerr (Printf.sprintf "name occupied: the embedded declaration names %s twice" n);
           (n, Some (symbol ~binder c n d)) :: m)
        [] names
    in
    Embed ([], elaborate c (m @ env) b)
  | Asc (e, d) -> (
      match applied_to e "sym" with
      | Some a when (not (List.mem_assoc "sym" env)) && norm c d <> kk "Param" -> (
          match str_literal a with
          | None -> cerr "name mismatch: the name of a symbol is written as a string literal:  (sym \"x\") in <class>"
          | Some n -> var (symbol c n d))
      | _ -> Asc (elaborate c env e, d))
  | _ -> t

(* every use of `unknown` in the definition of `name` names it by its literal *)
let rec placeholders (c : checker) (name : string) (t : term) : unit =
  match applied_to t "unknown" with
  | Some a -> (match str_literal a with Some l when names_it c name l -> () | _ -> mismatch c name "unknown")
  | None -> (
      match t with
      | Var "unknown" -> mismatch c name "unknown"
      | App (f, args) -> placeholders c name f; List.iter (placeholders c name) args
      | Lam (_, b) | Quote (b, _) -> placeholders c name b
      | _ -> ())

(* is `name` a free parameter, or a program symbol whose value needs the value of one? *)
let needs_free (c : checker) (name : string) : bool =
  if is_free c name then true
  else match Hashtbl.find_opt c.taint name with Some b -> b | None -> Hashtbl.mem c.raw_taint name

(* does the (checked) term t mention a free parameter (or a symbol that needs one) — outside quoted statements? *)
let rec mentions (c : checker) (t : term) (bound : SS.t) : bool =
  match t with
  | Var n -> (not (SS.mem n bound)) && needs_free c n
  | App (f, args) -> mentions c f bound || List.exists (fun a -> mentions c a bound) args
  | Lam (ps, b) -> mentions c b (List.fold_left (fun bd (n, _) -> SS.add n bd) bound ps)
  | _ -> false

let is_prop (c : checker) (t : ty) : bool = norm c t = prop_ty

(* ------------------------------------------------------------ declarations and facts *)
let declare (c : checker) (name : string) (t : ty) : unit =
  let ps, r = chain t in
  if r = kk "𝒦" then begin
    if List.exists (fun p -> p <> kk "𝒦") ps then cerr (name ^ ": a class constructor takes classes only");
    Hashtbl.replace c.classes name (List.length ps)
  end
  else if r = kk "𝒮" then Hashtbl.replace c.formers name ()
  else begin
    wf c t;
    let old = try Hashtbl.find c.sigs name with Not_found -> [] in
    Hashtbl.replace c.sigs name (if List.mem t old then old else old @ [ t ])
  end

let reindex (c : checker) : unit =
  let idx = Hashtbl.create 64 in
  List.iter
    (fun (x, y) ->
       let k = norm c x in
       let l = try Hashtbl.find idx k with Not_found -> [] in
       Hashtbl.replace idx k (l @ [ y ]))
    c.facts;
  c.fact_idx <- idx

(* a declared statement: raises Class_error for class errors, Base.Err for the exceptions of the host *)
let fact (c : checker) (term : term) : unit =
  match term with
  | App (Var h, args) when Hashtbl.mem c.formers h -> (
      let arg i = match List.nth_opt args i with Some a -> a | None -> raise (Err (Parse "Prelude.!!: index too large")) in
      match h with
      | "⊆" | "≣" ->
        let a0 = arg 0 in
        let b0 = arg 1 in
        let a = term_to_type a0 in
        let b = term_to_type b0 in
        wf c a;
        wf c b;
        if h = "⊆" then begin
          c.facts <- c.facts @ [ (a, b) ];
          reindex c
        end
        else begin
          match a with
          | K (n, []) ->
            Hashtbl.replace c.eqs n b;
            reindex c
          | _ -> parse_err "class equation: left side must be an atomic class"
        end
      | "↗" -> (
          match args with
          | Var n :: _ ->
            if (match Hashtbl.find_opt c.classes n with Some k -> k | None -> 0) >= 1 then Hashtbl.replace c.cov n ()
            else cerr (Printf.sprintf "covariant: %s is not a class constructor" n)
          | _ -> cerr "covariant:  is not a class constructor")
      | "↪" -> (
          match args with
          | Var f :: _ -> if Hashtbl.mem c.sigs f then c.coercions <- c.coercions @ [ f ] else cerr (Printf.sprintf "coercion %s is not declared" f)
          | _ -> cerr "coercion  is not declared")
      | _ -> cerr ("unknown statement " ^ h))
  | _ -> cerr ("not a declared statement: " ^ repr_term term)

(* ------------------------------------------------------------ terms *)
(* candidate (symbol, class) pairs for a head symbol *)
let entries_for (c : checker) (hd : string) : (string * ty) list =
  let names = match Hashtbl.find_opt c.overloads hd with Some l -> l | None -> [ hd ] in
  List.concat_map
    (fun n ->
       match Hashtbl.find_opt c.sigs n with
       | None -> cerr ("undeclared symbol " ^ n)
       | Some es -> List.map (fun e -> (n, e)) es)
    names

let best_coercion (c : checker) (p : ty) (a_ty : ty) (s : subst) : (string * subst) option =
  let best = ref None in
  List.iter
    (fun cn ->
       List.iter
         (fun ce ->
            let cps, cr = chain ce in
            match cps with
            | [ cp ] when leq c a_ty cp -> (
                match do_match c p (apply_subst cr [] false) s Pos with
                | Some s1 ->
                  best :=
                    (match !best with
                     | None -> Some (cn, cr, s1)
                     | Some ((_, bcr, _) as b) -> if leq c cr bcr then Some (cn, cr, s1) else Some b)
                | None -> ())
            | _ -> ())
         (sigs_of c cn))
    c.coercions;
  match !best with Some (cn, _, s1) -> Some (cn, s1) | None -> None

(* apply a class `entry` to args [(class, term)].  -> (result class, new args, cost) or None *)
let try_apply (c : checker) (entry : ty) (args : (ty * term) list) : (ty * term list * int) option =
  let t = ref entry and s = ref [] and cost = ref 0 and nw = ref [] in
  try
    List.iter
      (fun (a_ty, term) ->
         match norm c !t with
         | K (n, [ p; r ]) when n = arrow ->
           (match do_match c p a_ty !s Pos with
            | Some s2 ->
              s := s2;
              nw := term :: !nw
            | None -> (
                match best_coercion c p a_ty !s with
                | None -> raise Exit
                | Some (cname, s1) ->
                  s := s1;
                  cost := !cost + coercion_cost cname;
                  nw := App (var cname, [ term ]) :: !nw));
           t := r
         | _ -> raise Exit)
      args;
    Some (apply_subst !t !s true, List.rev !nw, !cost)
  with Exit -> None

let resolve_app (c : checker) (hd : string) (args : (ty * term) list) (label : string) : string * ty * term list =
  let ents = entries_for c hd in
  let cands = List.filter_map (fun (name, entry) -> match try_apply c entry args with Some r -> Some (name, entry, r) | None -> None) ents in
  if cands = [] then
    cerr
      (Printf.sprintf "no declaration of %s accepts (%s);  candidates: %s" label
         (comma_sep (List.map (fun (t, _) -> show_type t) args))
         (comma_sep (List.map (fun (n, e) -> n ^ " ∶ " ^ show_type e) ents)));
  let mn = List.fold_left (fun m (_, _, (_, _, cost)) -> min m cost) max_int cands in
  let cands2 = List.filter (fun (_, _, (_, _, cost)) -> cost = mn) cands in
  let more_specific (_, x1, _) (_, y1, _) =
    let p1, _ = chain x1 and p2, _ = chain y1 in
    let n = min (List.length args) (min (List.length p1) (List.length p2)) in
    List.for_all2 (fun a b -> leq c a b) (take n p1) (take n p2)
  in
  let best = List.filter (fun x -> List.for_all (fun y -> more_specific x y) cands2) cands2 in
  let pool = if best = [] then cands2 else best in
  if List.length best <> 1 then begin
    let sigs = ref [] in
    List.iter (fun (n, _, (rt, _, _)) -> let s = (n, rt) in if not (List.mem s !sigs) then sigs := !sigs @ [ s ]) pool;
    if List.length !sigs <> 1 then
      cerr (Printf.sprintf "ambiguous use of %s: %s" label (semi_sep (List.map (fun (n, e, _) -> n ^ " ∶ " ^ show_type e) cands2)))
  end;
  let name, _, (rt, nw, _) = List.hd pool in
  (name, rt, nw)

(* the checked application (name new…) of class rt that is not a set — marked as a quoted statement (class Ω) when it is one *)
let relation (c : checker) (loc : loc) (name : string) (rt : ty) (nw : term list) : ty * term =
  let app_t = App (var name, nw) in
  let bound = SS.of_list (loc_names loc) in
  let r = norm c rt in
  if List.mem name rel_r && List.length nw = 2 then (prop_ty, Quote (app_t, loc))
  else if is_conn_o name && is_prop c rt then (prop_ty, Quote (app_t, loc))
  else if (r = prop_ty || r = bool_ty) && List.exists (fun a -> mentions c a bound) nw then (prop_ty, Quote (app_t, loc))
  else (rt, app_t)

(* the symbol of an enumeration of elements of class d: elements of ℝ and ℝ[i] are compared by ≐ᴿ *)
let enum_name (c : checker) (d : ty option) : string = match d with Some d when d <> F && not (leq c d num_ty) -> "enumᴿ" | _ -> "enum"

(* the checked application of any symbol: a set is its code, simplified as a statement is *)
let statement_of (c : checker) (loc : loc) (name : string) (rt : ty) (nw : term list) : ty * term =
  let el = set_elem c rt in
  let name = if List.mem name enums then enum_name c el else name in
  if List.mem name sets || (el <> None && Hashtbl.mem c.program name) then begin
    if name = "setb" && not (match nw with Var x :: _ -> is_free c x && not (loc_member loc x) | _ -> false) then
      cerr "the first part of a set-builder is a symbol:  { x in <Class> | statement }";
    (match el with Some d when d <> F -> ignore (check_domain c d "a set has its elements in") | _ -> ());
    (rt, Quote (App (var name, nw), loc))
  end
  else relation c loc name rt nw

let rec synth (c : checker) (loc : loc) (t : term) : ty * term =
  match t with
  | Num s -> (num_class s, t)
  | Chr _ -> (kk "𝕮", t)
  | Str _ -> (kk "𝕊", t)
  | Var n -> (
      match loc_lookup loc n with
      | Some ty -> (ty, t)
      | None ->
        let ents = entries_for c n in
        (match ents with
         | [ (name, e) ] -> (apply_subst e [] true, var name)
         | _ -> cerr (Printf.sprintf "%s is overloaded (%d declarations): use it applied to arguments" n (List.length ents))))
  | Asc (e, ty) -> (
      wf c ty;
      let got, term = synth c loc e in
      match fit c term got ty with
      | Some fixed -> (ty, fixed)
      | None -> cerr (Printf.sprintf "ascription: a term of class %s is not in %s" (show_type got) (show_type ty)))
  | Lam (ps, body) ->
    let loc2 = ref loc and ptys = ref [] in
    List.iter
      (fun (n, mty) ->
         match mty with
         | None -> cerr (Printf.sprintf "binder %s has no class: write (%s ∶ class ↦ …)" n n)
         | Some ty ->
           wf c ty;
           loc2 := loc_insert !loc2 n ty;
           ptys := !ptys @ [ ty ])
      ps;
    let rt, body2 = synth c !loc2 body in
    (mk_chain !ptys rt, Lam (ps, body2))
  | Quote _ -> (prop_ty, t)
  | Embed (_, e) ->
    (* what elaborate leaves of [{…}] φ *)
    let k, body = synth c loc e in
    if not (List.mem (norm c k) [ prop_ty; bool_ty ] || set_elem c k <> None) then
      cerr ("an embedded declaration stands in front of a statement or a set, not of a term of class " ^ show_type k);
    (k, body)
  | App (f, as_) -> (
      let set = match f with Var h when (h = "hum:enum" || List.mem h enums) && not (loc_member loc h) -> enumeration c loc as_ | _ -> None in
      match set with
      | Some r -> r
      | None -> application c loc t f as_)

and application (c : checker) (loc : loc) (t : term) (f : term) (as_ : term list) : ty * term =
      let args = map_seq (fun a -> synth c loc a) as_ in
      match f with
      | Var h when not (loc_member loc h) -> (
          let resolve args = try Ok (resolve_app c h args h) with Class_error e -> Error e in
          let r = match resolve args with
            | Error e -> (match join_sets c h args with None -> Error e | Some joined -> resolve joined)
            | ok -> ok in
          match r with
          | Ok (name, rt, nw) -> statement_of c loc name rt nw
          | Error e -> (
              match (h, args) with
              | ("setb" | "hum:setb"), [ _; (k, _) ] -> cerr ("the condition of a set is a statement, not a term of class " ^ show_type k)
              | _ -> (match join_list c loc t with None -> cerr e | Some j -> j)))
      | _ -> (
          let ft, fterm = synth c loc f in
          match try_apply c ft args with
          | None ->
            cerr (Printf.sprintf "cannot apply a function of class %s to (%s)" (show_type ft) (comma_sep (List.map (fun (a, _) -> show_type a) args)))
          | Some (r, nw, _) -> (r, App (fterm, nw)))

(* one class D that all the parts (class of its elements, class, term) of a set term fit, and the terms made to fit; None when there is none.
   The candidates are the classes of the parts, in their order, and the least class that contains them all. *)
and common (c : checker) (els : (ty * ty * term) list) : (ty * term list) option =
  let ds = List.fold_left (fun ds (d, _, _) -> if d = F || List.mem d ds then ds else ds @ [ d ]) [] els in
  let whole = match ds with
    | [] -> []
    | d :: rest -> Option.to_list (List.fold_left (fun j x -> Option.bind j (fun j -> join c j x)) (Some d) rest) in
  first_some
    (fun d ->
       let fitted = List.map (fun (_, k, x) -> fit c x k (if set_elem c k <> None then set_of d else d)) els in
       if List.mem None fitted then None else Some (d, List.map Option.get fitted))
    (ds @ whole)

(* the arguments of an operation on sets (α ∈ S, S ∪ T, …) made to have one class of elements, those of a function with one declaration made to
   fit its classes; None when no argument is a set, or that is not possible *)
and join_sets (c : checker) (hd : string) (args : (ty * term) list) : (ty * term) list option =
  if not (List.exists (fun (k, _) -> set_elem c k <> None) args) then None
  else
    let ents = entries_for c hd in
    if List.exists (fun (n, _) -> List.mem n sets) ents then
      match common c (List.map (fun (k, x) -> ((match set_elem c k with Some d -> d | None -> norm c k), k, x)) args) with
      | None -> None
      | Some (d, nw) -> Some (List.map2 (fun (k, _) x -> ((if set_elem c k <> None then set_of d else d), x)) args nw)
    else
      match ents with
      | [ (_, e) ] ->
        let ps = take (List.length args) (fst (chain e)) in
        if List.length ps <> List.length args || List.exists has_var ps then None
        else
          let nw = List.map2 (fun p (k, x) -> (p, fit c x k p)) ps args in
          if List.exists (fun (_, x) -> x = None) nw then None else Some (List.map (fun (p, x) -> (p, Option.get x)) nw)
      | _ -> None

(* { a, b, … } whose elements meet in one class; None for a list that is not written out *)
and enumeration (c : checker) (loc : loc) (args : term list) : (ty * term) option =
  let rec collect acc = function
    | App (Var h, [ x; rest ]) when (h = "∷" || h = "hum:cons") && not (loc_member loc h) -> let el = synth c loc x in collect (el :: acc) rest
    | tl -> (List.rev acc, tl)
  in
  match args with
  | [ list ] -> (
      match collect [] list with
      | (_ :: _ as items), Var ("⊘" | "hum:nil") -> (
          match common c (List.map (fun (k, x) -> (norm c k, k, x)) items) with
          | None -> cerr ("the elements of a set have one class, not " ^ comma_sep (List.map (fun (k, _) -> show_type k) items))
          | Some (d, nw) -> Some (statement_of c loc "enum" (set_of d) [ List.fold_right (fun x l -> App (var "∷", [ x; l ])) nw (var "⊘") ]))
      | _ -> None)
  | _ -> None

(* a cons chain (a list literal) whose elements are truth values and statements is a list of statements: the truth values are made
   statements (prop); one whose elements are sets is a list of sets with one class of elements.  None when neither is the case. *)
and join_list (c : checker) (loc : loc) (t : term) : (ty * term) option =
  let items = ref [] and tl = ref t and go = ref true in
  while !go do
    match !tl with
    | App (Var h, [ x0; x1 ]) when (h = "∷" || h = "hum:cons") && not (loc_member loc h) ->
      items := x0 :: !items;
      tl := x1
    | _ -> go := false
  done;
  let items = List.rev !items in
  if items = [] || not (Hashtbl.mem c.sigs "∷") then None
  else begin
    let el = map_seq (fun x -> synth c loc x) items in
    let tc, tt = synth c loc !tl in
    let list_prop = K ("𝔏", [ prop_ty ]) in
    if tt = var "⊘" && List.for_all (fun (k, _) -> set_elem c k <> None) el then
      match common c (List.map (fun (k, x) -> (Option.get (set_elem c k), k, x)) el) with
      | None -> None
      | Some (d, nw) -> Some (K ("𝔏", [ set_of d ]), List.fold_right (fun x l -> App (var "∷", [ x; l ])) nw tt)
    else if (not (List.exists (fun (cl, _) -> is_prop c cl) el || norm c tc = list_prop)) || not (leq c tc list_prop) then None
    else begin
      (* build from the last element outwards *)
      let out = ref (Some tt) in
      List.iter
        (fun (cl, x) ->
           match !out with
           | None -> ()
           | Some o ->
             if is_prop c cl then out := Some (App (var "∷", [ x; o ]))
             else if leq c cl bool_ty then out := Some (App (var "∷", [ App (var "prop", [ x ]); o ]))
             else out := None)
        (List.rev el);
      match !out with Some o -> Some (list_prop, o) | None -> None
    end
  end

(* term (of class got) made to fit the class want: as it is, through one coercion, element by element for a list or pair literal, or — for a λ — by
   fitting its body.  None when it does not fit. *)
and fit (c : checker) (term : term) (got : ty) (want : ty) : term option =
  if leq c got want then Some term
  else begin
    let g = norm c got and w = norm c want in
    (* through one coercion *)
    let via = ref None in
    List.iter
      (fun cn ->
         List.iter
           (fun ce ->
              let cps, cr = chain ce in
              match cps with [ cp ] when leq c got cp && leq c cr want -> via := Some (App (var cn, [ term ])) | _ -> ())
           (sigs_of c cn))
      c.coercions;
    if !via <> None then !via
    else
    match (term, set_elem c g, set_elem c w) with
    | Quote (App (Var h, xs), l), Some ge, Some we when List.mem h sets && h <> "setb" ->
      (* {a, b, …} and the operations on sets: each element made to fit *)
      let is_enum = List.mem h enums in
      let cls d = if is_enum then K ("𝔏", [ d ]) else set_of d in
      let nw = List.map (fun x -> fit c x (cls ge) (cls we)) xs in
      if List.mem None nw then None else Some (Quote (App (var (if is_enum then enum_name c (Some we) else h), List.map Option.get nw), l))
    | _ ->
    if term = var "⊘" && (match w with K ("𝔏", _) -> true | _ -> false) then Some term
    else begin
      (* a list or pair literal, element by element *)
      let lit =
        match (term, g, w) with
        | App (Var h, [ a0; a1 ]), K (gn, gargs), K (wn, wargs) when gn = wn ->
          let r1 =
            if h = "∷" && gn = "𝔏" then (
              match fit c a0 (nth gargs 0) (nth wargs 0) with
              | Some h2 -> (match fit c a1 got want with Some t2 -> Some (App (var "∷", [ h2; t2 ])) | None -> None)
              | None -> None)
            else None
          in
          if r1 <> None then r1
          else if h = "⊗" && gn = "𝔓" then (
            match fit c a0 (nth gargs 0) (nth wargs 0) with
            | Some x -> (match fit c a1 (nth gargs 1) (nth wargs 1) with Some y -> Some (App (var "⊗", [ x; y ])) | None -> None)
            | None -> None)
          else None
        | _ -> None
      in
      if lit <> None then lit
      else
        match term with
        | Lam (ps, b) ->
          let n = List.length ps in
          let pg, rg = chain g and pw, rw = chain w in
          if List.length pg >= n && List.length pw >= n && List.for_all2 (fun x y -> leq c y x) (take n pg) (take n pw) then begin
            let rest_g = mk_chain (drop n pg) rg and rest_w = mk_chain (drop n pw) rw in
            match fit c b rest_g rest_w with Some nb -> Some (Lam (ps, nb)) | None -> None
          end
          else None
        | _ -> None
    end
  end

(* after checking: which program symbols need the value of a free parameter (the least fixed point over their checked bodies) *)
let settle_taint (c : checker) (defs : (string * string list * term) list) : unit =
  let defs = List.filter (fun (n, _, _) -> not (is_free c n)) defs in
  Hashtbl.reset c.taint;
  List.iter (fun (n, _, _) -> Hashtbl.replace c.taint n false) defs;
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun (n, ps, body) ->
         if not (match Hashtbl.find_opt c.taint n with Some b -> b | None -> false) then begin
           let bound = SS.of_list ps in
           if mentions c body bound then (Hashtbl.replace c.taint n true; changed := true)
         end)
      defs
  done

let check_entry (c : checker) (name : string) (params : string list) (body : term) (entry : ty) : term =
  let ps, r = chain entry in
  if List.length params > List.length ps then
    cerr (Printf.sprintf "%s has %d parameters but its class %s has only %d" name (List.length params) (show_type entry) (List.length ps));
  let loc = ref [] in
  List.iteri (fun i p -> loc := loc_insert !loc p (nth ps i)) params;
  let want = mk_chain (drop (List.length params) ps) r in
  let got, newbody = synth c !loc body in
  match fit c newbody got want with
  | None when norm c got = kk "Param" && domain c want <> None -> mismatch c name "sym"
  | None -> cerr (Printf.sprintf "%s: the body has class %s but %s was declared" name (show_type got) (show_type want))
  | Some fixed -> fixed

(* ------------------------------------------------------------ statements *)
(* check one statement; the checker keeps the effects it has before an error (as Python's checker does) and the resolved statement is
   returned (None: the statement is as it was written).  Class errors are raised as Class_error, exceptions of the host as Base.Err. *)
let check_statement (c : checker) (st : stmt) (trusted : bool) : stmt option =
  match st with
  | Decl (name, ty) ->
    declare c name ty;
    if (not trusted) && Hashtbl.mem c.undefined name then begin
      let h = c_hum_name c name in
      cerr
        (Printf.sprintf
           "%s is declared and never defined; every declaration needs a definition:  sym \"%s\"  makes it a free parameter, unknown \"%s\" a placeholder"
           name h h)
    end;
    (* (a second definition of a free parameter reports  name occupied) *)
    if (not trusted) && is_free c name && (match Hashtbl.find_opt c.program name with Some (_, k) -> k | None -> 1) <= 1 then begin
      if List.length (sigs_of c name) > 1 then cerr (name ^ " is a free parameter, and a free parameter has one class");
      let k = check_domain c ty free_over in
      c.free <- List.map (fun (n, d) -> if n = name then (n, Some k) else (n, d)) c.free
    end;
    None
  | Fact t -> fact c t; None
  | Def (name, params, body) ->
    if Hashtbl.mem c.defined name then
      cerr
        (if is_free c name then Printf.sprintf "name occupied: %s is a free parameter of the project, or already defined, and is defined again" name
         else Printf.sprintf "%s is defined twice" name);
    if not (Hashtbl.mem c.sigs name) then cerr (Printf.sprintf "%s is defined before it is declared:  write  %s ∶ <class>  first" name name);
    Hashtbl.replace c.defined name ();
    let sym_arg = if is_free c name then applied_to body "sym" else None in
    if trusted then None
    else if sym_arg <> None then begin
      (* x ≔ (sym "x"): x is bound to the symbol σ(x, its class) *)
      if params <> [] && List.assoc name c.free <> None then cerr (name ^ " is a free parameter, and a free parameter takes no parameters");
      match str_literal (Option.get sym_arg) with
      | Some l when names_it c name l -> Some (Def (name, [], App (var "sym", [ Str l ])))
      | _ -> mismatch c name "sym"
    end
    else begin
      let body = elaborate c (List.map (fun p -> (p, None)) params) body in
      let entries = sigs_of c name in
      let out = ref None in
      List.iter
        (fun entry ->
           let newbody = check_entry c name params body entry in
           if !out = None then begin
             let bound = SS.of_list params in
             let t = mentions c newbody bound in
             Hashtbl.replace c.taint name t;
             placeholders c name newbody;
             out := Some (Def (name, params, newbody))
           end)
        entries;
      match !out with Some s -> Some s | None -> cerr "no declaration"
    end
