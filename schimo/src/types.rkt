#lang racket/base
;; types.rkt -- the class checker of i-1 (port of ocamimo/src/types.ml and rustimo/src/types.rs).
;; Rules: every symbol must be DECLARED (name ∶ class) before it is defined or used; classes are terms (atoms and constructors); a symbol may
;; carry several declarations (overloads); facts (⊆ A B) subclass, (≣ A B) class equation, (↪ f) f is a canonical (widening) coercion; lambda
;; binders must be annotated; numerals get the smallest class containing their value; 'trusted' files (the prelude) have their signatures
;; recorded but their bodies are NOT checked.  A class error is raised as a class-err (the host's own exceptions are host-err).
;; Declarations of a program (docs/predicates.md §2; the rules are those of pymo/imotypes.py): every declaration has a definition;
;; x ≔ (sym "x")  makes x a FREE PARAMETER,  x ≔ (unknown "x")  a placeholder; an embedded declaration and an ascribed name ((sym "x") in D)
;; build the symbol σ(x, D), written x‹D›; the errors are  name mismatch  and  name occupied.
(require racket/list racket/match racket/set "base.rkt" "syntax.rkt")
(provide (all-defined-out))

(struct class-err (msg))
(define (cerr s) (raise (class-err s)))

(define arrow "→")
(define rel-r '("≐ᴿ" "≠ᴿ" "≺ᴿ" "⩽ᴿ" "≻ᴿ" "⩾ᴿ"))
(define conn-o '(("∧Ω" . "∧") ("∨Ω" . "∨") ("¬Ω" . "¬") ("⇒Ω" . "⇒") ("⇔Ω" . "⇔")))
(define (conn-o? n) (and (assoc n conn-o) #t))
;; definition sets (lib/sets.imo): a set term is a code, simplified as a statement is
(define sets '("setb" "enum" "enumᴿ" "∈ᶜ" "∪ᶜ" "∩ᶜ" "∖ᶜ" "∁ᶜ"))
(define enums '("enum" "enumᴿ"))
(define (set-of d) (K "Cls" (list d)))
(define (coercion-cost name) (if (equal? name "decide") 2 1))
(define domains '(("ℕ" . 6) ("ℤ" . 5) ("ℚ" . 3) ("ℤ[i]" . 4) ("ℚ[i]" . 2) ("ℝ" . 1) ("ℝ[i]" . 0)))
(define prop-ty (kk "Ω"))
(define bool-ty (kk "𝔹"))
(define num-ty (kk "ℚ[i]"))

(define (flip m) (case m [(pos) 'neg] [(neg) 'pos] [else 'eq]))

;; class variable -> class, small and persistent
(define (subst-get s n) (let ([e (assoc n s)]) (and e (cdr e))))
(define (subst-insert s n t) (if (assoc n s) (map (lambda (e) (if (equal? (car e) n) (cons n t) e)) s) (append s (list (cons n t)))))

(define (chain t)
  (let loop ([t t] [acc '()])
    (match t
      [(K n (list a b)) #:when (equal? n arrow) (loop b (cons a acc))]
      [_ (values (reverse acc) t)])))

(define (mk-chain ps r) (foldr (lambda (p out) (K arrow (list p out))) r ps))

;; the same class, where the flexible class ⊥ equals anything
(define (flex-eq x y)
  (cond
    [(or (equal? x y) (eq? x 'F) (eq? y 'F)) #t]
    [else (match* (x y)
            [((K n xs) (K m ys)) (and (equal? n m) (= (length xs) (length ys)) (andmap flex-eq xs ys))]
            [(_ _) #f])]))

(define (has-var? t) (match t [(V _) #t] [(K _ a) (ormap has-var? a)] [_ #f]))

;; substitute class variables; with flex, the unbound ones become the flexible class ⊥
(define (apply-subst t s flex)
  (match t
    [(V n) (let ([r (subst-get s n)]) (cond [r r] [flex 'F] [else t]))]
    [(K n a) (K n (map (lambda (x) (apply-subst x s flex)) a))]
    [_ 'F]))

(define (comma-sep xs) (string-join* xs ", "))
(define (semi-sep xs) (string-join* xs "; "))

;; the smallest class containing the value of a numeral written in base i-1
(define (num-class text)
  (define k0 (for/first ([i (in-range (string-length text))] #:when (char=? (string-ref text i) #\.)) i))
  (define bits (if k0 (string-append (substring text 0 k0) (substring text (+ k0 1))) text))
  (define k (if k0 (- (string-length text) k0 1) 0))
  (define n (string-length bits))
  (define digits (for/vector #:length n ([i (in-range n)]) (if (char=? (string-ref bits (- n 1 i)) #\1) 1 0)))
  (define z (val-digits digits))
  ;; den = b^k, nn = |den|^2 = 2^k
  (define den (for/fold ([d (cons 1 0)]) ([_ (in-range k)]) (cons (- (+ (car d) (cdr d))) (- (car d) (cdr d)))))
  (define d0 (car den))
  (define d1 (cdr den))
  (define nn (+ (* d0 d0) (* d1 d1)))
  (define re-num (+ (* (car z) d0) (* (cdr z) d1)))
  (define im-num (- (* (cdr z) d0) (* (car z) d1)))
  (define (divisible? x) (zero? (remainder x nn)))
  (cond
    [(zero? im-num) (if (divisible? re-num) (if (>= re-num 0) (kk "ℕ") (kk "ℤ")) (kk "ℚ"))]
    [(and (divisible? re-num) (divisible? im-num)) (kk "ℤ[i]")]
    [else (kk "ℚ[i]")]))

;; ---------------------------------------------------------------- the checker
(struct checker (classes formers sigs [facts #:mutable] [fact-idx #:mutable] eqs [coercions #:mutable] cov defined overloads
                 [free #:mutable]        ; the free parameters: (name . domain code, or #f while it is not known), in declaration order
                 program                 ; name the program defines -> (cons declared-class number-of-definitions)
                 undefined               ; names the program declares and nothing defines: an error
                 [embedded #:mutable]    ; the symbols x‹D› built while the current statement is checked: (name . class), the last first
                 human                   ; spec symbol -> its human name (reverse doc 2), set by the program
                 raw-taint taint))

(define (new-checker)
  (define classes (make-hash))
  (hash-set! classes "→" 2) (hash-set! classes "𝒦" 0) (hash-set! classes "𝒮" 0)
  (define cov (make-hash))
  (for ([s '("𝔏" "𝔖" "𝔗" "𝔓")]) (hash-set! cov s #t))
  (checker classes (make-hash) (make-hash) '() (make-hash) (make-hash) '() cov (make-hash) (make-hash)
           '() (make-hash) (make-hash) '() (make-hash) (make-hash) (make-hash)))

;; ------------------------------------------------------------ class terms
(define (term-to-type t)
  (match t
    [(TVar n) (if (class-var? n) (V n) (kk n))]
    [(TApp (TVar n) args) (K n (map term-to-type args))]
    [_ (cerr (string-append "not a class expression: " (repr-term t)))]))

;; ------------------------------------------------------------ classes
(define (norm c t)
  (match t
    [(K n '()) (let ([e (hash-ref (checker-eqs c) n #f)]) (if e (norm c e) t))]
    [(K n a) (K n (map (lambda (x) (norm c x)) a))]
    [_ t]))

(define (wf c t)
  (match t
    [(K name args)
     (define k (hash-ref (checker-classes c) name #f))
     (cond [(not k) (cerr (string-append "undeclared class " name))]
           [(not (= k (length args))) (cerr (format "class ~a takes ~a argument(s), got ~a" name k (length args)))]
           [else (for-each (lambda (a) (wf c a)) args)])]
    [_ (void)]))

(define (leq c a b)
  (define seen '())
  (define (leq-s a0 b0)
    (define a (norm c a0))
    (define b (norm c b0))
    (cond
      [(or (equal? a b) (eq? a 'F)) #t]
      [else
       (define s
         (match* (a b)
           [((K n xs) (K m ys)) #:when (and (equal? n m) (pair? xs) (= (length xs) (length ys)))
            (cond [(equal? n arrow) (and (leq-s (car ys) (car xs)) (leq-s (cadr xs) (cadr ys)))]
                  [(hash-ref (checker-cov c) n #f) (andmap leq-s xs ys)]
                  [else (flex-eq a b)])]
           [(_ _) #f]))
       (cond
         [s #t]
         [else
          (define supers (hash-ref (checker-fact-idx c) a #f))
          (and supers
               (for/or ([y (in-list supers)])
                 (define key (cons a y))
                 (cond
                   [(member key seen) #f]
                   [else (set! seen (cons key seen))
                         (let ([r (leq-s y b)]) (set! seen (cdr seen)) r)])))])]))
  (leq-s a b))

;; a and every class that contains it, by the declared subclass facts
(define (ups c a)
  (let loop ([todo (list (norm c a))] [out '()])
    (cond
      [(null? todo) out]
      [else
       (define x (car todo))
       (cond
         [(member x out) (loop (cdr todo) out)]
         [else
          (define supers (hash-ref (checker-fact-idx c) x '()))
          (loop (append (reverse (map (lambda (y) (norm c y)) supers)) (cdr todo)) (append out (list x)))])])))

;; the least class containing both a and b (e.g. ℤ[i] and ℚ give ℚ[i]); #f if there is none or it is not unique
(define (join c a0 b0)
  (define a (norm c a0))
  (define b (norm c b0))
  (define covcase
    (match* (a b)
      [((K n xs) (K m ys)) #:when (and (equal? n m) (hash-ref (checker-cov c) n #f) (pair? xs) (= (length xs) (length ys)))
       (let ([js (map (lambda (x y) (cond [(leq c y x) x] [(leq c x y) y] [else (join c x y)])) xs ys)])
         (if (andmap values js) (list (K n js)) (list #f)))]
      [(_ _) #f]))
  (cond
    [covcase (car covcase)]
    [else
     (define ub (ups c b))
     (define common (filter (lambda (x) (member x ub)) (ups c a)))
     (define least (filter (lambda (x) (not (ormap (lambda (d) (and (not (equal? d x)) (leq c d x))) common))) common))
     (and (= (length least) 1) (car least))]))

;; ------------------------------------------------------------ matching a pattern against an actual class
(define (first-some f l) (and (pair? l) (or (f (car l)) (first-some f (cdr l)))))

;; returns the new substitution (a list) or #f
(define (do-match c p0 a0 s mode)
  (define p (norm c p0))
  (define a (norm c a0))
  (match p
    [(V pn)
     (define b (subst-get s pn))
     (cond
       [(not b) (subst-insert s pn a)]
       [(eq? a 'F) s]
       [(eq? b 'F) (subst-insert s pn a)]
       [(eq? mode 'eq) (and (flex-eq b a) s)]
       [(leq c a b) s]
       [(leq c b a) (if (eq? mode 'pos) (subst-insert s pn a) s)]
       [(eq? mode 'pos) (let ([j (join c a b)]) (and j (subst-insert s pn j)))]
       [else #f])]
    [_
     (cond
       [(not (has-var? p))
        (cond [(eq? a 'F) s]
              [else (let ([ok (case mode [(pos) (leq c a p)] [(neg) (leq c p a)] [else (flex-eq p a)])]) (and ok s))])]
       [(eq? a 'F) s]
       [else
        (define structural
          (match* (p a)
            [((K pn pas) (K an aas)) #:when (and (equal? pn an) (= (length pas) (length aas)))
             (let loop ([ps pas] [as aas] [i 0] [cur s])
               (cond
                 [(or (null? ps) (not cur)) cur]
                 [else
                  (define m (if (equal? pn arrow) (if (zero? i) (flip mode) mode) (if (hash-ref (checker-cov c) pn #f) mode 'eq)))
                  (loop (cdr ps) (cdr as) (+ i 1) (do-match c (car ps) (car as) cur m))]))]
            [(_ _) #f]))
        (cond
          [structural structural]
          [(eq? mode 'pos)
           (define supers (hash-ref (checker-fact-idx c) a #f))
           (and supers (first-some (lambda (y) (do-match c p y s mode)) supers))]
          [else #f])])]))

;; the domain code of a free parameter of class t: the first number class, in the order ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i], that contains t
(define (domain c t0)
  (define t (norm c t0))
  (and (K? t) (not (has-var? t))
       (for/first ([d (in-list domains)] #:when (and (hash-has-key? (checker-classes c) (car d)) (leq c t (kk (car d))))) (cdr d))))

;; ------------------------------------------------------------ free parameters
;; the symbol of the name x that a set-builder { x in D | φ } binds
(define (binder-name x d) (format "~a‹∈~a›" x (show-type d)))
(define (binder? n) (and (ends-with? n "›") (find-sub n "‹∈" 0) #t))
;; the name x of a symbol x‹D› or x‹∈D› (any other name is its own)
(define (base-name n)
  (define k (and (ends-with? n "›") (find-sub n "‹" 0)))
  (if (and k (> k 0)) (substring n 0 k) n))
;; the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x)
(define (c-hum-name c n) (hash-ref (checker-human c) n (lambda () (base-name n))))
(define (free? c name) (and (assoc name (checker-free c)) #t))
;; the class of the elements of a set class (Cls D); #f for any other class
(define (set-elem c t) (match (norm c t) [(K "Cls" (list d)) d] [_ #f]))
(define (check-domain c t [what "a free parameter ranges over"])
  (or (domain c t)
      (cerr (format "~a a number class (a class below ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] — human \\NN \\ZZ \\QQ \\Z \\Q \\RR \\CC), not over ~a"
                    what (show-type t)))))
;; is the string the name of the declared symbol?  (its spec or its human name; x for x‹D›)
(define (names-it? c name literal) (and literal (member literal (list name (c-hum-name c name) (base-name name))) #t))
(define (mismatch c name f)
  (cerr (format "name mismatch: ~a takes the literal of the name that is declared:  ~a \"~a\"" f f (c-hum-name c (base-name name)))))
;; is there a registered embedding of the class a in the class b — a chain of subclass facts, or one canonical coercion that loses nothing (ℚ → ℝ)
;; between two such chains?
(define (embeds? c a b)
  (or (leq c a b)
      (for*/or ([f (in-list (checker-coercions c))] #:when (= (coercion-cost f) 1) [e (in-list (sigs-of c f))])
        (define-values (ps r) (chain e))
        (and (= (length ps) 1) (leq c a (car ps)) (leq c r b)))))
(define (same-class? c a b) (and (leq c a b) (leq c b a)))
;; the symbol σ(name, d) of an embedded declaration or an ascribed name: its spec name (x, or x‹D›); for the name that a
;; set-builder binds (binder) x‹∈D›, which is never a free parameter
(define (symbol-for c name d [binder #f])
  (wf c d)
  (define k (check-domain c d))
  (define pe (hash-ref (checker-program c) name #f))
  (cond
    [(and pe (free? c name) (not binder) (same-class? c (car pe) d)) name]       ; the registered parameter itself
    [else
     (when (and pe (not (embeds? c d (car pe))))
       (cerr (format "name occupied: ~a is ~a in ~a, which does not contain ~a" name (if (free? c name) "a free parameter" "defined") (show-type (car pe)) (show-type d))))
     (define old                                                     ; one symbol for each name and class
       (for/first ([f (in-list (checker-free c))]
                   #:when (let ([n (car f)])
                            (and (not (hash-has-key? (checker-program c) n)) (equal? (base-name n) name) (eq? (binder? n) binder)
                                 (let ([sg (sigs-of c n)]) (and (pair? sg) (same-class? c (car sg) d))))))
         (car f)))
     (cond
       [old old]
       [else
        (define n (if binder (binder-name name d) (format "~a‹~a›" name (show-type d))))
        (set-checker-free! c (append (checker-free c) (list (cons n k))))
        (hash-set! (checker-sigs c) n (list d))
        (set-checker-embedded! c (cons (cons n d) (checker-embedded c)))
        n])]))
;; the raw term t with its symbols built, before any class is inferred: an ascribed name ((sym "x") in D) becomes the symbol σ(x, D), and the names of
;; an embedded declaration are replaced by their symbols in its statement — a TEmbed without names remains, so that synth can check that φ is one.
;; env: an association list, name -> the symbol it stands for, or #f where a λ or a parameter binds it
(define (elaborate c env t)
  (match t
    [(TVar n) (let ([e (assoc n env)]) (if (and e (cdr e)) (var (cdr e)) t))]
    [(TApp f as) (let ([f2 (elaborate c env f)]) (TApp f2 (for/list ([a (in-list as)]) (elaborate c env a))))]
    [(TLam ps b) (TLam ps (elaborate c (for/fold ([e env]) ([p (in-list ps)]) (cons (cons (car p) #f) e)) b))]
    [(TEmbed names b)
     (define binder
       (match* (names b)
         [((list (cons n _)) (TApp (TVar (or "setb" "hum:setb")) (cons (TVar x) _))) (equal? x n)]
         [(_ _) #f]))
     (define own
       (for/fold ([own '()]) ([q (in-list names)])
         (when (assoc (car q) own) (cerr (format "name occupied: the embedded declaration names ~a twice" (car q))))
         (cons (cons (car q) (symbol-for c (car q) (cdr q) binder)) own)))
     (TEmbed '() (elaborate c (append own env) b))]
    [(TAsc e ty)
     (define a (applied-to e "sym"))
     (cond
       [(and a (not (assoc "sym" env)) (not (equal? (norm c ty) (kk "Param"))))
        (define n (str-literal a))
        (unless n (cerr "name mismatch: the name of a symbol is written as a string literal:  (sym \"x\") in <class>"))
        (var (symbol-for c n ty))]
       [else (TAsc (elaborate c env e) ty)])]
    [_ t]))
;; every use of `unknown` in the definition of `name` names it by its literal
(define (placeholders c name t)
  (define a (applied-to t "unknown"))
  (cond
    [a (unless (names-it? c name (str-literal a)) (mismatch c name "unknown"))]
    [else
     (match t
       [(TVar "unknown") (mismatch c name "unknown")]
       [(TApp f as) (placeholders c name f) (for ([x (in-list as)]) (placeholders c name x))]
       [(TLam _ b) (placeholders c name b)]
       [(TQuote e _) (placeholders c name e)]
       [_ (void)])]))

;; is `name` a free parameter, or a program symbol whose value needs the value of one?
(define (needs-free? c name)
  (cond [(free? c name) #t]
        [else (let ([b (hash-ref (checker-taint c) name 'none)])
                (if (eq? b 'none) (hash-has-key? (checker-raw-taint c) name) b))]))

;; does the (checked) term t mention a free parameter (or a symbol that needs one) — outside quoted statements?  bound: a set of names
(define (mentions c t bound)
  (match t
    [(TVar n) (and (not (set-member? bound n)) (needs-free? c n))]
    [(TApp f args) (or (mentions c f bound) (ormap (lambda (a) (mentions c a bound)) args))]
    [(TLam ps b) (mentions c b (for/fold ([bd bound]) ([p (in-list ps)]) (set-add bd (car p))))]
    [_ #f]))

(define (is-prop? c t) (equal? (norm c t) prop-ty))

;; ------------------------------------------------------------ declarations and facts
(define (declare c name t)
  (define-values (ps r) (chain t))
  (cond
    [(equal? r (kk "𝒦"))
     (when (ormap (lambda (p) (not (equal? p (kk "𝒦")))) ps) (cerr (string-append name ": a class constructor takes classes only")))
     (hash-set! (checker-classes c) name (length ps))]
    [(equal? r (kk "𝒮")) (hash-set! (checker-formers c) name #t)]
    [else
     (wf c t)
     (define old (hash-ref (checker-sigs c) name '()))
     (hash-set! (checker-sigs c) name (if (member t old) old (append old (list t))))]))

(define (reindex c)
  (define idx (make-hash))
  (for ([f (in-list (checker-facts c))])
    (define k (norm c (car f)))
    (hash-set! idx k (append (hash-ref idx k '()) (list (cdr f)))))
  (set-checker-fact-idx! c idx))

;; a declared statement: raises class-err for class errors, host-err for the exceptions of the host
(define (fact c term)
  (match term
    [(TApp (TVar h) args) #:when (hash-ref (checker-formers c) h #f)
     (define (arg i) (if (< i (length args)) (list-ref args i) (parse-err "Prelude.!!: index too large")))
     (cond
       [(or (equal? h "⊆") (equal? h "≣"))
        (define a0 (arg 0))
        (define b0 (arg 1))
        (define a (term-to-type a0))
        (define b (term-to-type b0))
        (wf c a)
        (wf c b)
        (cond
          [(equal? h "⊆") (set-checker-facts! c (append (checker-facts c) (list (cons a b)))) (reindex c)]
          [else (match a
                  [(K n '()) (hash-set! (checker-eqs c) n b) (reindex c)]
                  [_ (parse-err "class equation: left side must be an atomic class")])])]
       [(equal? h "↗")
        (match args
          [(cons (TVar n) _)
           (if (>= (hash-ref (checker-classes c) n 0) 1)
               (hash-set! (checker-cov c) n #t)
               (cerr (format "covariant: ~a is not a class constructor" n)))]
          [_ (cerr "covariant:  is not a class constructor")])]
       [(equal? h "↪")
        (match args
          [(cons (TVar f) _)
           (if (hash-has-key? (checker-sigs c) f)
               (set-checker-coercions! c (append (checker-coercions c) (list f)))
               (cerr (format "coercion ~a is not declared" f)))]
          [_ (cerr "coercion  is not declared")])]
       [else (cerr (string-append "unknown statement " h))])]
    [_ (cerr (string-append "not a declared statement: " (repr-term term)))]))

;; ------------------------------------------------------------ terms
;; candidate (symbol . class) pairs for a head symbol
(define (entries-for c hd)
  (define names (hash-ref (checker-overloads c) hd (list hd)))
  (apply append
         (for/list ([n (in-list names)])
           (define es (hash-ref (checker-sigs c) n #f))
           (unless es (cerr (string-append "undeclared symbol " n)))
           (map (lambda (e) (cons n e)) es))))

(define (sigs-of c cn) (hash-ref (checker-sigs c) cn '()))

(define (best-coercion c p a-ty s)
  (define best #f)   ; (list name class subst)
  (for ([cn (in-list (checker-coercions c))])
    (for ([ce (in-list (sigs-of c cn))])
      (define-values (cps cr) (chain ce))
      (when (and (= (length cps) 1) (leq c a-ty (car cps)))
        (define s1 (do-match c p (apply-subst cr '() #f) s 'pos))
        (when s1
          (set! best (if (not best) (list cn cr s1) (if (leq c cr (cadr best)) (list cn cr s1) best)))))))
  (and best (cons (car best) (caddr best))))

;; apply a class `entry` to args [(class . term)].  -> (list result-class new-args cost) or #f
(define (try-apply c entry args)
  (let loop ([t entry] [s '()] [cost 0] [nw '()] [args args])
    (cond
      [(null? args) (list (apply-subst t s #t) (reverse nw) cost)]
      [else
       (define a-ty (car (car args)))
       (define term (cdr (car args)))
       (match (norm c t)
         [(K n (list p r)) #:when (equal? n arrow)
          (define s2 (do-match c p a-ty s 'pos))
          (cond
            [s2 (loop r s2 cost (cons term nw) (cdr args))]
            [else
             (define bc (best-coercion c p a-ty s))
             (and bc (loop r (cdr bc) (+ cost (coercion-cost (car bc))) (cons (TApp (var (car bc)) (list term)) nw) (cdr args)))])]
         [_ #f])])))

(define (resolve-app c hd args label)
  (define ents (entries-for c hd))
  (define cands
    (for*/list ([e (in-list ents)] [r (in-value (try-apply c (cdr e) args))] #:when r) (list (car e) (cdr e) r)))
  (when (null? cands)
    (cerr (format "no declaration of ~a accepts (~a);  candidates: ~a" label
                  (comma-sep (map (lambda (a) (show-type (car a))) args))
                  (comma-sep (map (lambda (e) (string-append (car e) " ∶ " (show-type (cdr e)))) ents)))))
  (define cost-of (lambda (cd) (caddr (caddr cd))))
  (define mn (apply min (map cost-of cands)))
  (define cands2 (filter (lambda (cd) (= (cost-of cd) mn)) cands))
  (define (more-specific x y)
    (define-values (p1 _1) (chain (cadr x)))
    (define-values (p2 _2) (chain (cadr y)))
    (define n (min (length args) (length p1) (length p2)))
    (andmap (lambda (a b) (leq c a b)) (take* n p1) (take* n p2)))
  (define best (filter (lambda (x) (andmap (lambda (y) (more-specific x y)) cands2)) cands2))
  (define pool (if (null? best) cands2 best))
  (unless (= (length best) 1)
    (define sigs (remove-duplicates (map (lambda (cd) (cons (car cd) (car (caddr cd)))) pool)))
    (unless (= (length sigs) 1)
      (cerr (format "ambiguous use of ~a: ~a" label
                    (semi-sep (map (lambda (cd) (string-append (car cd) " ∶ " (show-type (cadr cd)))) cands2))))))
  (define cd (car pool))
  (values (car cd) (car (caddr cd)) (cadr (caddr cd))))

;; the symbol of an enumeration of elements of class d: elements of ℝ and ℝ[i] are compared by ≐ᴿ
(define (enum-name c d) (if (and d (not (eq? d 'F)) (not (leq c d num-ty))) "enumᴿ" "enum"))

;; the checked application (name new…) of class rt — marked as a quoted statement (class Ω), or as a set, when it is one
(define (statement-of c loc name0 rt nw)
  (define d (set-elem c rt))
  (define name (if (member name0 enums) (enum-name c d) name0))
  (cond
    [(or (member name sets) (and d (hash-has-key? (checker-program c) name)))         ; a set is its code, simplified as a statement is
     (when (and (equal? name "setb")
                (not (match nw [(cons (TVar x) _) (and (free? c x) (not (loc-member? loc x)))] [_ #f])))
       (cerr "the first part of a set-builder is a symbol:  { x in <Class> | statement }"))
     (when (and d (not (eq? d 'F))) (check-domain c d "a set has its elements in"))
     (cons rt (TQuote (TApp (var name) nw) loc))]
    [else (relation c loc name rt nw)]))

;; one class D that all the parts (list class-of-its-elements class term) of a set term fit, and the terms made to fit: (cons D terms); #f when there
;; is none.  The candidates are the classes of the parts, in their order, and the least class that contains them all.
(define (common-class c els)
  (define ds (remove-duplicates (filter (lambda (d) (not (eq? d 'F))) (map car els))))
  (define whole (and (pair? ds) (for/fold ([j (car ds)]) ([d (in-list (cdr ds))]) (and j (join c j d)))))
  (for/or ([d (in-list (if whole (append ds (list whole)) ds))])
    (define nw (for/list ([e (in-list els)]) (fit c (caddr e) (cadr e) (if (set-elem c (cadr e)) (set-of d) d))))
    (and (andmap values nw) (cons d nw))))

;; the arguments (class . term) of an operation on sets (α ∈ S, S ∪ T, …) made to have one class of elements, those of a function with one
;; declaration made to fit its classes; #f when no argument is a set, or that is not possible
(define (join-sets c hd args)
  (define n (length args))
  (and (ormap (lambda (a) (set-elem c (car a))) args)
       (let ([ents (entries-for c hd)])
         (cond
           [(ormap (lambda (e) (member (car e) sets)) ents)
            (define r (common-class c (map (lambda (a) (list (or (set-elem c (car a)) (norm c (car a))) (car a) (cdr a))) args)))
            (and r (map (lambda (a x) (cons (if (set-elem c (car a)) (set-of (car r)) (car r)) x)) args (cdr r)))]
           [else
            (define-values (ps _r) (chain (cdr (car ents))))
            (and (= (length ents) 1) (>= (length ps) n) (not (ormap has-var? (take* n ps)))
                 (let ([nw (map (lambda (a p) (cons p (fit c (cdr a) (car a) p))) args (take* n ps))])
                   (and (andmap cdr nw) nw)))]))))

(define (cons-list items end) (foldr (lambda (x l) (TApp (var "∷") (list x l))) end items))

;; the elements of a list that is written out, and its end
(define (list-parts loc t)
  (let loop ([tl t] [items '()])
    (match tl
      [(TApp (TVar h) (list x0 x1)) #:when (and (or (equal? h "∷") (equal? h "hum:cons")) (not (loc-member? loc h)))
       (loop x1 (cons x0 items))]
      [_ (values (reverse items) tl)])))

;; { a, b, … } whose elements meet in one class; #f for a list that is not written out
(define (enumeration c loc args)
  (define-values (items tl) (if (= (length args) 1) (list-parts loc (car args)) (values '() #f)))
  (define els (for/list ([x (in-list items)]) (synth c loc x)))
  (and (pair? els) (member tl (list (var "⊘") (var "hum:nil")))
       (let ([r (common-class c (map (lambda (e) (list (norm c (car e)) (car e) (cdr e))) els))])
         (unless r (cerr (string-append "the elements of a set have one class, not " (comma-sep (map (lambda (e) (show-type (car e))) els)))))
         (statement-of c loc "enum" (set-of (car r)) (list (cons-list (cdr r) (var "⊘")))))))

;; the checked application (name new…) of class rt that is not a set
(define (relation c loc name rt nw)
  (define app-t (TApp (var name) nw))
  (define bound (list->set (loc-names loc)))
  (define r (norm c rt))
  (cond
    [(and (member name rel-r) (= (length nw) 2)) (cons prop-ty (TQuote app-t loc))]
    [(and (conn-o? name) (is-prop? c rt)) (cons prop-ty (TQuote app-t loc))]
    [(and (or (equal? r prop-ty) (equal? r bool-ty)) (ormap (lambda (a) (mentions c a bound)) nw)) (cons prop-ty (TQuote app-t loc))]
    [else (cons rt app-t)]))

;; returns (cons class term)
(define (synth c loc t)
  (match t
    [(TNum s) (cons (num-class s) t)]
    [(TChr _) (cons (kk "𝕮") t)]
    [(TStr _) (cons (kk "𝕊") t)]
    [(TVar n)
     (define ty (loc-lookup loc n))
     (cond
       [ty (cons ty t)]
       [else
        (define ents (entries-for c n))
        (if (= (length ents) 1)
            (cons (apply-subst (cdr (car ents)) '() #t) (var (car (car ents))))
            (cerr (format "~a is overloaded (~a declarations): use it applied to arguments" n (length ents))))])]
    [(TAsc e ty)
     (wf c ty)
     (define r (synth c loc e))
     (define fixed (fit c (cdr r) (car r) ty))
     (if fixed (cons ty fixed) (cerr (format "ascription: a term of class ~a is not in ~a" (show-type (car r)) (show-type ty))))]
    [(TLam ps body)
     (define-values (loc2 ptys)
       (for/fold ([l loc] [pt '()] #:result (values l (reverse pt))) ([p (in-list ps)])
         (define n (car p))
         (define mty (cdr p))
         (unless mty (cerr (format "binder ~a has no class: write (~a ∶ class ↦ …)" n n)))
         (wf c mty)
         (values (loc-insert l n mty) (cons mty pt))))
     (define r (synth c loc2 body))
     (cons (mk-chain ptys (car r)) (TLam ps (cdr r)))]
    [(TQuote _ _) (cons prop-ty t)]
    [(TEmbed _ e)                           ; what elaborate leaves of [{…}] φ
     (define r (synth c loc e))
     (define k (norm c (car r)))
     (unless (or (equal? k prop-ty) (equal? k bool-ty) (set-elem c k))
       (cerr (format "an embedded declaration stands in front of a statement or a set, not of a term of class ~a" (show-type (car r)))))
     r]
    [(TApp f as)
     (or (match f
           [(TVar h) #:when (and (or (equal? h "hum:enum") (member h enums)) (not (loc-member? loc h))) (enumeration c loc as)]
           [_ #f])
         (application c loc t f as))]))

(define (application c loc t f as)
     (define args (for/list ([a (in-list as)]) (synth c loc a)))
     (match f
       [(TVar h) #:when (not (loc-member? loc h))
        (define (resolved args)
          (with-handlers ([class-err? (lambda (e) e)])
            (let-values ([(name rt nw) (resolve-app c h args h)]) (list name rt nw))))
        (define r0 (resolved args))
        (define joined (and (class-err? r0) (join-sets c h args)))
        (define r (if joined (resolved joined) r0))
        (cond
          [(class-err? r)
           (when (and (member h '("setb" "hum:setb")) (= (length args) 2))
             (cerr (string-append "the condition of a set is a statement, not a term of class " (show-type (car (cadr args))))))
           (define j (join-list c loc t))
           (if j j (raise r))]
          [else (statement-of c loc (car r) (cadr r) (caddr r))])]
       [_
        (define ft+term (synth c loc f))
        (define res (try-apply c (car ft+term) args))
        (if res
            (cons (car res) (TApp (cdr ft+term) (cadr res)))
            (cerr (format "cannot apply a function of class ~a to (~a)" (show-type (car ft+term)) (comma-sep (map (lambda (a) (show-type (car a))) args)))))]))

;; a cons chain (a list literal) whose elements are truth values and statements is a list of statements: the truth values are made
;; statements (prop); one whose elements are sets is a list of sets with one class of elements.  #f when neither is the case.
(define (join-list c loc t)
  (define-values (items tl) (list-parts loc t))
  (cond
    [(or (null? items) (not (hash-has-key? (checker-sigs c) "∷"))) #f]
    [else
     (define el (for/list ([x (in-list items)]) (synth c loc x)))
     (define tc+tt (synth c loc tl))
     (define tc (car tc+tt))
     (define list-prop (K "𝔏" (list prop-ty)))
     (cond
       [(and (equal? (cdr tc+tt) (var "⊘")) (andmap (lambda (e) (set-elem c (car e))) el))
        (define r (common-class c (map (lambda (e) (list (set-elem c (car e)) (car e) (cdr e))) el)))
        (and r (cons (K "𝔏" (list (set-of (car r)))) (cons-list (cdr r) (cdr tc+tt))))]
       [(or (not (or (ormap (lambda (e) (is-prop? c (car e))) el) (equal? (norm c tc) list-prop))) (not (leq c tc list-prop))) #f]
       [else
        ;; build from the last element outwards
        (define out
          (for/fold ([out (cdr tc+tt)]) ([e (in-list (reverse el))])
            (and out
                 (let ([cl (car e)] [x (cdr e)])
                   (cond [(is-prop? c cl) (TApp (var "∷") (list x out))]
                         [(leq c cl bool-ty) (TApp (var "∷") (list (TApp (var "prop") (list x)) out))]
                         [else #f])))))
        (and out (cons list-prop out))])]))

;; term (of class got) made to fit the class want: as it is, through one coercion, element by element for a list or pair literal, or — for a λ —
;; by fitting its body.  #f when it does not fit.
(define (fit c term got want)
  (cond
    [(leq c got want) term]
    [else
     (define g (norm c got))
     (define w (norm c want))
     ;; through one coercion (the last one that fits wins)
     (define via
       (for*/fold ([via #f]) ([cn (in-list (checker-coercions c))] [ce (in-list (sigs-of c cn))])
         (define-values (cps cr) (chain ce))
         (if (and (= (length cps) 1) (leq c got (car cps)) (leq c cr want)) (TApp (var cn) (list term)) via)))
     (define ge (set-elem c g))
     (define we (set-elem c w))
     (cond
       [via via]
       [(and ge we (match term [(TQuote (TApp (TVar h) _) _) (and (member h sets) (not (equal? h "setb")))] [_ #f]))
        (match-define (TQuote (TApp (TVar h) xs) l) term)           ; {a, b, …} and the operations on sets: each element made to fit
        (define enum? (member h enums))
        (define (cls d) (if enum? (K "𝔏" (list d)) (set-of d)))
        (define nw (map (lambda (x) (fit c x (cls ge) (cls we))) xs))
        (and (andmap values nw) (TQuote (TApp (var (if enum? (enum-name c we) h)) nw) l))]
       [(and (equal? term (var "⊘")) (K? w) (equal? (K-name w) "𝔏")) term]
       [else
        ;; a list or pair literal, element by element
        (define lit
          (match* (term g w)
            [((TApp (TVar h) (list a0 a1)) (K gn gargs) (K wn wargs)) #:when (equal? gn wn)
             (or (and (equal? h "∷") (equal? gn "𝔏")
                      (let ([h2 (fit c a0 (car gargs) (car wargs))])
                        (and h2 (let ([t2 (fit c a1 got want)]) (and t2 (TApp (var "∷") (list h2 t2)))))))
                 (and (equal? h "⊗") (equal? gn "𝔓")
                      (let ([x (fit c a0 (car gargs) (car wargs))])
                        (and x (let ([y (fit c a1 (cadr gargs) (cadr wargs))]) (and y (TApp (var "⊗") (list x y))))))))]
            [(_ _ _) #f]))
        (cond
          [lit lit]
          [(TLam? term)
           (define ps (TLam-ps term))
           (define n (length ps))
           (define-values (pg rg) (chain g))
           (define-values (pw rw) (chain w))
           (and (>= (length pg) n) (>= (length pw) n) (andmap (lambda (x y) (leq c y x)) (take* n pg) (take* n pw))
                (let ([nb (fit c (TLam-body term) (mk-chain (drop* n pg) rg) (mk-chain (drop* n pw) rw))])
                  (and nb (TLam ps nb))))]
          [else #f])])]))

;; after checking: which program symbols need the value of a free parameter (the least fixed point over their checked bodies)
(define (settle-taint c defs0)
  (define defs (filter (lambda (d) (not (free? c (car d)))) defs0))     ; without the definitions of the free parameters
  (hash-clear! (checker-taint c))
  (for ([d (in-list defs)]) (hash-set! (checker-taint c) (car d) #f))
  (let loop ()
    (define changed #f)
    (for ([d (in-list defs)])
      (unless (hash-ref (checker-taint c) (car d) #f)
        (when (mentions c (caddr d) (list->set (cadr d)))
          (hash-set! (checker-taint c) (car d) #t)
          (set! changed #t))))
    (when changed (loop))))

(define (check-entry c name params body entry)
  (define-values (ps r) (chain entry))
  (when (> (length params) (length ps))
    (cerr (format "~a has ~a parameters but its class ~a has only ~a" name (length params) (show-type entry) (length ps))))
  (define loc (for/fold ([l '()]) ([p (in-list params)] [i (in-naturals)]) (loc-insert l p (list-ref ps i))))
  (define want (mk-chain (drop* (length params) ps) r))
  (define got+nb (synth c loc body))
  (define fixed (fit c (cdr got+nb) (car got+nb) want))
  (when (and (not fixed) (equal? (norm c (car got+nb)) (kk "Param")) (domain c want)) (mismatch c name "sym"))
  (unless fixed (cerr (format "~a: the body has class ~a but ~a was declared" name (show-type (car got+nb)) (show-type want))))
  fixed)

;; ------------------------------------------------------------ statements
;; check one statement; the checker keeps the effects it has before an error and the resolved statement is returned (#f: the statement is as it was
;; written).  Class errors are raised as class-err, exceptions of the host as host-err.
(define (check-statement c st trusted)
  (match st
    [(SDecl name ty)
     (declare c name ty)
     (when (and (not trusted) (hash-has-key? (checker-undefined c) name))
       (define h (c-hum-name c name))
       (cerr (format "~a is declared and never defined; every declaration needs a definition:  sym \"~a\"  makes it a free parameter, unknown \"~a\" a placeholder" name h h)))
     (define pe (hash-ref (checker-program c) name #f))
     (when (and (not trusted) (free? c name) (not (and pe (> (cdr pe) 1))))       ; (a second definition reports  name occupied)
       (when (> (length (sigs-of c name)) 1) (cerr (string-append name " is a free parameter, and a free parameter has one class")))
       (define k (check-domain c ty))
       (set-checker-free! c (map (lambda (u) (if (equal? (car u) name) (cons name k) u)) (checker-free c))))
     #f]
    [(SFact t) (fact c t) #f]
    [(SDef name params body)
     (define fp (assoc name (checker-free c)))
     (when (hash-has-key? (checker-defined c) name)
       (cerr (format (if fp "name occupied: ~a is a free parameter of the project, or already defined, and is defined again" "~a is defined twice") name)))
     (unless (hash-has-key? (checker-sigs c) name) (cerr (format "~a is defined before it is declared:  write  ~a ∶ <class>  first" name name)))
     (hash-set! (checker-defined c) name #t)
     (cond
       [trusted #f]
       [(and fp (applied-to body "sym"))       ; x ≔ (sym "x"): x is bound to the symbol σ(x, its class)
        => (lambda (a)
             (when (and (pair? params) (cdr fp)) (cerr (string-append name " is a free parameter, and a free parameter takes no parameters")))
             (define l (str-literal a))
             (unless (names-it? c name l) (mismatch c name "sym"))
             (SDef name '() (app "sym" (list (TStr l)))))]
       [else
        (define body2 (elaborate c (map (lambda (p) (cons p #f)) params) body))
        (define entries (sigs-of c name))
        (define out #f)
        (for ([entry (in-list entries)])
          (define newbody (check-entry c name params body2 entry))
          (unless out
            (hash-set! (checker-taint c) name (mentions c newbody (list->set params)))
            (placeholders c name newbody)
            (set! out (SDef name params newbody))))
        (or out (cerr "no declaration"))])]))
