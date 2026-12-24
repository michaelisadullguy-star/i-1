-- | Types.hs -- the class checker of i-1 (port of pymo/imotypes.py).
--
-- Rules (all enforced here)
--   * every symbol must be DECLARED  (name ∶ class)  before it is defined or used;
--   * classes are terms:  atoms (ℕ ℤ ℚ ℝ ℤ[i] ℚ[i] ℝ[i] 𝔹 𝕮 𝕊 𝔻 …)  and constructors  (→ A B) (𝔏 A) (𝔖 A) (𝔗 A) (𝔄 A) (𝔓 A B);
--   * a symbol may carry several declarations (overloads = an intersection of classes);
--   * facts   (⊆ A B)  subclass,   (≣ A B)  class equation,   (↪ f)  f is a canonical (widening) coercion;
--   * lambda binders must be annotated   (x ∶ A ↦ …);   definition parameters take their classes from the declaration;
--   * numerals get the smallest class containing their value:  ℕ ⊆ ℤ ⊆ ℤ[i] ⊆ ℚ[i],  ℤ ⊆ ℚ ⊆ ℚ[i],  radix numerals are ℚ or ℚ[i];
--   * 'trusted' files (the prelude) have their signatures recorded but their bodies are NOT checked.
--
-- Declarations of a program (docs/predicates.md §2; the rules are those of pymo/imotypes.py): every declaration has a definition;
-- x ≔ (sym "x")  makes x a FREE PARAMETER,  x ≔ (unknown "x")  a placeholder; an embedded declaration and an ascribed name
-- ((sym "x") in D) build the symbol σ(x, D), written x‹D›; the errors are  name mismatch  and  name occupied.
--
-- Statements (the class Prop, spec Ω): STATEMENTS have class Ω and are marked  TQuote φ (classes of the variables bound outside φ); Quote.hs writes φ as a code and the simplifier computes its
-- simplest form when it is evaluated.
--
-- The checker is pure: every function takes the checker and returns a result in  Either String  (Left = an ImoTypeError message).
module I1.Types
  ( Checker(..), emptyChecker, Check
  , kk, propTy, boolTy, numTy, chain, mkChain, hasVar, subst, termToType, numClass
  , relR, connO, domains, sets, enums, setElem
  , norm, wf, leq, join, domain, needsFree, isFree, mentions, isProp, baseName, binderName, isBinder, cHumName, elaborate
  , declare, entriesFor, synth, fit, settleTaint, checkStatement
  ) where

import Control.Monad (foldM, forM_, unless, when)
import Control.Monad.State.Strict (StateT, get, lift, modify, runStateT)
import Data.List (isInfixOf, isSuffixOf, nub)
import qualified Data.Map.Strict as M
import Data.Maybe (isJust)
import Data.Ratio
import qualified Data.Set as S
import I1.Base
import I1.Syntax

type Check a = Either String a

-- | the covariant class constructors
cov :: [String]
cov = ["𝔏", "𝔖", "𝔗", "𝔓"]

relR :: [String]
relR = ["≐ᴿ", "≠ᴿ", "≺ᴿ", "⩽ᴿ", "≻ᴿ", "⩾ᴿ"]

-- | connectives on statements -> the connective their code uses
connO :: [(String, String)]
connO = [("∧Ω", "∧"), ("∨Ω", "∨"), ("¬Ω", "¬"), ("⇒Ω", "⇒"), ("⇔Ω", "⇔")]

coercionCost :: String -> Int
coercionCost "decide" = 2
coercionCost _ = 1

-- | definition sets (lib/sets.imo): a set term is a code, simplified as a statement is
sets, enums :: [String]
sets = ["setb", "enum", "enumᴿ", "∈ᶜ", "∪ᶜ", "∩ᶜ", "∖ᶜ", "∁ᶜ"]
enums = ["enum", "enumᴿ"]

setOf :: Ty -> Ty
setOf d = K "Cls" [d]

-- | the class of the elements of a set class (Cls D); Nothing for any other class
setElem :: Checker -> Ty -> Maybe Ty
setElem c t = case norm c t of
  K "Cls" [d] -> Just d
  _ -> Nothing

-- | the domains of free parameters: the first number class (in this order) that contains the declared class
domains :: [(String, Int)]
domains = [("ℕ", 6), ("ℤ", 5), ("ℚ", 3), ("ℤ[i]", 4), ("ℚ[i]", 2), ("ℝ", 1), ("ℝ[i]", 0)]

kk :: String -> Ty
kk n = K n []

propTy, boolTy, numTy :: Ty
propTy = kk "Ω"
boolTy = kk "𝔹"
numTy = kk "ℚ[i]"

arrow :: String
arrow = "→"

-- ---------------------------------------------------------------- the checker
data Checker = Checker
  { cClasses :: M.Map String Int               -- ^ name -> arity
  , cFormers :: S.Set String                   -- ^ symbols whose declared result is 𝒮
  , cSigs :: M.Map String [Ty]                 -- ^ value symbol -> classes
  , cFacts :: [(Ty, Ty)]                       -- ^ (sub, super)
  , cFactIdx :: M.Map Ty [Ty]                  -- ^ normalised sub -> its supers, in order
  , cEqs :: M.Map String Ty                    -- ^ atom -> class
  , cCoercions :: [String]
  , cCov :: S.Set String                       -- ^ the covariant class constructors: the built-in ones and those declared with (↗ C)
  , cDefined :: S.Set String
  , cOverloads :: M.Map String [String]        -- ^ human symbol -> spec symbols
  , cFree :: [(String, Maybe Int)]             -- ^ free parameter -> its domain code (0 ℂ … 6 ℕ), in declaration order
  , cProgram :: M.Map String (Ty, Int)         -- ^ name the program defines -> (its declared class, the number of its definitions)
  , cUndefined :: S.Set String                 -- ^ names the program declares and nothing defines: an error
  , cEmbedded :: [(String, Ty)]                -- ^ the symbols x‹D› built while the current statement is checked, the last first
  , cHuman :: M.Map String String              -- ^ spec symbol -> its human name (reverse doc 2), set by the program
  , cRawTaint :: S.Set String                  -- ^ program symbols whose definitions mention a free parameter (estimated before checking)
  , cTaint :: M.Map String Bool                -- ^ program symbol -> does its checked body need the value of a free parameter?
  }

emptyChecker :: Checker
emptyChecker = Checker
  { cClasses = M.fromList [("→", 2), ("𝒦", 0), ("𝒮", 0)]
  , cFormers = S.empty, cSigs = M.empty, cFacts = [], cFactIdx = M.empty, cEqs = M.empty, cCoercions = [], cCov = S.fromList cov
  , cDefined = S.empty, cOverloads = M.empty, cFree = [], cProgram = M.empty, cUndefined = S.empty, cEmbedded = [], cHuman = M.empty, cRawTaint = S.empty, cTaint = M.empty }

-- ---------------------------------------------------------------- class terms
termToType :: Term -> Check Ty
termToType t = case t of
  TVar n -> Right (if n `elem` classVars then V n else kk n)
  TApp (TVar n) as -> K n <$> mapM termToType as
  _ -> Left ("not a class expression: " ++ reprTerm t)

chain :: Ty -> ([Ty], Ty)
chain (K "→" [a, b]) = let (ps, r) = chain b in (a : ps, r)
chain t = ([], t)

mkChain :: [Ty] -> Ty -> Ty
mkChain ps r = foldr (\p acc -> K arrow [p, acc]) r ps

hasVar :: Ty -> Bool
hasVar (V _) = True
hasVar (K _ as) = any hasVar as
hasVar F = False

-- | substitute class variables; with flex, the unbound ones become the flexible class ⊥
subst :: Ty -> M.Map String Ty -> Bool -> Ty
subst t s flex = case t of
  V n -> case M.lookup n s of
    Just r -> r
    Nothing -> if flex then F else t
  K n as -> K n [subst a s flex | a <- as]
  F -> F

-- | the smallest class containing the value of a numeral written in base i-1
numClass :: String -> Ty
numClass text =
  let (bits, k) = case break (== '.') text of
        (a, []) -> (a, 0 :: Int)
        (a, _ : b) -> (a ++ b, length b)
      z = valDigits [if c == '1' then 1 else 0 | c <- reverse bits]
      den = iterate (gmul bGI) (1, 0) !! k
      n = fst den ^ (2 :: Int) + snd den ^ (2 :: Int)
      re = (fst z * fst den + snd z * snd den) % n
      im = (snd z * fst den - fst z * snd den) % n
  in if im == 0
       then (if denominator re == 1 then (if re >= 0 then kk "ℕ" else kk "ℤ") else kk "ℚ")
       else if denominator re == 1 && denominator im == 1 then kk "ℤ[i]" else kk "ℚ[i]"

-- ---------------------------------------------------------------- classes
norm :: Checker -> Ty -> Ty
norm c t = case t of
  K n [] | Just e <- M.lookup n (cEqs c) -> norm c e
  K n as -> K n (map (norm c) as)
  _ -> t

wf :: Checker -> Ty -> Check ()
wf _ (V _) = Right ()
wf _ F = Right ()
wf c (K name args) = case M.lookup name (cClasses c) of
  Nothing -> Left ("undeclared class " ++ name)
  Just k
    | k /= length args -> Left ("class " ++ name ++ " takes " ++ show k ++ " argument(s), got " ++ show (length args))
    | otherwise -> mapM_ (wf c) args

-- | the same class, where the flexible class ⊥ (an unconstrained polymorphic constant, e.g. emptydict ∶ Dict α) equals anything
flexEq :: Ty -> Ty -> Bool
flexEq x y = x == y || x == F || y == F || case (x, y) of
  (K n xs, K m ys) -> n == m && length xs == length ys && and (zipWith flexEq xs ys)
  _ -> False

leq :: Checker -> Ty -> Ty -> Bool
leq c = leqS c S.empty

leqS :: Checker -> S.Set (Ty, Ty) -> Ty -> Ty -> Bool
leqS c seen a0 b0 =
  a == b || a == F || structural || viaFacts
  where
    a = norm c a0
    b = norm c b0
    structural = case (a, b) of
      (K n as, K m bs)
        | n == m, not (null as), length as == length bs ->
            if n == arrow then leqS c seen (head bs) (head as) && leqS c seen (as !! 1) (bs !! 1)
            else if S.member n (cCov c) then and (zipWith (leqS c seen) as bs)
            else flexEq a b
      _ -> False
    viaFacts = or [ leqS c (S.insert (a, y) seen) y b | y <- M.findWithDefault [] a (cFactIdx c), not (S.member (a, y) seen) ]

-- | a and every class that contains it, by the declared subclass facts
ups :: Checker -> Ty -> [Ty]
ups c a = go [norm c a] []
  where
    go [] out = reverse out
    go (x : todo) out
      | x `elem` out = go todo out
      | otherwise = go (reverse (map (norm c) (M.findWithDefault [] x (cFactIdx c))) ++ todo) (x : out)

-- | the least class containing both a and b (e.g. ℤ[i] and ℚ give ℚ[i]); Nothing if there is none or it is not unique
join :: Checker -> Ty -> Ty -> Maybe Ty
join c a0 b0 =
  let a = norm c a0
      b = norm c b0
  in case (a, b) of
       (K n as, K m bs)
         | n == m, S.member n (cCov c), not (null as), length as == length bs ->
             let js = [ if leq c y x then Just x else if leq c x y then Just y else join c x y | (x, y) <- zip as bs ]
             in if any (== Nothing) js then Nothing else Just (K n [j | Just j <- js])
       _ ->
         let ub = ups c b
             common = [x | x <- ups c a, x `elem` ub]
             least = [x | x <- common, not (any (\d -> d /= x && leq c d x) common)]
         in case least of [l] -> Just l; _ -> Nothing

data Mode = Pos | Neg | Eq deriving Eq

flipMode :: Mode -> Mode
flipMode Pos = Neg
flipMode Neg = Pos
flipMode Eq = Eq

type Subst = M.Map String Ty

-- | match pattern p (may contain class variables) against actual class a; mode: pos (a <= p), neg (p <= a), eq
match :: Checker -> Ty -> Ty -> Subst -> Mode -> Maybe Subst
match c p0 a0 s mode =
  case p of
    V pn -> case M.lookup pn s of
      Just b
        | a == F -> Just s
        | b == F -> Just (M.insert pn a s)
        | mode == Eq -> if flexEq b a then Just s else Nothing
        | leq c a b -> Just s
        | leq c b a -> Just (if mode == Pos then M.insert pn a s else s)
        | mode == Pos -> case join c a b of
            Just j -> Just (M.insert pn j s)
            Nothing -> Nothing
        | otherwise -> Nothing
      Nothing -> Just (M.insert pn a s)
    _
      | not (hasVar p) ->
          if a == F then Just s
          else if (case mode of Pos -> leq c a p; Neg -> leq c p a; Eq -> flexEq p a) then Just s else Nothing
      | a == F -> Just s
      | otherwise ->
          let structural = case (p, a) of
                (K pn pas, K an aas)
                  | pn == an, length pas == length aas ->
                      foldM (\s' (i, (pp, aa)) ->
                               let m | pn == arrow = if i == (0 :: Int) then flipMode mode else mode
                                     | S.member pn (cCov c) = mode
                                     | otherwise = Eq
                               in match c pp aa s' m) s (zip [0 ..] (zip pas aas))
                _ -> Nothing
          in case structural of
               Just r -> Just r
               Nothing
                 | mode == Pos -> firstJust [match c p y s mode | y <- M.findWithDefault [] a (cFactIdx c)]
                 | otherwise -> Nothing
  where
    p = norm c p0
    a = norm c a0

firstJust :: [Maybe a] -> Maybe a
firstJust [] = Nothing
firstJust (Just x : _) = Just x
firstJust (Nothing : r) = firstJust r

-- | the domain code of a free parameter of class t: the first number class, in the order ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i], that contains t
domain :: Checker -> Ty -> Maybe Int
domain c t0 =
  let t = norm c t0
  in case t of
       K _ _ | not (hasVar t) ->
         case [k | (name, k) <- domains, M.member name (cClasses c), leq c t (kk name)] of
           (k : _) -> Just k
           [] -> Nothing
       _ -> Nothing

-- ---------------------------------------------------------------- free parameters
-- | the symbol of the name x that a set-builder { x in D | φ } binds
binderName :: String -> Ty -> String
binderName x d = x ++ "‹∈" ++ showType d ++ "›"

isBinder :: String -> Bool
isBinder n = "›" `isSuffixOf` n && "‹∈" `isInfixOf` n

-- | the name x of a symbol x‹D› or x‹∈D› (any other name is its own)
baseName :: String -> String
baseName n | "›" `isSuffixOf` n, (x, _ : _) <- break (== '‹') n = x
           | otherwise = n

-- | the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x)
cHumName :: Checker -> String -> String
cHumName c n = M.findWithDefault (baseName n) n (cHuman c)

checkDomain :: Checker -> Ty -> String -> Check Int
checkDomain c t what = case domain c t of
  Just k -> Right k
  Nothing -> Left (what ++ " a number class (a class below ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] — human "
                   ++ "\\NN \\ZZ \\QQ \\Z \\Q \\RR \\CC), not over " ++ showType t)

freeOver :: String
freeOver = "a free parameter ranges over"

isFree :: Checker -> String -> Bool
isFree c n = isJust (lookup n (cFree c))

-- | is the string the name of the declared symbol?  (its spec or its human name; x for x‹D›)
namesIt :: Checker -> String -> String -> Bool
namesIt c name literal = literal `elem` [name, cHumName c name, baseName name]

mismatch :: Checker -> String -> String -> String
mismatch c name f = "name mismatch: " ++ f ++ " takes the literal of the name that is declared:  " ++ f ++ " \"" ++ cHumName c (baseName name) ++ "\""

-- | is there a registered embedding of the class a in the class b — a chain of subclass facts, or one canonical coercion that loses
-- nothing (ℚ → ℝ) between two such chains?
embeds :: Checker -> Ty -> Ty -> Bool
embeds c a b = leq c a b || or [ leq c a p && leq c r b | f <- cCoercions c, coercionCost f == 1, e <- M.findWithDefault [] f (cSigs c), ([p], r) <- [chain e] ]

-- | building symbols adds to the free parameters and the classes of the checker
type Build = StateT Checker (Either String)

-- | the symbol σ(name, d) of an embedded declaration or an ascribed name: its spec name (x, or x‹D›); for the name that a set-builder
-- binds (binder) x‹∈D›, which is never a free parameter
symbol :: Bool -> String -> Ty -> Build String
symbol binder name d = do
  c <- get
  lift (wf c d)
  k <- lift (checkDomain c d freeOver)
  let same t = leq c t d && leq c d t
      new = do
        let n = if binder then binderName name d else name ++ "‹" ++ showType d ++ "›"
        modify (\s -> s { cFree = cFree s ++ [(n, Just k)], cSigs = M.insert n [d] (cSigs s), cEmbedded = (n, d) : cEmbedded s })
        return n
      -- one symbol for each name and class
      shared = [n | (n, _) <- cFree c, not (M.member n (cProgram c)), baseName n == name, isBinder n == binder, any same (take 1 (M.findWithDefault [] n (cSigs c)))]
  case M.lookup name (cProgram c) of
    Just (t, _)
      | isFree c name && same t && not binder -> return name          -- the registered parameter itself
      | not (embeds c d t) -> lift (Left ("name occupied: " ++ name ++ " is " ++ (if isFree c name then "a free parameter" else "defined")
                                          ++ " in " ++ showType t ++ ", which does not contain " ++ showType d))
    _ -> case shared of
      (n : _) -> return n
      [] -> new

-- | the raw term t with its symbols built, before any class is inferred: an ascribed name ((sym "x") in D) becomes the symbol σ(x, D),
-- and the names of an embedded declaration are replaced by their symbols in its statement — TEmbed [] φ remains, so that synth can
-- check that φ is one.  env: name -> the symbol it stands for, or Nothing where a λ or a parameter binds it
elaborate :: M.Map String (Maybe String) -> Term -> Build Term
elaborate env t = case t of
  TVar n | Just (Just s) <- M.lookup n env -> return (TVar s)
  TApp f as -> TApp <$> elaborate env f <*> mapM (elaborate env) as
  TLam ps b -> TLam ps <$> elaborate (M.union (M.fromList [(n, Nothing) | (n, _) <- ps]) env) b
  TEmbed names b -> do
    m <- foldM (\m (n, d) -> do
                  when (M.member n m) $ lift (Left ("name occupied: the embedded declaration names " ++ n ++ " twice"))
                  s <- symbol binder n d
                  return (M.insert n (Just s) m)) M.empty names
    TEmbed [] <$> elaborate (M.union m env) b
    where binder = case (names, b) of
            ([(n, _)], TApp (TVar f) (TVar x : _)) -> f `elem` ["setb", "hum:setb"] && x == n
            _ -> False
  TAsc e d -> do
    c <- get
    case appliedTo e "sym" of
      Just a | not (M.member "sym" env), norm c d /= kk "Param" -> case strLiteral a of
        Nothing -> lift (Left "name mismatch: the name of a symbol is written as a string literal:  (sym \"x\") in <class>")
        Just n -> TVar <$> symbol False n d
      _ -> (`TAsc` d) <$> elaborate env e
  _ -> return t

-- | every use of `unknown` in the definition of `name` names it by its literal
placeholders :: Checker -> String -> Term -> Check ()
placeholders c name t
  | Just a <- appliedTo t "unknown" = unless (maybe False (namesIt c name) (strLiteral a)) bad
  | otherwise = case t of
      TVar "unknown" -> bad
      TApp f as -> placeholders c name f >> forM_ as (placeholders c name)
      TLam _ b -> placeholders c name b
      TQuote b _ -> placeholders c name b
      _ -> Right ()
  where bad = Left (mismatch c name "unknown")

-- | is `name` a free parameter, or a program symbol whose value needs the value of one?
needsFree :: Checker -> String -> Bool
needsFree c name
  | isFree c name = True
  | otherwise = case M.lookup name (cTaint c) of
      Just b -> b
      Nothing -> S.member name (cRawTaint c)

-- | does the (checked) term t mention a free parameter (or a symbol that needs one) — outside quoted statements?
mentions :: Checker -> Term -> S.Set String -> Bool
mentions c t bound = case t of
  TVar n -> not (S.member n bound) && needsFree c n
  TApp f as -> mentions c f bound || any (\a -> mentions c a bound) as
  TLam ps b -> mentions c b (S.union bound (S.fromList (map fst ps)))
  _ -> False

isProp :: Checker -> Ty -> Bool
isProp c t = norm c t == propTy

-- ---------------------------------------------------------------- declarations and facts
declare :: Checker -> String -> Ty -> Check Checker
declare c name t =
  let (ps, r) = chain t
  in if r == kk "𝒦"
       then if any (/= kk "𝒦") ps then Left (name ++ ": a class constructor takes classes only")
            else Right c { cClasses = M.insert name (length ps) (cClasses c) }
       else if r == kk "𝒮" then Right c { cFormers = S.insert name (cFormers c) }
       else do
         wf c t
         let old = M.findWithDefault [] name (cSigs c)
             new = if t `elem` old then old else old ++ [t]
         Right c { cSigs = M.insert name new (cSigs c) }

reindex :: Checker -> Checker
reindex c = c { cFactIdx = M.fromListWith (++) [(norm c x, [y]) | (x, y) <- reverse (cFacts c)] }

fact :: Checker -> Term -> Check Checker
fact c term = case term of
  TApp (TVar h) args | S.member h (cFormers c) ->
    case h of
      "⊆" -> do
        a <- termToType (args !! 0)
        b <- termToType (args !! 1)
        wf c a
        wf c b
        Right (reindex c { cFacts = cFacts c ++ [(a, b)] })
      "≣" -> do
        a <- termToType (args !! 0)
        b <- termToType (args !! 1)
        wf c a
        wf c b
        case a of
          K n [] -> Right (reindex c { cEqs = M.insert n b (cEqs c) })
          _ -> throwParse "class equation: left side must be an atomic class"
      "↗" -> case args of
        (TVar n : _) ->
          if M.findWithDefault 0 n (cClasses c) >= 1 then Right c { cCov = S.insert n (cCov c) }
          else Left ("covariant: " ++ n ++ " is not a class constructor")
        _ -> Left "covariant:  is not a class constructor"
      "↪" -> case args of
        (TVar f : _) ->
          if M.member f (cSigs c) then Right c { cCoercions = cCoercions c ++ [f] }
          else Left ("coercion " ++ f ++ " is not declared")
        _ -> Left "coercion  is not declared"
      _ -> Left ("unknown statement " ++ h)
  _ -> Left ("not a declared statement: " ++ reprTerm term)

-- ---------------------------------------------------------------- terms
-- | candidate (symbol, class) pairs for a head symbol
entriesFor :: Checker -> String -> Check [(String, Ty)]
entriesFor c hd = do
  let names = M.findWithDefault [hd] hd (cOverloads c)
  fmap concat (mapM (\n -> case M.lookup n (cSigs c) of
                            Nothing -> Left ("undeclared symbol " ++ n)
                            Just es -> Right [(n, e) | e <- es]) names)

-- | apply a class `entry` to args [(class, term)].  -> (result class, new args, cost) or Nothing
tryApply :: Checker -> Ty -> [(Ty, Term)] -> Maybe (Ty, [Term], Int)
tryApply c entry args0 = go entry args0 M.empty 0 []
  where
    go t [] s cost new = Just (subst t s True, reverse new, cost)
    go t ((aTy, term) : rest) s cost new =
      case norm c t of
        K "→" [p, r] ->
          case match c p aTy s Pos of
            Just s' -> go r rest s' cost (term : new)
            Nothing ->
              case bestCoercion p aTy s of
                Nothing -> Nothing
                Just (cname, s1) -> go r rest s1 (cost + coercionCost cname) (TApp (TVar cname) [term] : new)
        _ -> Nothing
    bestCoercion p aTy s = pick Nothing
      [ (cn, cr, s1)
      | cn <- cCoercions c, ce <- M.findWithDefault [] cn (cSigs c)
      , let (cps, cr) = chain ce, length cps == 1
      , leq c aTy (head cps)
      , Just s1 <- [match c p (subst cr M.empty False) s Pos] ]
    pick best [] = fmap (\(cn, _, s1) -> (cn, s1)) best
    pick Nothing (x : xs) = pick (Just x) xs
    pick (Just b@(_, bcr, _)) (x@(_, cr, _) : xs) = pick (Just (if leq c cr bcr then x else b)) xs

resolveApp :: Checker -> String -> [(Ty, Term)] -> String -> Check (String, Ty, [Term])
resolveApp c hd args label = do
  ents <- entriesFor c hd
  let cands = [(name, entry, r) | (name, entry) <- ents, Just r <- [tryApply c entry args]]
      cost (_, _, (_, _, k)) = k
  when (null cands) $
    Left ("no declaration of " ++ label ++ " accepts (" ++ commaSep [showType (fst a) | a <- args]
          ++ ");  candidates: " ++ commaSep [n ++ " ∶ " ++ showType e | (n, e) <- ents])
  let mn = minimum (map cost cands)
      cands' = [x | x <- cands, cost x == mn]
      moreSpecific (_, e1, _) (_, e2, _) =
        let (p1, _) = chain e1
            (p2, _) = chain e2
            n = minimum [length args, length p1, length p2]
        in and (zipWith (leq c) (take n p1) (take n p2))
      best = [x | x <- cands', all (moreSpecific x) cands']
      pool = if null best then cands' else best
      sig (name, _, (rt, _, _)) = (name, rt)
  when (length best /= 1 && length (nub (map sig pool)) /= 1) $
    Left ("ambiguous use of " ++ label ++ ": " ++ semiSep [n ++ " ∶ " ++ showType e | (n, e, _) <- cands'])
  let (name, _, (rt, new, _)) = head pool
  Right (name, rt, new)

commaSep, semiSep :: [String] -> String
commaSep = foldr1' ", "
semiSep = foldr1' "; "

foldr1' :: String -> [String] -> String
foldr1' _ [] = ""
foldr1' sep xs = foldr1 (\a b -> a ++ sep ++ b) xs

synth :: Checker -> Loc -> Term -> Check (Ty, Term)
synth c loc t = case t of
  TNum s -> Right (numClass s, t)
  TChr _ -> Right (kk "𝕮", t)
  TStr _ -> Right (kk "𝕊", t)
  TVar n -> case locLookup n loc of
    Just ty -> Right (ty, t)
    Nothing -> do
      ents <- entriesFor c n
      case ents of
        [(name, e)] -> Right (subst e M.empty True, TVar name)
        _ -> Left (n ++ " is overloaded (" ++ show (length ents) ++ " declarations): use it applied to arguments")
  TAsc e ty -> do
    wf c ty
    (got, term) <- synth c loc e
    case fit c term got ty of
      Just fixed -> Right (ty, fixed)
      Nothing -> Left ("ascription: a term of class " ++ showType got ++ " is not in " ++ showType ty)
  TLam ps body -> do
    (loc2, ptys) <- foldM (\(l, acc) (n, mty) -> case mty of
                              Nothing -> Left ("binder " ++ n ++ " has no class: write (" ++ n ++ " ∶ class ↦ …)")
                              Just ty -> do wf c ty; Right (locInsert n ty l, acc ++ [ty])) (loc, []) ps
    (rt, body') <- synth c loc2 body
    Right (mkChain ptys rt, TLam ps body')
  TQuote _ _ -> Right (propTy, t)
  TEmbed _ e -> do                       -- what elaborate leaves of [{…}] φ
    (k, body) <- synth c loc e
    unless (norm c k `elem` [propTy, boolTy] || isJust (setElem c k)) $
      Left ("an embedded declaration stands in front of a statement or a set, not of a term of class " ++ showType k)
    Right (k, body)
  TApp f as | TVar h <- f, h `elem` ("hum:enum" : enums), not (locMember h loc) -> enumeration c loc as >>= maybe (application f as) Right
            | otherwise -> application f as
 where
  application f as = do
    args <- mapM (synth c loc) as
    case f of
      TVar h | not (locMember h loc) -> do
        found <- case resolveApp c h args h of
          Left e -> maybe (Left e) (\joined -> resolveApp c h joined h) <$> joinSets c h args
          ok -> Right ok
        case found of
          Left e
            | h `elem` ["setb", "hum:setb"], [_, (k, _)] <- args -> Left ("the condition of a set is a statement, not a term of class " ++ showType k)
            | otherwise -> joinList c loc t >>= maybe (Left e) Right
          Right (name, rt, new) -> statement c loc name rt new
      _ -> do
        (ft, fterm) <- synth c loc f
        case tryApply c ft args of
          Nothing -> Left ("cannot apply a function of class " ++ showType ft ++ " to (" ++ commaSep [showType (fst a) | a <- args] ++ ")")
          Just (r, new, _) -> Right (r, TApp fterm new)

-- | the checked application (name new…) of class rt — marked as a quoted statement (class Ω), or as a set, when it is one
statement :: Checker -> Loc -> String -> Ty -> [Term] -> Check (Ty, Term)
statement c loc name0 rt new
  | name `elem` sets || (isJust el && M.member name (cProgram c)) = do      -- a set is its code, simplified as a statement is
      when (name == "setb" && not (symbolFirst new)) $ Left "the first part of a set-builder is a symbol:  { x in <Class> | statement }"
      case el of
        Just d | d /= F -> () <$ checkDomain c d "a set has its elements in"
        _ -> Right ()
      Right (rt, TQuote (TApp (TVar name) new) loc)
  | otherwise = Right (relation c loc name rt new)
  where
    el = setElem c rt
    name = if name0 `elem` enums then enumName c el else name0
    symbolFirst (TVar x : _) = isFree c x && not (locMember x loc)
    symbolFirst _ = False

-- | the symbol of an enumeration of elements of class d: elements of ℝ and ℝ[i] are compared by ≐ᴿ
enumName :: Checker -> Maybe Ty -> String
enumName c (Just d) | d /= F, not (leq c d numTy) = "enumᴿ"
enumName _ _ = "enum"

-- | one class D that all the parts (class of its elements, class, term) of a set term fit, and the terms made to fit; Nothing when there is
-- none.  The candidates are the classes of the parts, in their order, and the least class that contains them all.
common :: Checker -> [(Ty, Ty, Term)] -> Maybe (Ty, [Term])
common c els = firstJust [(,) d <$> mapM (fitTo d) els | d <- ds ++ maybe [] (: []) whole]
  where
    ds = nub [d | (d, _, _) <- els, d /= F]
    whole = case ds of
      [] -> Nothing
      (d : rest) -> foldM (join c) d rest
    fitTo d (_, k, x) = fit c x k (if isJust (setElem c k) then setOf d else d)

-- | the arguments of an operation on sets (α ∈ S, S ∪ T, …) made to have one class of elements, those of a function with one declaration
-- made to fit its classes; Nothing when no argument is a set, or that is not possible
joinSets :: Checker -> String -> [(Ty, Term)] -> Check (Maybe [(Ty, Term)])
joinSets c hd args
  | not (any (isJust . setElem c . fst) args) = Right Nothing
  | otherwise = do
      ents <- entriesFor c hd
      Right (if any ((`elem` sets) . fst) ents then widened else function ents)
  where
    widened = do
      (d, new) <- common c [(maybe (norm c k) id (setElem c k), k, x) | (k, x) <- args]
      Just [(if isJust (setElem c k) then setOf d else d, x) | ((k, _), x) <- zip args new]
    function [(_, e)]
      | length ps == length args, not (any hasVar ps) = mapM (\((k, x), p) -> (,) p <$> fit c x k p) (zip args ps)
      where ps = take (length args) (fst (chain e))
    function _ = Nothing

-- | { a, b, … } whose elements meet in one class; Nothing for a list that is not written out
enumeration :: Checker -> Loc -> [Term] -> Check (Maybe (Ty, Term))
enumeration c loc [list] = do
  (items, tl) <- collect list
  if null items || tl `notElem` [TVar "⊘", TVar "hum:nil"] then Right Nothing
    else case common c [(norm c k, k, x) | (k, x) <- items] of
      Nothing -> Left ("the elements of a set have one class, not " ++ commaSep [showType k | (k, _) <- items])
      Just (d, new) -> Just <$> statement c loc "enum" (setOf d) [foldr (\x l -> TApp (TVar "∷") [x, l]) (TVar "⊘") new]
  where
    collect tm = case tm of
      TApp (TVar h) [x, rest] | h `elem` ["∷", "hum:cons"], not (locMember h loc) -> do
        el <- synth c loc x
        (els, tl) <- collect rest
        Right (el : els, tl)
      _ -> Right ([], tm)
enumeration _ _ _ = Right Nothing

-- | the checked application (name new…) of class rt that is not a set
relation :: Checker -> Loc -> String -> Ty -> [Term] -> (Ty, Term)
relation c loc name rt new
  | name `elem` relR && length new == 2 = (propTy, TQuote app loc)
  | name `elem` map fst connO && isProp c rt = (propTy, TQuote app loc)
  | (r == propTy || r == boolTy) && any (\a -> mentions c a bound) new = (propTy, TQuote app loc)
  | otherwise = (rt, app)
  where
    app = TApp (TVar name) new
    bound = S.fromList (locNames loc)
    r = norm c rt

-- | a cons chain (a list literal) whose elements are truth values and statements is a list of statements: the truth values are
-- made statements (prop); one whose elements are sets is a list of sets with one class of elements.  Nothing when neither is the case.
joinList :: Checker -> Loc -> Term -> Check (Maybe (Ty, Term))
joinList c loc t =
  let (items, tl) = collect t []
  in if null items || not (M.member "∷" (cSigs c)) then Right Nothing
     else do
       el <- mapM (synth c loc) items
       (tc, tt) <- synth c loc tl
       let listProp = K "𝔏" [propTy]
           setsIn = [(d, k, x) | (k, x) <- el, Just d <- [setElem c k]]
       if tt == TVar "⊘" && length setsIn == length el
         then Right (fmap (\(d, new) -> (K "𝔏" [setOf d], foldr (\x l -> TApp (TVar "∷") [x, l]) tt new)) (common c setsIn))
       else if not (any (isProp c . fst) el || norm c tc == listProp) || not (leq c tc listProp)
         then Right Nothing
         else Right (build (reverse el) tt)
  where
    collect tm acc = case tm of
      TApp (TVar h) [x, rest] | h `elem` ["∷", "hum:cons"], not (locMember h loc) -> collect rest (acc ++ [x])
      _ -> (acc, tm)
    build [] out = Just (K "𝔏" [propTy], out)
    build ((cl, x) : rest) out
      | isProp c cl = build rest (TApp (TVar "∷") [x, out])
      | leq c cl boolTy = build rest (TApp (TVar "∷") [TApp (TVar "prop") [x], out])
      | otherwise = Nothing

-- | term (of class got) made to fit the class want: as it is, through one coercion, element by element for a list or pair
-- literal, or — for a λ — by fitting its body.  Nothing when it does not fit.
fit :: Checker -> Term -> Ty -> Ty -> Maybe Term
fit c term got want
  | leq c got want = Just term
  | Just fixed <- viaCoercion = Just fixed
  | TQuote (TApp (TVar h) xs) l <- term, Just ge <- setElem c g, Just we <- setElem c w, h `elem` sets, h /= "setb" =       -- {a, b, …} and the operations on sets: each element made to fit
      let to d = if h `elem` enums then K "𝔏" [d] else setOf d
          name = if h `elem` enums then enumName c (Just we) else h
      in (\new -> TQuote (TApp (TVar name) new) l) <$> mapM (\x -> fit c x (to ge) (to we)) xs
  | term == TVar "⊘", K "𝔏" _ <- w = Just term
  | Just r <- literal = Just r
  | Just r <- lambda = Just r
  | otherwise = Nothing
  where
    g = norm c got
    w = norm c want
    viaCoercion = case [ TApp (TVar cn) [term]
                       | cn <- cCoercions c, ce <- M.findWithDefault [] cn (cSigs c)
                       , let (cps, cr) = chain ce, length cps == 1, leq c got (head cps), leq c cr want ] of
      [] -> Nothing
      xs -> Just (last xs)
    literal = case (term, g, w) of
      (TApp (TVar h) [a, b], K gn gargs, K wn wargs)
        | gn == wn ->
            let consCase = if h == "∷" && gn == "𝔏"
                  then do h' <- fit c a (head gargs) (head wargs)
                          t' <- fit c b got want
                          Just (TApp (TVar "∷") [h', t'])
                  else Nothing
                pairCase = if h == "⊗" && gn == "𝔓"
                  then do x <- fit c a (gargs !! 0) (wargs !! 0)
                          y <- fit c b (gargs !! 1) (wargs !! 1)
                          Just (TApp (TVar "⊗") [x, y])
                  else Nothing
            in case consCase of Just r -> Just r; Nothing -> pairCase
      _ -> Nothing
    lambda = case term of
      TLam ps b ->
        let n = length ps
            (pg, rg) = chain g
            (pw, rw) = chain w
        in if length pg >= n && length pw >= n && and (zipWith (\x y -> leq c y x) (take n pg) (take n pw))
             then fmap (TLam ps) (fit c b (mkChain (drop n pg) rg) (mkChain (drop n pw) rw))
             else Nothing
      _ -> Nothing

-- | after checking: which program symbols need the value of a free parameter (the least fixed point over their checked bodies)
settleTaint :: Checker -> [(String, [String], Term)] -> Checker
settleTaint c0 defs0 = go c0 { cTaint = M.fromList [(n, False) | (n, _, _) <- defs] }
  where
    defs = [d | d@(n, _, _) <- defs0, not (isFree c0 n)]
    go c =
      let (c', changed) = foldl step (c, False) defs
          step (cc, ch) (n, ps, body)
            | not (M.findWithDefault False n (cTaint cc)) && mentions cc body (S.fromList ps) = (cc { cTaint = M.insert n True (cTaint cc) }, True)
            | otherwise = (cc, ch)
      in if changed then go c' else c'

-- ---------------------------------------------------------------- statements
-- | check one statement; returns the checker as it stands afterwards (also after an error: the effects Python's checker has
-- before it raises are kept) and the resolved statement
checkStatement :: Checker -> Stmt -> Bool -> (Checker, Check Stmt)
checkStatement c st trusted = case st of
  Decl name ty -> case declare c name ty of
    Left e -> (c, Left e)
    Right c1
      | not trusted, S.member name (cUndefined c1) ->
          let h = cHumName c1 name
          in (c1, Left (name ++ " is declared and never defined; every declaration needs a definition:  sym \"" ++ h ++ "\"  makes it a free "
                        ++ "parameter, unknown \"" ++ h ++ "\" a placeholder"))
      | not trusted, isFree c1 name, maybe 1 snd (M.lookup name (cProgram c1)) <= 1 ->        -- (a second definition reports  name occupied)
          if length (M.findWithDefault [] name (cSigs c1)) > 1
            then (c1, Left (name ++ " is a free parameter, and a free parameter has one class"))
            else case checkDomain c1 ty freeOver of
              Left e -> (c1, Left e)
              Right k -> (c1 { cFree = [(n, if n == name then Just k else v) | (n, v) <- cFree c1] }, Right st)
      | otherwise -> (c1, Right st)
  Fact t -> case fact c t of
    Left e -> (c, Left e)
    Right c1 -> (c1, Right st)
  Def name params body
    | S.member name (cDefined c) ->
        (c, Left (if isFree c name then "name occupied: " ++ name ++ " is a free parameter of the project, or already defined, and is defined again"
                  else name ++ " is defined twice"))
    | not (M.member name (cSigs c)) ->
        (c, Left (name ++ " is defined before it is declared:  write  " ++ name ++ " ∶ <class>  first"))
    | otherwise ->
        let c1 = c { cDefined = S.insert name (cDefined c) }
        in if trusted then (c1, Right st)
           else case (lookup name (cFree c1), appliedTo body "sym") of
             (Just k, Just a)                            -- x ≔ (sym "x"): x is bound to the symbol σ(x, its class)
               | not (null params), isJust k -> (c1, Left (name ++ " is a free parameter, and a free parameter takes no parameters"))
               | Just l <- strLiteral a, namesIt c1 name l -> (c1, Right (Def name [] (TApp (TVar "sym") [TStr l])))
               | otherwise -> (c1, Left (mismatch c1 name "sym"))
             _ -> case runStateT (elaborate (M.fromList [(p, Nothing) | p <- params]) body) c1 of
               Left e -> (c1, Left e)
               Right (body', c2) -> loop body' c2 (M.findWithDefault [] name (cSigs c2)) Nothing
      where
        loop _ cc [] out = (cc, maybe (Left "no declaration") Right out)
        loop bodyE cc (entry : rest) out =
          case checkEntry bodyE cc entry of
            Left e -> (cc, Left e)
            Right newbody -> case out of
              Nothing ->
                let cc' = cc { cTaint = M.insert name (mentions cc newbody (S.fromList params)) (cTaint cc) }
                in case placeholders cc name newbody of
                     Left e -> (cc', Left e)
                     Right () -> loop bodyE cc' rest (Just (Def name params newbody))
              Just _ -> loop bodyE cc rest out
        checkEntry bodyE cc entry = do
          let (ps, r) = chain entry
          when (length params > length ps) $
            Left (name ++ " has " ++ show (length params) ++ " parameters but its class " ++ showType entry ++ " has only " ++ show (length ps))
          let loc = foldl (\l (p, i) -> locInsert p (ps !! i) l) [] (zip params [0 ..])
              want = mkChain (drop (length params) ps) r
          (got, newbody) <- synth cc loc bodyE
          case fit cc newbody got want of
            Nothing | norm cc got == kk "Param", isJust (domain cc want) -> Left (mismatch cc name "sym")
            Nothing -> Left (name ++ ": the body has class " ++ showType got ++ " but " ++ showType want ++ " was declared")
            Just fixed -> Right fixed
