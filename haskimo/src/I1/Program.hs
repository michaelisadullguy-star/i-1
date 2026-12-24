-- | Program.hs -- loader / driver for i-1 programs (port of pymo/imo.py).
--
-- A file is read in the notation chosen by its extension (x.bin.imo, x.hum.imo, x.imo = spec) or by section headers
-- (@bin  @spec  @hum on a line of their own).  Every section is translated to spec statements, the whole program is
-- checked by the class checker, and the definitions are run by the evaluator (lazy, call-by-need).
--
-- A symbol that the program defines by  (sym "x")  is a FREE PARAMETER (docs/predicates.md §2): its class must be a number class, a
-- statement about it is simplified by lib/solve.imo, and its value cannot be demanded (DemandError).  A symbol defined by  (unknown "x")
-- is a placeholder: demanding it ends the run with  x unknown  (PlaceholderError).
module I1.Program
  ( Program(..), newProgram, addText, addFile, checkProgram, buildProgram, loadProgram
  , userStatements, specText, binText, localTable, humName, pval, missingOf, SourceFile(..)
  ) where

import Control.Monad.State.Strict (runState)
import Data.List (elemIndex, isInfixOf, isPrefixOf, nub, sortOn)
import qualified Data.Map.Strict as M
import Data.Maybe (fromMaybe)
import qualified Data.Set as S
import System.Directory (doesFileExist)
import I1.Base
import I1.Core
import I1.Data
import I1.Hum
import I1.Layers
import I1.Quote
import I1.Syntax
import I1.Types

data Program = Program
  { pDoc1 :: Doc1
  , pDoc2 :: Doc2
  , pHum :: Hum
  , pStatements :: [(FilePath, Stmt, Bool)]       -- ^ file, statement, trusted
  , pChecker :: Checker
  , pResolved :: [Maybe Stmt]                      -- ^ aligned with pStatements (Nothing: the statement had an error)
  , pErrors :: [(FilePath, String, String)]       -- ^ file, what, message
  , pNotationOf :: M.Map String String            -- ^ defined symbol -> the notation of the section that defines it
  , pOutMode :: Maybe String                      -- ^ set by an  @out bin|spec|hum  line
  , pMachine :: Maybe Machine
  }

-- | a source file: its path and its text
data SourceFile = SourceFile FilePath String

newProgram :: Program
newProgram =
  let d1 = doc1Parse doc1Text
      d2 = doc2Remap d1 (doc2Parse doc2Text)
  in Program { pDoc1 = d1, pDoc2 = d2, pHum = mkHum d2, pStatements = []
             , pChecker = emptyChecker { cOverloads = doc2OverloadTable d2, cHuman = human d2 }
             , pResolved = [], pErrors = [], pNotationOf = M.empty, pOutMode = Nothing, pMachine = Nothing }

-- | spec symbol -> its human name (reverse doc 2: the first entry that has it on its right)
human :: Doc2 -> M.Map String String
human d2 = M.fromListWith (\_ old -> old)
  [ (x, eHum e) | e <- d2Entries d2, eRole e `elem` ["value", "infixl", "infixr", "infix", "prefix"], x <- eRhs e ]

-- | add the text of a file (or of a string) in the given default notation
addText :: Program -> String -> FilePath -> Bool -> String -> Program
addText p text name trusted notation =
  let ls = splitOn "\n" text
      (outMode, lsRev) = foldl scan (pOutMode p, []) ls
      scan (m, acc) ln = case words ln of
        ["@out", w] | w `elem` ["bin", "spec", "hum"] -> (Just w, "" : acc)
                    | otherwise -> throwParse (name ++ ": @out takes bin, spec or hum, not " ++ w)
        _ -> (m, ln : acc)
      ls' = reverse lsRev
      text' = case ls' of
        [] -> ""
        _ -> foldr1 (\a b -> a ++ "\n" ++ b) ls'
      sections = splitSections text' notation
      step prog (mode, chunk) =
        let sts = case mode of
              "spec" -> parseStatements chunk
              "bin" -> parseStatements (binToSpecText chunk (pDoc1 prog))
              _ -> humStatements (pHum prog) chunk
            added = [(name, st, trusted) | st <- sts]
            notes = [(n, mode) | not trusted, Def n _ _ <- sts]
        in prog { pStatements = pStatements prog ++ added
                , pNotationOf = foldl (\m (n, md) -> M.insert n md m) (pNotationOf prog) notes }
  in foldl step p { pOutMode = outMode } sections

-- | add a file; a bin program brings its local symbol table (x.sbl next to x.bin.imo)
addFile :: Program -> SourceFile -> Bool -> IO Program
addFile p (SourceFile path text) trusted = do
  let local = replaceAll ".spec" "" (replaceAll ".hum" "" (replaceAll ".bin" "" (beforeLastImo path))) ++ ".sbl"
      usesBin = defaultNotation path == "bin" || "\n@bin" `isInfixOf` ('\n' : text)
  p1 <- if not usesBin then return p else do
    ex <- doesFileExist local
    if not ex then return p else do
      tbl <- readUtf8 local
      return (foldl (addLocal local) p (splitOn "\n" tbl))
  return (addText p1 text path trusted (defaultNotation path))
  where
    beforeLastImo s = case [k | k <- [0 .. length s - 4], ".imo" `isPrefixOf` drop k s] of
      [] -> s
      ks -> take (last ks) s
    addLocal local prog line
      | " := " `isInfixOf` line && take 1 line /= "⍝" =
          case splitOn " := " line of
            [a0, b0] ->
              let a = strip a0
                  b = strip b0
                  d = pDoc1 prog
              in if M.member a (dS2B d) then prog
                 else case M.lookup b (dB2S d) of
                   Just other -> throwParse (basename local ++ ": local code " ++ b ++ " for " ++ a ++ " is already doc 1's code for " ++ other
                                             ++ " (doc 1 grew: regenerate the local table with  i1.py translate … --to bin)")
                   Nothing -> prog { pDoc1 = doc1AddLocal d a b }
            _ -> throwParse ("bad line in " ++ basename local)
      | otherwise = prog

-- ---------------------------------------------------------------- checking
checkProgram :: Program -> Program
checkProgram p0 =
  let c0 = freeOf stmtsIn (pChecker p0)
      stmtsIn = [x | x@(f, _, _) <- pStatements p0, f `notElem` [quoteF, embedF]]
      (cEnd, rev) = foldl step (c0, []) stmtsIn
      step (c, acc) x@(_, st, trusted) =
        let (c', r) = checkStatement c st trusted
        in if null (cEmbedded c') then (c', (r, x) : acc)
           else                                          -- the symbols of its embedded declarations are declared in front of it
             let new = [ (Right s, (embedF, s, False)) | (n, d) <- cEmbedded c', s <- [Def n [] (TApp (TVar "sym") [TStr (baseName n)]), Decl n d] ]
             in (c' { cEmbedded = [] }, (r, x) : new ++ acc)
      results = reverse rev
      stmts0 = map snd results
      resolved = [either (const Nothing) Just r | (r, _) <- results]
      errors = [ (f, what st, e) | (Left e, (f, st, _)) <- results ]
      -- the free parameters in declaration order
      decls = nubOrd [n | (_, Decl n _, _) <- stmts0, isFree cEnd n]
      cFinal = cEnd { cFree = sortOn (\(n, _) -> fromMaybe maxBound (elemIndex n decls)) (cFree cEnd) }
      what st = case st of
        Def n _ _ -> n
        Decl n _ -> n
        _ -> ppStatement st
      defsForTaint = [ (n, ps, b) | ((_, _, t), Just (Def n ps b)) <- zip stmts0 resolved, not t ]
      c1 = settleTaint cFinal defsForTaint
      p1 = groundMain p0 { pStatements = stmts0, pChecker = c1, pResolved = resolved, pErrors = errors }
  in if not (null (pErrors p1)) then p1
     else
       let p2 = codesOf p1
       in if any (\r -> case r of Just (Def _ _ b) -> hasQuote b; _ -> False) (pResolved p2) then quoteProgram p2 else p2

-- | before checking: what the program defines, which of its names are free parameters (defined by sym, of a class other than Param),
-- which it declares and never defines, and a first estimate of which definitions need the value of a free parameter
freeOf :: [(FilePath, Stmt, Bool)] -> Checker -> Checker
freeOf stmts c =
  let defined = S.fromList [n | (_, Def n _ _, _) <- stmts]
      classes = M.fromListWith (\_ old -> old) [(n, ty) | (_, Decl n ty, False) <- stmts]       -- the first declaration of a name counts
      isClassOrStmt ty = snd (chain ty) `elem` [K "𝒦" [], K "𝒮" []]
      user = [(n, ps, b) | (_, Def n ps b, False) <- stmts]
      userNames = S.fromList [n | (n, _, _) <- user]
      library = [(n, ps, b) | (_, Def n ps b, True) <- stmts, S.member n userNames]     -- the definition of a library name counts: the program's is then its second
      bySym = S.fromList [n | (n, _, b) <- user, Just _ <- [appliedTo b "sym"]]
      free = [n | n <- nubOrd [n | (_, Decl n _, False) <- stmts], S.member n bySym, M.lookup n classes /= Just (kk "Param")]
      refs t bound = case t of
        TVar n -> if S.member n bound then S.empty else S.fromList (M.findWithDefault [n] n (cOverloads c))
        TApp f as -> S.unions (refs f bound : [refs a bound | a <- as])
        TLam ps b -> refs b (S.union bound (S.fromList (map fst ps)))
        TAsc e ty -> S.union (S.fromList [symbolG | Just _ <- [appliedTo e "sym"], ty /= kk "Param"]) (refs e bound)
        TEmbed ns b -> refs b (S.union bound (S.fromList (map fst ns)))
        _ -> S.empty
      uses = M.fromList [(n, refs b (S.fromList ps)) | (n, ps, b) <- user]
      grow tainted =
        let new = [n | (n, u) <- M.toList uses, not (S.member n tainted), not (S.null (S.intersection u tainted))]
        in if null new then tainted else grow (S.union tainted (S.fromList new))
      tainted = grow (S.fromList (symbolG : free))
  in c { cFree = [(n, Nothing) | n <- free]
       , cProgram = M.fromListWith (\(_, k) (t, m) -> (t, m + k)) [(n, (t, 1)) | (n, _, _) <- user ++ library, Just t <- [M.lookup n classes]]
       , cUndefined = S.fromList [n | (_, Decl n ty, False) <- stmts, not (S.member n defined), not (isClassOrStmt ty)]
       , cEmbedded = []
       , cRawTaint = S.difference tainted (S.fromList free)
       , cTaint = M.empty }

-- | stands for an ascribed name in the estimate of freeOf
symbolG :: String
symbolG = "((sym …) in …)"

-- | the 'files' of the statements the checker adds: the table of definitions, the symbols of embedded declarations
quoteF, embedF :: FilePath
quoteF = "<quote>"
embedF = "<embed>"

-- | main is evaluated, so its value may not need that of a free parameter (docs/spec, Definition 13.3): a main about one is a
-- statement.  The error names the first free parameter that its value needs.
groundMain :: Program -> Program
groundMain p
  | not (null (pErrors p)) || M.lookup "main" (cTaint c) /= Just True = p
  | otherwise = p { pErrors = [(file, "main", msg)] }
  where
    c = pChecker p
    defs = M.fromList [(n, (ps, b)) | ((_, _, False), Just (Def n ps b)) <- zip (pStatements p) (pResolved p)]
    file = head ([f | (f, Def "main" _ _, False) <- pStatements p] ++ [""])
    msg = "its value needs the free parameter " ++ cHumName c (search S.empty (enter "main")) ++ ", which has no value: a main about a free parameter "
          ++ "is a statement (class Prop), not a " ++ concatMap showType (take 1 (M.findWithDefault [] "main" (cSigs c)))
    enter n = [(b, S.fromList ps) | Just (ps, b) <- [M.lookup n defs]]
    search _ [] = ""
    search seen ((t, bound) : todo) = case t of
      TVar n | not (S.member n bound), not (S.member n seen) ->
        if isFree c n then n
        else search (S.insert n seen) (todo ++ (if M.lookup n (cTaint c) == Just True then enter n else []))
      TApp f as -> search seen (todo ++ [(x, bound) | x <- f : as])
      TLam ps b -> search seen (todo ++ [(b, S.union bound (S.fromList (map fst ps)))])
      _ -> search seen todo

nubOrd :: [String] -> [String]
nubOrd = go S.empty
  where go _ [] = []
        go seen (x : xs) | S.member x seen = go seen xs
                         | otherwise = x : go (S.insert x seen) xs

-- | program-local codes (doc 1 format) for the program's own symbols, assigned when the program is checked and in a fixed order
codesOf :: Program -> Program
codesOf p =
  let c = pChecker p
      order = map fst (cFree c)
              ++ [n | (_, Decl n _, False) <- pStatements p, n /= envName, M.member n (cSigs c)]
      d = foldl (\dd n -> fst (doc1Code dd n True)) (pDoc1 p) order
  in p { pDoc1 = d }

-- | replace every statement φ by  simplify′ ε⌜⌝ ⌜φ⌝  and add the table of definitions
quoteProgram :: Program -> Program
quoteProgram p =
  let c = pChecker p
      (qr, d1) = mkQuoter c (zip [t | (_, _, t) <- pStatements p] (pResolved p)) (pDoc1 p)
      action = do
        rs <- mapM (\r -> case r of
                       Just (Def n ps b) | hasQuote b -> do b' <- quoteReplace qr b; return (Just (Def n ps b'))
                       _ -> return r) (pResolved p)
        tab <- quoteTable qr
        return (rs, tab)
      ((resolved', tab), st) = runState action (QS d1 [])
      d2 = sDoc st
      envTy = K "𝔏" [K "𝔓" [K "𝔇" [], K "𝔔" []]]
      c' = either (error "quote: ε⌜⌝ declaration") id (declare c envName envTy)
      at = length (takeWhile (\(_, _, t) -> t) (pStatements p))
      declSt = Decl envName envTy
      defSt = Def envName [] tab
      stmts' = take at (pStatements p) ++ [(quoteF, declSt, False), (quoteF, defSt, False)] ++ drop at (pStatements p)
      res' = take at resolved' ++ [Just declSt, Just defSt] ++ drop at resolved'
  in p { pDoc1 = d2, pChecker = c', pStatements = stmts', pResolved = res' }

-- ---------------------------------------------------------------- building
userStatements :: Program -> [Stmt]
userStatements p = [r | ((_, _, False), Just r) <- zip (pStatements p) (pResolved p)]

specText :: Program -> String
specText p = concatMap (\s -> ppStatement s ++ "\n") (userStatements p)

binText :: Program -> (Program, String)
binText p =
  let (d, t) = specStatementsToBinText (userStatements p) (pDoc1 p) True
  in (p { pDoc1 = d }, t)

localTable :: Program -> String
localTable p = doc1Render (pDoc1 p) ["program-local symbols (same format as doc 1)"]

-- | the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, and x‹D› is x)
humName :: Program -> String -> String
humName p = cHumName (pChecker p)

buildProgram :: Program -> Program
buildProgram p =
  let c = pChecker p
      defs = [eraseDef n ps b | Just (Def n ps b) <- pResolved p, not (isFree c n)]
      boom n = let h = humName p n in
        throwDemand (h ++ " is a free parameter, so it has no value; use it in a statement — a relation such as "
                     ++ h ++ " == 1 — which is simplified, not evaluated")
      -- the placeholders of the program: every (unknown "x") is a global of its own (eraseDef), whose value is the error  x unknown
      placeholder l = (unknownG ++ l, throwPlaceholder (l ++ " unknown"))
      m = buildMachineWith defs ([(n, boom n) | (n, _) <- cFree c]
                                 ++ [placeholder l | n <- M.keys (cProgram c), l <- nub [n, humName p n, baseName n]])
  in p { pMachine = Just m }

-- | the globals that some definition uses and nothing defines (checked programs only)
missingOf :: Program -> [String]
missingOf p
  | not (null (pErrors p)) = []
  | otherwise =
      let c = pChecker p
          defs = [eraseDef n ps b | Just (Def n ps b) <- pResolved p, not (isFree c n)]
      in [g | g <- missingGlobals defs (map fst (cFree c)), not (unknownG `isPrefixOf` g)]

pval :: Program -> String -> V
pval p n = case pMachine p of
  Just m -> global m n
  Nothing -> error "the program is not built"

-- | load the prelude and the files, check, and build
loadProgram :: [SourceFile] -> [FilePath] -> Bool -> IO Program
loadProgram files trustedPaths withPrelude = do
  let p0 = newProgram
      pre = if withPrelude then [SourceFile f t | (f, t) <- libFiles] else []
  p1 <- foldlM' (\p sf -> addFile p sf True) p0 pre
  p2 <- foldlM' (\p sf@(SourceFile f _) -> addFile p sf (f `elem` trustedPaths)) p1 files
  let p3 = checkProgram p2
  return (if null (pErrors p3) then buildProgram p3 else p3)

foldlM' :: (a -> b -> IO a) -> a -> [b] -> IO a
foldlM' _ a [] = return a
foldlM' f a (x : xs) = do a' <- f a x; a' `seq` foldlM' f a' xs
