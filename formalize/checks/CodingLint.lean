import Spec
import Lean
/-!
Lint of the encoder and the decoder of a statement file of the logical setting.

Lean checks that `Spec.encoding` and `Spec.decoding` are computable, not that
they are cheap to compute. This file traverses what they compute with (the
fields `deceq`, `fintype`, `relBool` of the encoding, the field `dec` of the
decoding), proofs and types being skipped, through every definition of the
modules `Spec` and `Problem`, and prints what a reader has to look at.

Output, one line per item, tab-separated:

  FLAG   <field> <definition> <kind> <detail>   to be read by a person
  RECOK  <field> <definition>                   a recursion that was accepted
  LEAF   <field> <definition> <constant>        a constant of another module

A term is *fixed* when it depends only on the fixed part of the problem (the
parameters of `Spec.encoding` and `Spec.decoding`, and variables ranging over a
finite type built from them). A term of type `ℕ` is a *count* when it is
fixed, or a cardinality, a length, a bit length, the size of the instance, the
value of an element of `Fin c` for a count `c`, a variable ranging over
`List.range c` for a count `c`, or a sum, product, difference, minimum, or
maximum of counts, or a count to a fixed power. The kinds of flags:

  enumeration      an enumeration of functions whose domain is not fixed, or
                   of sets, lists, or bijections
  iteration bound  a range, a repetition, a bounded quantifier, or a type
                   `Fin n` whose bound is not a count
  power            a power that is neither a fixed base to a count (a number
                   with that many digits) nor a count to a fixed exponent
  recursion        a recursion that is not accepted (see `recCheck`)
  argument         a definition is called with an argument that is not a
                   count, or not fixed, where its body needs one, or with a
                   function that has to return a part of its argument
  opaque           an opaque definition or an axiom of the task
  library          a function of the library, or of Mathlib, that is not in the
                   list of those that the linter knows (`known` below);
                   a vocabulary of the library and its symbols are accepted
  space            in the stricter mode for logarithmic space only (see the
                   end of this text)

A parameter of a definition that the body uses as a bound, as an arity, or as
an exponent becomes a requirement on the arguments at each call.

`Problem.size`, the size of an instance, is a count, and its definition, which
is part of the frozen and reviewed problem file, is not traversed: an encoder
may compute it, for instance as the budget of a recursion over the instance.
The other definitions of the problem file are traversed as those of the
statement.

A recursion is accepted when it is structural and not mutual, has at most one
recursive call on each path, uses the result of the call at most once (each
component once, when it is a pair) and only under operations that add to its
size (constructors, `+`, `-`, `++`, a product with a constant, the branches
and the scrutinee of a `match`), changes its other arguments in the same way
(an argument whose type has values of bounded size, such as `Fin n`, is free),
and passes unchanged the parameters used as bounds. Taking a field of a
structure or a part of a list (its head, its tail, an element, a prefix, the
elements that satisfy a test) counts as an operation that adds to the size,
and a definition of the task that is not recursive is replaced by its body.
A term whose type has values of bounded size (a test, for instance) may read
the values that grow: none of their content reaches its result. A parameter of type `ℕ`
that changes in the recursive call has to be a count at each call from
outside.

The arguments of the recursive calls are also checked together, over all the
calls of the definition: an argument built from several parts of the
parameters that it feeds back into (two parameters that each receive the
other, a list and its own tail) is not accepted, since sizes then compound
from call to call. Disjoint parts of a parameter (distinct fields, distinct
variables of one alternative of a `match`) count once.

What a definition returns may be passed to a recursive call only as a *part*
of an argument: a subterm of it, such as a field, a variable bound by matching
it, or a suffix, a prefix, or a sublist. For each definition of the task, and
for each recursion, the linter computes which components of the result are
parts of which parameters, and checks it by induction for a recursion (on a
budget or not); a variable bound by matching a computed term is a part only of
what that term is a part of. The reader of a list may thus go on with what the
reader of an element left, and a reader may be built from other readers. A
parameter that is a function whose result is passed to a recursive call is
assumed to return a part of its argument: this becomes a requirement at each
call of the definition, checked on the function given there, and a flag
`argument` when it does not hold.

A fold (`List.foldl`, `List.foldr`) is a recursion with one call per element:
its step has to use the accumulator at most once and under operations that
add to its size, unless the type of the accumulator has values of bounded
size. The other iterations of a function over a number (`Nat.iterate`,
`Nat.fold`, `Nat.repeat`) are not on the list of known functions.

Two means are provided for what these rules do not accept.

* **Recursion on a budget** (`Coding.lean`). `Coding.Budget.fix fun rec a => …`
  defines a function whose every call spends one unit of a budget passed
  along from call to call; `Coding.Budget.run x n` starts a computation with
  the budget `n`, which has to be a count. The number of recursive calls is
  then at most `n` on every input, with any number of calls on a path, and
  `rec` may be mapped over a list (`List.mapM rec l`). What is still checked
  is that no value doubles from call to call: the result of a call is used at
  most once and under operations that add to its size, and the arguments of
  the calls change in the same way. The result of a call does not reach an
  argument of a recursive call, apart from a value of bounded size read from
  it (a test) and two forms: the index of `l.drop n` or of `l.take n`, which
  is a part of `l` whatever `n` is, so that a parser returns the number of
  items it read and goes on at `l.drop n`; and, for a number, `min r k` where
  `k` mentions neither the parameters of the recursion nor the results of its
  calls, which is at most `k` whatever `r` is. `Budget.run` is not applied to
  a recursive call, and the field `raw` is for proofs only.
* **Size certificates.** A theorem of the namespace `Spec.Bound`, of the form
  `∀ x⃗, t ≤ b`, makes the term `t` a count when `b` is one. Its only
  hypotheses may be that structures are well-formed (`Spec.wellFormed`): the
  decoder is run on well-formed structures only, so a bound, and the budget of
  a recursion, need to be counts on those only.

**A stricter mode, for logarithmic space.** With the environment variable
`CODING_LINT_SPACE` set, the linter also flags, with the kind `space`, what
may need more than logarithmic space, for a statement about a class within
polynomial time. A recursion or a fold may then keep, from one step to the
next, only values of bounded size, counters, and positions in its arguments:

* a value that grows with the recursion (the result of the recursive call, the
  accumulator of a fold) is written, and not read: no test reads it, unless its
  type has values of bounded size, and it is not taken apart (matched, when its
  type is recursive; its head, its tail, an element, a prefix, the elements
  that satisfy a test);
* an argument of the recursive call that changes is a part of the parameters
  written out (a variable bound by matching one, a field, a suffix or a
  prefix), a number moved by a numeral, a value of bounded size, or a parameter
  that is a function, called at other indices;
* a recursion on a budget is flagged, and so is the arithmetic of rational
  numbers, which reduces fractions.

The mode is conservative: reversing a list with an accumulator is flagged.
What it accepts is a composition, of fixed depth, of enumerations, counts,
sorts, arithmetic, and such recursions, each of which a machine computes with
counters and pointers into its input.
-/
open Lean Meta

namespace CodingLint

/-- Requirements on the parameters of a definition: the index of the parameter,
and whether it has to be fixed (`true`) or a count (`false`). -/
abbrev Reqs := Array (Nat × Bool)

structure FV where
  fixedIf : Option Reqs := none
  countIf : Option Reqs := none

structure St where
  field : String := ""
  cur : Name := .anonymous
  curParams : Array Expr := #[]
  curReqs : Reqs := #[]
  selfCalls : Array (Array Bool) := #[]
  active : NameSet := {}
  summaries : Std.HashMap Name Reqs := {}
  /-- What the definitions of the task require of their parameters that are
  functions: the components of the value returned as parts of an argument. -/
  partReqs : Std.HashMap Name (Array (Nat × List (Nat × Nat × List Nat))) := {}
  /-- The same for the definition being traversed. -/
  curPartReqs : Array (Nat × List (Nat × Nat × List Nat)) := #[]
  fv : Std.HashMap FVarId FV := {}
  /-- The `n` such that `Fin n` is a summand of the universe of the encoded
  instance: counts, since the encoding bounds the cardinality of the universe
  by a polynomial in the size (`Encoding.card_le`). -/
  univBounds : Array Expr := #[]
  /-- The theorems of the namespace `Spec.Bound`: size certificates. -/
  certs : Array Name := #[]
  out : Std.HashSet String := {}

abbrev M := StateRefT St MetaM

def clean (s : String) : String := (s.replace "\n" " ").replace "\t" " "

def pp (e : Expr) : M String := (do return clean (toString (← ppExpr e))) <|> pure "?"

def emitFlag (kind detail : String) : M Unit :=
  modify fun s => { s with out := s.out.insert s!"FLAG\t{s.field}\t{s.cur}\t{kind}\t{detail}" }

def emitFlagAt (owner : Name) (kind detail : String) : M Unit :=
  modify fun s => { s with out := s.out.insert s!"FLAG\t{s.field}\t{owner}\t{kind}\t{detail}" }

def isTask (n : Name) : MetaM Bool := do
  let env ← getEnv
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    return m == `Spec || m == `Problem
  | none => return true

def isNat (e : Expr) : MetaM Bool :=
  (do return (← whnfR (← inferType e)).isConstOf ``Nat) <|> pure false

/-- Whether a parameter of `Spec.encoding` or `Spec.decoding` belongs to the
fixed part: its type mentions neither instances nor structures. -/
def isFixedParam (t : Expr) : Bool :=
  (t.find? fun e => e.isConstOf `Problem.Instance
    || e.isConstOf `DescriptiveComplexity.FinPresentation).isNone

/-- The requirements under which `e` is fixed. -/
def fixedReqs (e : Expr) : M (Option Reqs) := do
  let e ← instantiateMVars e
  if e.hasLooseBVars then return none
  let mut rs : Reqs := #[]
  let st ← get
  for x in (collectFVars {} e).fvarIds do
    match st.fv[x]? with
    | some { fixedIf := some r, .. } => rs := rs ++ r
    | _ => return none
  return some rs

def countHeads : List Name := [``Finset.card, ``List.length, ``Multiset.card, ``Fintype.card,
  ``Nat.card, `DescriptiveComplexity.FinPresentation.card, ``Nat.size, ``Nat.log, ``Nat.log2,
  ``Nat.clog, ``List.count, ``List.countP, ``Array.size, ``List.idxOf, ``List.findIdx,
  `Problem.size]

def isRecursiveDef (n : Name) : MetaM Bool := do
  let env ← getEnv
  return (Elab.Structural.eqnInfoExt.find? env n).isSome || (Elab.WF.eqnInfoExt.find? env n).isSome

mutual

/-- The requirements under which the term `e` of type `ℕ` is a count. -/
partial def countReqs (e : Expr) (fuel : Nat := 40) : M (Option Reqs) := do
  if fuel == 0 then return none
  let e := (← instantiateMVars e).consumeMData
  -- A term that is fixed outright is a count; one that is fixed only under
  -- requirements is first looked at as a count.
  let fx ← fixedReqs e
  if fx == some #[] then return fx
  if let some r ← countCore e fuel then return some r
  return fx

/-- `countReqs`, without the case of a fixed term. -/
partial def countCore (e : Expr) (fuel : Nat) : M (Option Reqs) := do
  -- A size certificate: a theorem `∀ x⃗, lhs ≤ rhs` of the namespace
  -- `Spec.Bound`, with no hypothesis other than well-formedness, whose `lhs`
  -- is this term: the term is a count when `rhs` is.
  for c in (← get).certs do
    let rhs? : Option Expr ← (withNewMCtxDepth do
      let (ms, _, body) ← forallMetaTelescope (← getConstInfo c).type
      -- The only hypothesis allowed is well-formedness: the decoder is run
      -- on well-formed structures only.
      for m in ms do
        let t ← instantiateMVars (← inferType m)
        if ← isProp t then
          unless (t.find? (·.isConstOf `Spec.wellFormed)).isSome do return none
      unless body.isAppOfArity ``LE.le 4 do return none
      unless ← withReducible (isDefEq body.getAppArgs[2]! e) do return none
      let rhs ← instantiateMVars body.getAppArgs[3]!
      if rhs.hasMVar then return none
      return some rhs : MetaM (Option Expr)) <|> (pure none : MetaM (Option Expr))
    if let some rhs := rhs? then
      if let some r ← countReqs rhs (fuel - 1) then return some r
  if e.hasFVar then
    for b in (← get).univBounds do
      if b == e then return some #[]
      let same : Bool ← (withReducible (isDefEq b e) : MetaM Bool) <|> (pure false : MetaM Bool)
      if same then return some #[]
  let both (a b : Expr) : M (Option Reqs) := do
    let some ra ← countReqs a (fuel - 1) | return none
    let some rb ← countReqs b (fuel - 1) | return none
    return some (ra ++ rb)
  let either (a b : Expr) : M (Option Reqs) := do
    if let some ra ← countReqs a (fuel - 1) then return some ra
    countReqs b (fuel - 1)
  match e with
  | .fvar x => return (← get).fv[x]? |>.bind (·.countIf)
  | .lit _ => return some #[]
  | .letE _ _ v b _ => countReqs (b.instantiate1 v) (fuel - 1)
  | .app .. =>
    let args := e.getAppArgs
    let .const n ls := e.getAppFn | return none
    if countHeads.contains n then return some #[]
    if n == ``Fin.val && args.size == 2 then
      return ← countReqs args[0]! (fuel - 1)
    if [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``Max.max].contains n && args.size ≥ 2 then
      return ← both args[args.size - 2]! args[args.size - 1]!
    if [``Nat.add, ``Nat.mul, ``Nat.sub].contains n && args.size == 2 then
      return ← both args[0]! args[1]!
    if [``Nat.succ, ``Nat.pred, ``id].contains n && args.size ≥ 1 then
      return ← countReqs args[args.size - 1]! (fuel - 1)
    if [``Min.min, ``HMod.hMod].contains n && args.size ≥ 2 then
      return ← either args[args.size - 2]! args[args.size - 1]!
    if n == ``HDiv.hDiv && args.size == 6 then return ← countReqs args[4]! (fuel - 1)
    if n == ``HPow.hPow && args.size == 6 then
      let some ra ← countReqs args[4]! (fuel - 1) | return none
      let some rb ← fixedReqs args[5]! | return none
      return some (ra ++ rb)
    if n == ``ite && args.size == 5 then return ← both args[3]! args[4]!
    if n == ``cond && args.size == 4 then return ← both args[2]! args[3]!
    if let some ma ← matchMatcherApp? e (alsoCasesOn := true) then
      let mut rs : Reqs := #[]
      for alt in ma.alts do
        let some r ← lambdaTelescope alt fun _ b => countReqs b (fuel - 1) | return none
        rs := rs ++ r
      return some rs
    if (← isTask n) && !(← isRecursiveDef n) then
      if let .defnInfo d ← getConstInfo n then
        let v := d.value.instantiateLevelParams d.levelParams ls
        return ← countReqs (v.beta args).headBeta (fuel - 1)
    return none
  | _ => return none

end

/-- A requirement that has to hold: recorded when it is one on the parameters
of the current definition, flagged when it cannot hold. -/
def need (r : Option Reqs) (kind detail : String) : M Unit :=
  match r with
  | some rs => modify fun s => { s with curReqs := s.curReqs ++ rs }
  | none => emitFlag kind detail

/-- Iterations whose first argument of type `ℕ` has to be a count. -/
def boundedFirst : List Name := [``List.range, ``Finset.range, ``List.replicate, ``List.finRange,
  ``List.ofFn, ``Array.ofFn, ``Nat.decidableBallLT, ``Nat.decidableExistsLT, ``Nat.decidableBallLE,
  ``Nat.decidableExistsLE, ``Fin.fintype, ``Nat.decidableForallFin, ``Nat.decidableExistsFin,
  ``Array.range, `List.iota, ``Array.replicate, ``Fin.foldl, ``Fin.foldr, `Coding.Budget.run,
  ``Nat.ofBits, ``finSigmaFinEquiv]

/-- Iterations all of whose arguments of type `ℕ` have to be counts. -/
def boundedAll : List Name := [``List.range', ``Nat.iterate, ``Nat.repeat, ``Nat.fold, ``Nat.all,
  ``Nat.any, `Finset.Icc, `Finset.Ico, `Finset.Ioc, `Finset.Ioo, `Finset.Iic, `Finset.Iio,
  `List.Ico, ``finFunctionFinEquiv]

/-- Enumerations of functions: the domain, their first argument, has to be fixed. -/
def piEnum : List Name := [``Pi.instFintype, `Pi.fintype, ``Fintype.piFinset, ``Finset.pi]

/-- Enumerations that are always to be read. -/
def badEnum : List Name := [``Finset.fintype, ``Set.fintype, ``Equiv.instFintype,
  ``Finset.powerset, ``Finset.powersetCard, ``List.sublists, ``List.sublists', ``List.permutations,
  ``Multiset.powerset, `Function.Embedding.fintype, `List.Vector.fintype, `Vector.fintype,
  `Sym.instFintype, `Equiv.Perm.fintype, `Multiset.fintype, `List.subsetsLen, `Finset.sym,
  `Encodable.encode, `Encodable.decode, `Nat.pair, `Nat.unpair]

/-- Functions applying their function argument to the elements of a collection. -/
def iterators : List Name := [``List.map, ``List.filter, ``List.find?, ``List.all, ``List.any,
  ``List.flatMap, ``List.filterMap, ``List.findSome?, ``List.countP, ``Finset.sum, ``Finset.filter,
  ``Finset.image, ``Finset.biUnion, ``Finset.sup, ``Multiset.map, ``List.takeWhile,
  ``List.dropWhile, ``List.findIdx, ``List.decidableBAll, ``List.decidableBEx,
  ``Finset.decidableDforallFinset, `Finset.decidableDexistsFinset, ``Nat.decidableBallLT,
  ``Nat.decidableExistsLT, ``Nat.decidableBallLE, ``Nat.decidableExistsLE, ``List.foldr]

/-- The bound of a range, possibly filtered or reversed. -/
partial def rangeBound? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ =>
    let args := e.getAppArgs
    if (n == ``List.range || n == ``Finset.range) && args.size == 1 then some args[0]!
    else if [``List.filter, ``Finset.filter, ``List.reverse].contains n && args.size ≥ 1 then
      rangeBound? args[args.size - 1]!
    else none
  | _ => none

/-- The requirements under which a variable of type `t` ranges over a finite
type that depends only on the fixed part: `Fin n` for a fixed `n`, or the
members of a fixed collection. -/
def finiteFixedType (t : Expr) : M (Option Reqs) := do
  let t ← whnfR t
  if t.isAppOfArity ``Fin 1 then return ← fixedReqs t
  if t.isAppOfArity ``Subtype 2 then
    if let .lam _ _ b _ := t.getAppArgs[1]! then
      if b.isAppOf ``Membership.mem then return ← fixedReqs t
  return none

def nameHas (n : Name) (s : String) : Bool := (n.toString.splitOn s).length > 1

/-- Auxiliary definitions that are not traversed: case analysis and what
`deriving` generates for equality tests. -/
def skipped (n : Name) : Bool :=
  (n.isStr && n.getString! == "casesOn") || nameHas n "_sparseCasesOn" || nameHas n "_sizeOf"
    || nameHas n "instDecidableEq" || nameHas n "instBEq" || nameHas n ".decEq"
    || nameHas n "ctorIdx" || nameHas n "ctorElim" || nameHas n "noConfusion"

/-- The constants of other modules that the linter knows: those met in the
statement files and found harmless (lookups, counts, sorts,
arithmetic, list and finite-set operations whose cost is polynomial in the
size of their arguments), and those of `Coding.lean`. Any other constant of
another module is flagged: a function that the linter has not seen is not
accepted by default. -/
def knownText : String := "
  Alternative.toApplicative
  Applicative.toFunctor
  Applicative.toPure
  Array.getD
  Array.instGetElem?NatLtSize
  Array.instGetElemNatLtSize
  Array.ofFn
  BEq.beq
  Bind.bind
  Bool.and
  Bool.casesOn
  Bool.false
  Bool.not
  Bool.or
  Bool.toNat
  Bool.true
  Bool.xor
  Coding.Budget.fail
  Coding.Budget.fix
  Coding.Budget.instMonad
  Coding.Budget.ofOption
  Coding.Budget.run
  DFunLike.coe
  Decidable.decide
  Decidable.intro
  DescriptiveComplexity.FinPresentation.card
  DescriptiveComplexity.FinPresentation.mk
  DescriptiveComplexity.FinPresentation.relBool
  DescriptiveComplexity.FinPresentation.str
  DistribLattice.toLattice
  DivisionRing.toRing
  EmptyCollection.emptyCollection
  Eq.ndrec
  Equiv.arrowCongr
  Equiv.instEquivLike
  Equiv.instFintype
  Equiv.mk
  Equiv.refl
  Equiv.sumCongr
  Equiv.symm
  Equiv.trans
  EquivLike.toFunLike
  False.elim
  Fin.addNat
  Fin.cases
  Fin.cast
  Fin.castAdd
  Fin.castLE
  Fin.castSucc
  Fin.cons
  Fin.decLe
  Fin.decLt
  Fin.elim0
  Fin.fintype
  Fin.instGetElemFinVal
  Fin.instLinearOrder
  Fin.instLinearOrderPackage
  Fin.instOfNat
  Fin.last
  Fin.mk
  Fin.natAdd
  Fin.ofNat
  Fin.pred
  Fin.rev
  Fin.snoc
  Fin.succ
  Fin.tail
  Fin.val
  Fin.valEmbedding
  FinEnum.decEq
  FinEnum.fin
  FinEnum.instSigma
  FinEnum.sum
  Finset.Subtype.fintype
  Finset.attach
  Finset.biUnion
  Finset.card
  Finset.choose
  Finset.decidableDforallFinset
  Finset.decidableDisjoint
  Finset.decidableEq
  Finset.decidableExistsAndFinsetCoe
  Finset.decidableMem
  Finset.decidableNonempty
  Finset.disjSum
  Finset.filter
  Finset.image
  Finset.instDecidableLE
  Finset.instEmptyCollection
  Finset.instInsert
  Finset.instMax
  Finset.instSDiff
  Finset.instSProd
  Finset.instSetLike
  Finset.instSingleton
  Finset.map
  Finset.min'
  Finset.mk
  Finset.orderEmbOfFin
  Finset.range
  Finset.sigma
  Finset.sort
  Finset.sum
  Finset.sup
  Finset.univ
  Finset.val
  Fintype.bijInv
  Fintype.card
  Fintype.choose
  Fintype.decidableBijectiveFintype
  Fintype.decidableExistsFintype
  Fintype.decidableForallFintype
  Fintype.decidablePiFintype
  Fintype.mk
  Fintype.ofEquiv
  Fintype.ofList
  Fintype.piFinset
  Fintype.subtype
  FirstOrder.Language.Structure.RelMap
  FirstOrder.Language.mk
  Function.Embedding.mk
  Function.comp
  Function.const
  Functor.map
  GetElem.getElem
  GetElem?.getElem?
  HAdd.hAdd
  HAppend.hAppend
  HDiv.hDiv
  HMod.hMod
  HMul.hMul
  HOr.hOr
  HPow.hPow
  HSub.hSub
  Inhabited.default
  Inhabited.mk
  Insert.insert
  Int.casesOn
  Int.cast
  Int.ceil
  Int.decLe
  Int.decLt
  Int.instAdd
  Int.instDecidableEq
  Int.instMul
  Int.instNegInt
  Int.instSub
  Int.natAbs
  Int.negSucc
  Int.toNat
  Lattice.toSemilatticeInf
  Lattice.toSemilatticeSup
  LinearOrder.lift'
  LinearOrder.toDecidableLE
  List.Pairwise
  List.all
  List.allM
  List.any
  List.anyM
  List.attach
  List.casesOn
  List.cons
  List.contains
  List.count
  List.decidableBAll
  List.decidableBEx
  List.dedup
  List.diff
  List.drop
  List.dropLast
  List.dropWhile
  List.elem
  List.enum
  List.erase
  List.eraseDups
  List.filter
  List.filterMap
  List.filterMapM
  List.finRange
  List.find?
  List.findIdx
  List.findIdx?
  List.findSome?
  List.flatMap
  List.flatten
  List.foldl
  List.foldr
  List.forM
  List.get
  List.get?
  List.getD
  List.getLast?
  List.head?
  List.headD
  List.idxOf
  List.insert
  List.insertionSort
  List.instAppend
  List.instBEq
  List.instDecidableEqNil
  List.instDecidableIsSuffixOfDecidableEq
  List.instDecidableMemOfLawfulBEq
  List.instGetElem?NatLtLength
  List.instGetElemNatLtLength
  List.instLinearOrder
  List.instMembership
  List.instSProd
  List.inter
  List.intercalate
  List.intersperse
  List.isEmpty
  List.join
  List.length
  List.lookup
  List.map
  List.mapM
  List.max?
  List.maximum?
  List.mergeSort
  List.min?
  List.minimum?
  List.nil
  List.nodupDecidable
  List.ofFn
  List.partition
  List.prod
  List.range
  List.replicate
  List.reverse
  List.set
  List.span
  List.splitAt
  List.splitOn
  List.sum
  List.tail
  List.take
  List.takeWhile
  List.toFinset
  List.union
  List.unzip
  List.zip
  List.zipIdx
  List.zipWith
  Matrix.vecCons
  Matrix.vecEmpty
  Max.max
  Membership.mem
  Min.min
  Monad.toApplicative
  Monad.toBind
  Monoid.toNPow
  MulZeroClass.toZero
  Multiset.card
  Multiset.countP
  Multiset.filter
  Multiset.map
  Multiset.ofList
  Multiset.sum
  NPow.toPow
  Nat.Internal.elimOffset
  Nat.bit
  Nat.bits
  Nat.ble
  Nat.casesOn
  Nat.cast
  Nat.decLe
  Nat.decLt
  Nat.decidableBallLT
  Nat.decidableExistsFin
  Nat.decidableForallFin
  Nat.digits
  Nat.div
  Nat.instAddCommMonoid
  Nat.instDiv
  Nat.instLattice
  Nat.instLinearOrder
  Nat.instMax
  Nat.instMod
  Nat.instMonoid
  Nat.instMulZeroClass
  Nat.instOne
  Nat.instOrOp
  Nat.instOrderBot
  Nat.instSemiring
  Nat.land
  Nat.log
  Nat.log2
  Nat.lor
  Nat.max
  Nat.min
  Nat.mod
  Nat.ofBits
  Nat.ofDigits
  Nat.shiftRight
  Nat.size
  Nat.succ
  Nat.testBit
  Nat.xor
  Neg.neg
  OfNat.ofNat
  Option
  Option.any
  Option.bind
  Option.casesOn
  Option.decidableEqNone
  Option.elim
  Option.filter
  Option.get
  Option.get!
  Option.getD
  Option.instDecidableEq
  Option.isNone
  Option.isSome
  Option.join
  Option.map
  Option.none
  Option.orElse
  Option.some
  Option.toList
  PUnit.casesOn
  PUnit.fintype
  PartialOrder.toPreorder
  Pi.instFintype
  Preorder.toLE
  Prod.Lex.instLinearOrder
  Prod.casesOn
  Prod.fst
  Prod.map
  Prod.mk
  Prod.snd
  Pure.pure
  Rat.addCommMonoid
  Rat.den
  Rat.instDecidableLe
  Rat.instDecidableLt
  Rat.instDiv
  Rat.instDivisionRing
  Rat.instFloorRing
  Rat.instIntCast
  Rat.instMul
  Rat.instNatCast
  Rat.instNeg
  Rat.instOfNat
  Rat.instSub
  Rat.linearOrder
  Rat.num
  RegularExpression.casesOn
  RegularExpression.char
  RegularExpression.comp
  RegularExpression.epsilon
  RegularExpression.plus
  RegularExpression.star
  RegularExpression.zero
  SDiff.sdiff
  SProd.sprod
  SemilatticeInf.toPartialOrder
  SetLike.instMembership
  Sigma.casesOn
  Sigma.fst
  Sigma.instDecidableEqSigma
  Sigma.instFintype
  Sigma.mk
  Sigma.snd
  Singleton.singleton
  Std.LinearOrderPackage.toLinearPreorderPackage
  Std.LinearPreorderPackage.toPreorderPackage
  Std.PreorderPackage.toBEq
  Subtype.casesOn
  Subtype.fintype
  Subtype.instDecidableEq
  Subtype.mk
  Subtype.val
  Sum.casesOn
  Sum.elim
  Sum.getRight?
  Sum.inl
  Sum.inr
  Sum.isLeft
  Sum.isRight
  Sum.map
  Unit.unit
  bne
  cond
  decidable_of_iff
  dite
  exists_prop_decidable
  finFunctionFinEquiv
  finSigmaFinEquiv
  finSumFinEquiv
  flip
  forall_prop_decidable
  id
  inferInstance
  instAddNat
  instAlternativeOption
  instBEqOfDecidableEq
  instBEqOption
  instBEqProd
  instDecidableAnd
  instDecidableEqBool
  instDecidableEqFin
  instDecidableEqList
  instDecidableEqNat
  instDecidableEqPUnit
  instDecidableEqProd
  instDecidableEqRat
  instDecidableEqSigma
  instDecidableEqSum
  instDecidableForall
  instDecidableIff
  instDecidableNot
  instDecidableOr
  instDecidableTrue
  instDistribLatticeOfLinearOrder
  instFintypeOption
  instFintypeProd
  instFintypeSum
  instFunLikeOrderEmbedding
  instHAdd
  instHAppendOfAppend
  instHDiv
  instHMod
  instHMul
  instHOrOfOrOp
  instHPow
  instHSub
  instLEFin
  instMinNat
  instMonadOption
  instMulNat
  instNatCastInt
  instOfNat
  instOfNatNat
  instSubNat
  ite
  toLex
"

def known : Std.HashSet String :=
  (knownText.splitOn "\n").foldl (fun s l => let t := (l.replace " " ""); if t == "" then s else s.insert t) {}

/-- The known functions that are left out in the stricter mode for logarithmic
space: the arithmetic of rational numbers, which reduces fractions. -/
def notSpace : List String := ["Rat.addCommMonoid", "Rat.instMul", "Rat.instSub", "Rat.instDiv",
  "Rat.instDivisionRing", "DivisionRing.toRing", "Rat.instAdd", "Rat.add", "Rat.mul", "Rat.sub", "Rat.div",
  "Rat.inv", "Rat.instInv", "Nat.gcd", "Nat.lcm", "Int.gcd"]

/-- Whether a constant of another module is accepted without being in the
list: a type, a constructor, a projection of a structure, a case analysis, or an
auxiliary definition of a `match`. -/
def structural (n : Name) : MetaM Bool := do
  let env ← getEnv
  if let some (.ctorInfo _) := env.find? n then return true
  -- a type, as an argument of a polymorphic function
  if let some (.inductInfo _) := env.find? n then return true
  if (env.getProjectionFnInfo? n).isSome then return true
  if n.isStr && (n.getString! == "casesOn" || (n.getString!.splitOn "match_").length > 1
      || n.getString! == "noConfusion" || n.getString! == "ctorIdx") then return true
  return false

/-- Constants that are vocabularies or symbols of one: a constant whose
type, after its parameters, is `FirstOrder.Language`, or the relation or
function symbols of a vocabulary. A statement may use a vocabulary of the
library and its symbols as it uses one that it defines. -/
def symbolic (n : Name) : MetaM Bool := do
  let some info := (← getEnv).find? n | return false
  (forallTelescope info.type fun _ body => do
    let head (e : Expr) : Bool := match e.getAppFn with
      | .const c _ => c == ``FirstOrder.Language || c == ``FirstOrder.Language.Relations
          || c == ``FirstOrder.Language.Functions
      | .proj s _ _ => s == ``FirstOrder.Language
      | _ => false
    if head body then return true
    return head (← whnfR body)) <|> pure false

/-- The uses of the recursive call and of the tracked variables on the worst
path. A variable is counted per component: `0` for the variable itself, `i + 1`
for its projection `i` (the two components of a pair are separate values, and
each may be used once). -/
structure Use where
  calls : Nat := 0
  uses : Std.HashMap (FVarId × Nat) Nat := {}
  /-- A variable is used twice on one of the alternative paths joined so far. -/
  tw : Bool := false
  /-- The dependencies of the arguments of the recursive calls
  on the parameters: `(i, j, w)` when the argument of index `i` of a call is
  built from `w` possibly overlapping parts of the parameter of index `j`. -/
  deps : Array (Nat × Nat × Nat) := #[]

def Use.one (x : FVarId) (i : Nat) : Use :=
  { uses := ({} : Std.HashMap (FVarId × Nat) Nat).insert (x, i) 1 }

/-- Whether a variable is used twice: one of its components twice, or the
variable itself and one of its components. -/
def Use.twice (u : Use) : Bool :=
  u.tw || u.uses.toList.any fun ((x, i), k) =>
    k > 1 || (i != 0 && (u.uses.getD (x, 0) 0) > 0)

def Use.seq (a b : Use) : Use :=
  { calls := a.calls + b.calls, tw := a.tw || b.tw, deps := a.deps ++ b.deps,
    uses := b.uses.fold (fun m x k => m.insert x (m.getD x 0 + k)) a.uses }

/-- Two alternative paths. A variable used as a whole on one path and by its
components on the other is used twice on neither: it is recorded as used as a
whole, which is what a later use on the same path has to be compared with. -/
def Use.alt (a b : Use) : Use :=
  let m := b.uses.fold (fun m x k => m.insert x (max (m.getD x 0) k)) a.uses
  let m := m.fold (fun acc (x, i) k =>
    if i != 0 && (m.getD (x, 0) 0) > 0 then (acc.erase (x, i)).insert (x, 0) (max (acc.getD (x, 0) 0) k)
    else acc) m
  { calls := max a.calls b.calls, tw := a.twice || b.twice, uses := m, deps := a.deps ++ b.deps }

/-- A part: the parameter, and the path of the component it is a subterm of. -/
abbrev PartAt := Nat × List Nat

/-- A summary entry `(c, j, q)`: the component `c` of the value (`0` the whole) is a
part of the parameter `j` at the path `q`. -/
abbrev Summary := List (Nat × Nat × List Nat)

/-- What the part analysis assumes of functions that are parameters: `assumed`
gives, for a parameter of the definition being checked that is a function, the
components of its value that it returns as parts of its arguments; `reqs` gives,
for a definition of the task, what it requires in this way of its parameters
(`(i, summary)`: the parameter `i`). An assumption is not trusted: every
application of the definition is checked to give a function that satisfies it. -/
structure PCtx where
  assumed : Std.HashMap FVarId Summary := {}
  reqs : Std.HashMap Name (Array (Nat × Summary)) := {}
  deriving Inhabited

/-- Where a variable obtained by matching comes from: the
indices of the parameters it is part of, and, when it was bound by a match on
a tracked variable, that variable and the match alternative that bound it
(the first variable of the alternative), so that two variables bound by the
same alternative are known to be disjoint parts. -/
structure Prov where
  /-- The parameters it comes from, each with how many times (a variable bound by
  matching `l ++ l` counts `l` twice). -/
  roots : Array (Nat × Nat)
  /-- The variable it was bound from, the alternative (its first variable), and
  the position of the discriminant: two variables bound by one alternative are
  disjoint parts only when they come from the same discriminant. -/
  parent : Option (FVarId × FVarId × Nat) := none
  /-- Computed by an operation that does not keep sizes (the result of another
  function, say): it may not reach an argument of a recursive call. -/
  isOpaque : Bool := false
  /-- Components of the value (`1`, `2`: of a pair) known to be
  parts of the parameters, with the parameters they come from: what a helper,
  or the recursion itself, returns as a part of its argument. -/
  comps : Array (Nat × Prov) := #[]
  /-- The path of the component of its (single) parameter that it is
  a part of, when known: parts at independent paths are disjoint. -/
  path : Option (List Nat) := none
  /-- The whole value is a part of the parameters, although it is
  (a part of) the result of a recursive call. -/
  resultPart : Bool := false
  deriving Inhabited

structure RecCtx where
  self : Name
  /-- The components of the result of the recursion that are parts
  of a parameter (`(c, j)`: the component `c` is a part of the parameter `j`). -/
  selfParts : Summary := []
  /-- What is assumed of the parameters that are functions. -/
  pctx : PCtx := {}
  /-- The provenance of the parameters and of their parts. -/
  prov : Std.HashMap FVarId Prov := {}
  /-- For a recursion written with `Budget.fix`: the variable standing for the
  recursive calls. -/
  selfFVar : Option FVarId := none
  params : Array Expr
  /-- Variables holding the result of the recursive call, or parts of it. -/
  res : FVarIdSet := {}
  /-- The parameters and the parts of them obtained by matching. -/
  par : FVarIdSet := {}
  /-- Whether all the enclosing operations add to the size of their argument. -/
  additive : Bool := true
  /-- The enclosing operation that does not, for the message. -/
  under : String := ""
  /-- Whether the term is inside an argument of the recursive call. -/
  inArg : Bool := false
  /-- The number of definitions of the task unfolded around the term. -/
  depth : Nat := 0
  /-- Whether the term is inside a term whose type has values of bounded size
  (a test): such a term reads the values that grow, and none of their
  content reaches its result. -/
  reading : Bool := false
  /-- The stricter mode for logarithmic space (see the head of the file). -/
  space : Bool := false

/-- Whether the stricter mode for logarithmic space is on: the environment
variable `CODING_LINT_SPACE` is set. -/
def spaceMode : IO Bool := do return (← IO.getEnv "CODING_LINT_SPACE").isSome

/-- Whether the values of the type `t` have a size bounded by the input: elements
of `Fin n`, Booleans, values of a finite enumeration, and pairs, sums, and
options of these. An argument of such a type cannot grow along a recursion. -/
partial def sizeBounded (t : Expr) (fuel : Nat := 6) : MetaM Bool := do
  if fuel == 0 then return false
  let t ← whnfR t
  if t.isAppOfArity ``Fin 1 || t.isConstOf ``Bool || t.isConstOf ``Unit then return true
  if t.isAppOfArity ``Decidable 1 then return true
  if t.isAppOfArity ``Prod 2 || t.isAppOfArity ``Sum 2 then
    return (← sizeBounded t.getAppArgs[0]! (fuel - 1)) && (← sizeBounded t.getAppArgs[1]! (fuel - 1))
  if t.isAppOfArity ``Option 1 then return ← sizeBounded t.getAppArgs[0]! (fuel - 1)
  if let .const n _ := t then
    if let .inductInfo i ← getConstInfo n then
      if i.isRec || i.numIndices > 0 then return false
      for c in i.ctors do
        let .ctorInfo ci ← getConstInfo c | return false
        if ci.numFields > 0 then return false
      return true
  return false

/-! Parts: what a definition returns as a part of its argument.

A *part* of a parameter at the path `q` (a list of components `1`, `2` of pairs)
is a subterm of the component of the parameter at that path: the component
itself, a field or a component of it, a variable bound by matching it, a suffix,
prefix or sublist of it (`tail`, `drop`, `take`, `dropWhile`, `takeWhile`,
`filter`, `reverse`, `dropLast`), or the component of the result of a definition
that the definition is known to return as a part of its own argument
(`partSummary`), called on such a part. The size of a part is at most the size of
the component, and parts at independent paths are disjoint. -/

/-- The value under `some`, `pure`, `Except.ok`, if the term is one. -/
def unwrapValue? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Option.some 2 then some e.appArg!
  else if e.isAppOfArity ``Pure.pure 4 then some e.appArg!
  else if e.isAppOfArity ``Except.ok 3 then some e.appArg!
  else none

/-- A computation that only lifts a value of another monad (an
`Option` into a budget): the lifted term, else the term. -/
def stripLift (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isAppOfArity `Coding.Budget.ofOption 2 then e.appArg!.consumeMData
  -- (the value of a computation on a budget, when it does not fail)
  else if e.isAppOfArity `Coding.Budget.run 3 then (e.getArg! 1).consumeMData
  else if e.isAppOfArity ``liftM 6 then e.appArg!.consumeMData
  else if e.isAppOfArity ``MonadLift.monadLift 5 then e.appArg!.consumeMData
  else if e.isAppOfArity ``MonadLiftT.monadLift 5 then e.appArg!.consumeMData
  else e

/-- Whether a term returns nothing: a failure. -/
def isFailure (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOf ``Option.none || e.isAppOf `Coding.Budget.fail || e.isAppOf ``Alternative.failure ||
    e.isAppOf ``Except.error

/-- Functions that return a part of their last argument. -/
def partFns : List Name := [``List.tail, ``List.drop, ``List.take, ``List.dropWhile, ``List.takeWhile,
  ``List.filter, ``List.reverse, ``List.dropLast, ``id]

/-- The component at the path `q` of a tuple written out, as far as it is written out. -/
def selectPath (e : Expr) : List Nat → Expr × List Nat
  | [] => (e, [])
  | c :: q =>
    let e' := e.consumeMData
    if e'.isAppOfArity ``Prod.mk 4 && (c == 1 || c == 2) then selectPath (e'.getArg! (c + 1)) q
    else (e, c :: q)

/-- For the variables `xs` of the alternative `i` of a match, the discriminant that
binds each and the component of its value (`0` the whole, `1`, `2` a component of a
pair, under `some` if any) that holds it. -/
def fieldPos (ma : MatcherApp) (i : Nat) (xs : Array Expr) : MetaM (Array (Option (Nat × Nat))) := do
  try
    withLocalDeclD `motive (← inferType ma.motive) fun motive => do
      let m := mkAppN (.const ma.matcherName ma.matcherLevels.toList) (ma.params ++ #[motive] ++ ma.discrs)
      let altT ← forallBoundedTelescope (← inferType m) (some ma.alts.size) fun alts _ => do
        if h : i < alts.size then inferType alts[i] else throwError "alt"
      let k := min xs.size (ma.altNumParams[i]?.getD 0)
      let body ← instantiateForall altT (xs.extract 0 k)
      let args := body.getAppArgs
      let pats := args.extract (args.size - ma.discrs.size) args.size
      return (xs.extract 0 k).map fun x => do
        let j ← pats.findIdx? fun pat => pat.containsFVar x.fvarId!
        let pat := pats[j]!
        let v := (unwrapValue? pat).getD pat
        if v.isAppOfArity ``Prod.mk 4 then
          if v.getArg! 2 |>.containsFVar x.fvarId! then return (j, 1)
          if v.getArg! 3 |>.containsFVar x.fvarId! then return (j, 2)
        return (j, 0)
  catch _ => return #[]

/-- The part where a component goes: a field in the component `c` of a pair goes one
step down the path; a field deeper in a pattern stays at the path (a subterm). -/
def descend (p : PartAt) (c : Nat) : PartAt := if c == 1 || c == 2 then (p.1, p.2 ++ [c]) else p

/-- What the part analysis knows of the variables: where each is a part, and
where the components of each (bound to the value of a call) are. There may be
several places: all of them hold. -/
structure PEnv where
  part : Std.HashMap FVarId (List PartAt) := {}
  comps : Std.HashMap FVarId (List (Nat × PartAt)) := {}

def PEnv.addPart (env : PEnv) (x : FVarId) (ps : List PartAt) : PEnv :=
  if ps.isEmpty then env else { env with part := env.part.insert x ((env.part[x]?.getD []) ++ ps) }

/-- The candidates of a summary: each component of the value, each parameter, and
paths of length at most two. -/
def summaryCandidates (nParams : Nat) : Summary := Id.run do
  let paths : List (List Nat) := [[], [1], [2], [1, 1], [1, 2], [2, 1], [2, 2]]
  let mut out : Summary := []
  for c in [0, 1, 2] do
    for j in [0:nParams] do
      for q in paths do out := out ++ [(c, j, q)]
  return out

/-- A step of a recursion on a budget given by a definition of the task: unfolded. -/
def unfoldStep (body : Expr) : MetaM Expr := do
  let mut fbody ← Core.betaReduce body
  for _ in [0:8] do
    let .const n _ := fbody.getAppFn | break
    unless ← isTask n do break
    let some b ← unfoldDefinition? fbody | break
    fbody ← Core.betaReduce b
  return fbody

/-- The monad of the part analysis: the summaries already computed, by definition and
fuel, so that the summary of a helper is computed once however often it is called. -/
structure PCache where
  byName : Std.HashMap (Name × Nat) Summary := {}
  /-- The summaries of the applications of definitions that are not recursive,
  by the application with its data arguments abstracted. -/
  byApp : Std.HashMap Expr Summary := {}

abbrev PartM := ReaderT PCtx (StateRefT PCache MetaM)

mutual

/-- Where `e` is a part: all the places derived. -/
partial def partOf (self : Option Expr × Summary) (env : PEnv) (e : Expr) (fuel : Nat) :
    PartM (List PartAt) := do
  if fuel == 0 then return []
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e with
  | .fvar x => return env.part[x]?.getD []
  | .proj _ i b =>
    let mut out : List PartAt := []
    if let .fvar x := b.consumeMData then
      out := ((env.comps[x]?.getD []).filter (·.1 == i + 1)).map (·.2)
    return out ++ (← partOf self env b (fuel - 1)).map (descend · (i + 1))
  | _ =>
    let f := e.getAppFn; let args := e.getAppArgs
    let .const n _ := f | return []
    if (n == ``Prod.fst || n == ``Prod.snd) && args.size == 3 then
      let comp := if n == ``Prod.fst then 1 else 2
      let b := args[2]!.consumeMData
      let mut out : List PartAt := []
      if let .fvar x := b then
        out := ((env.comps[x]?.getD []).filter (·.1 == comp)).map (·.2)
      out := out ++ (← callComp self env b comp (fuel - 1))
      return out ++ (← partOf self env b (fuel - 1)).map (descend · comp)
    if let some info ← getProjectionFnInfo? n then
      if !info.fromClass && args.size == info.numParams + 1 then
        return ← partOf self env args[info.numParams]! (fuel - 1)
    if partFns.contains n && args.size ≥ 1 then
      return ← partOf self env args[args.size - 1]! (fuel - 1)
    return []

/-- Where the component `comp` of the value of the call `e` is a part, from the
summary of the function called: all the places. -/
partial def callComp (self : Option Expr × Summary) (env : PEnv) (e : Expr) (comp : Nat)
    (fuel : Nat) : PartM (List PartAt) := do
  if fuel == 0 then return []
  let e := stripLift (← instantiateMVars e).consumeMData.headBeta
  let f := e.getAppFn; let args := e.getAppArgs
  let summ : Summary ← (do
    if let some s := self.1 then
      if f == s || (f.isConst && s.isConst && f.constName! == s.constName!) then return self.2
    -- a parameter that is a function: what is assumed of it
    if let .fvar x := f then
      if let some s := (← read).assumed[x]? then return s
    let .const n _ := f | return []
    -- a recursion on a budget, applied: the summary of its step
    if n == `Coding.Budget.fix && args.size == 4 then
      let F ← Core.betaReduce (← etaExpand args[2]!)
      let s ← lambdaBoundedTelescope F 2 fun xs body => do
        if xs.size < 2 then return ([] : Summary)
        fixSummaryM xs[0]! xs[1]! (← unfoldStep body) (fuel - 1)
      return s.map fun (c, j, q) => (c, j + 3, q)
    if (← isTask n) then
      -- a definition that is not recursive (a reader built from other readers):
      -- its body, with the functions given to it in place
      let envE ← getEnv
      if (Elab.Structural.eqnInfoExt.find? envE n).isNone && (Elab.WF.eqnInfoExt.find? envE n).isNone then
        return ← appSummary e (fuel - 1)
      partSummaryM n (fuel - 1)
    else return [])
  let mut out : List PartAt := []
  for (c, j, q) in summ do
    if c == comp then
      if h : j < args.size then
        let (a, _) := selectPath args[j] q
        out := out ++ (← partOf self env a (fuel - 1))
  return out

/-- The summary of the application `e` of a definition that is not recursive:
the components of its value that are parts of its arguments that are data. The
arguments that are functions, types, instances or proofs stay in place, so that
a reader built from other readers (`parseMap f (parseList parseBit)`) is read
with them; the body of the definition is what is checked. -/
partial def appSummary (e : Expr) (fuel : Nat) : PartM Summary := do
  if fuel == 0 then return []
  let f := e.getAppFn; let args := e.getAppArgs
  let mut dataIdx : Array Nat := #[]
  let mut types : Array Expr := #[]
  for i in [0:args.size] do
    let t ← instantiateMVars (← inferType args[i]!)
    let tw ← whnf t
    unless tw.isForall || tw.isSort || (← isProp t) || (← isClass? t).isSome do
      dataIdx := dataIdx.push i
      types := types.push t
  if dataIdx.isEmpty then return []
  let decls : Array (Name × (Array Expr → PartM Expr)) :=
    (Array.range dataIdx.size).map fun k => (Name.mkNum `y k, fun _ => pure types[k]!)
  withLocalDeclsD decls fun ys => do
    let mut args' := args
    for k in [0:dataIdx.size] do args' := args'.set! dataIdx[k]! ys[k]!
    let e' := mkAppN f args'
    let key ← mkLambdaFVars ys e'
    if let some r := (← get).byApp[key]? then return r
    let some b ← unfoldDefinition? e' | return []
    let body ← Core.betaReduce b
    let mut part : Std.HashMap FVarId (List PartAt) := {}
    for k in [0:ys.size] do part := part.insert ys[k]!.fvarId! [(dataIdx[k]!, [])]
    let pe : PEnv := { part }
    let paths : List (List Nat) := [[], [1], [2], [1, 1], [1, 2], [2, 1], [2, 2]]
    let mut cand : Summary := []
    for c in [0, 1, 2] do
      for j in dataIdx do
        for q in paths do cand := cand ++ [(c, j, q)]
    let r ← checkSummary (mkConst `CodingLint.noSelf) pe body cand fuel
    modify fun st => { st with byApp := st.byApp.insert key r }
    return r

/-- Whether every value that `e` returns has its component `comp` a part of the
parameter `j` at (a path extending) `q`. -/
partial def returnsPart (self : Option Expr × Summary) (env : PEnv) (e : Expr) (comp j : Nat)
    (q : List Nat) (fuel : Nat) : PartM Bool := do
  if fuel == 0 then return false
  let e := (← instantiateMVars e).consumeMData.headBeta
  if isFailure e then return true
  let okAt (ps : List PartAt) : Bool := ps.any fun (j', q') => j' == j && q.isPrefixOf q'
  -- the value `v` returned, read in `env`
  let isPartIn (env : PEnv) (v : Expr) : PartM Bool := do
    let v := v.consumeMData
    let partJ (t : Expr) : PartM Bool := do
      -- (a closed term, such as `[]`, has a bounded size: it counts as a part)
      if !(← instantiateMVars t).hasFVar then return true
      return okAt (← partOf self env t (fuel - 1))
    if comp == 0 then return (← partJ v) || okAt (← callComp self env v 0 (fuel - 1))
    if v.isAppOfArity ``Prod.mk 4 then return ← partJ (v.getArg! (comp + 1))
    if let .fvar x := v then
      if okAt (((env.comps[x]?.getD []).filter (·.1 == comp)).map (·.2)) then return true
    return okAt (← callComp self env v comp (fuel - 1))
  if let some v := unwrapValue? e then return ← isPartIn env v
  match e with
  | .letE n t v b _ =>
    withLetDecl n t v fun x => do
      let env ← bindValue self env x v (fuel - 1)
      returnsPart self env (b.instantiate1 x) comp j q (fuel - 1)
  | _ =>
    if let some ma ← matchMatcherApp? e (alsoCasesOn := true) then
      for ai in [0:ma.alts.size] do
        let ok ← lambdaTelescope ma.alts[ai]! fun xs b => do
          let pos ← fieldPos ma ai xs
          let mut env := env
          for xi in [0:xs.size] do
            if let some (some (dj, c)) := pos[xi]? then
              if h : dj < ma.discrs.size then
                let d := ma.discrs[dj]
                let mut ps := (← partOf self env d (fuel - 1)).map (descend · c)
                if c != 0 then
                  if let .fvar y := d.consumeMData then
                    ps := ps ++ (((env.comps[y]?.getD []).filter (·.1 == c)).map (·.2))
                  ps := ps ++ (← callComp self env d c (fuel - 1))
                env := env.addPart xs[xi]!.fvarId! ps
          returnsPart self env b comp j q (fuel - 1)
        unless ok do return false
      return true
    let f := e.getAppFn; let args := e.getAppArgs
    if let .const n _ := f then
      if (n == ``ite || n == ``dite) && args.size == 5 then
        let br (b : Expr) : PartM Bool := lambdaTelescope b fun _ body => returnsPart self env body comp j q (fuel - 1)
        return (← br args[3]!) && (← br args[4]!)
      if n == ``cond && args.size == 4 then
        return (← returnsPart self env args[2]! comp j q (fuel - 1)) &&
          (← returnsPart self env args[3]! comp j q (fuel - 1))
      -- `x.bind g`, `x >>= g`, `x.map g`: `g` receives the value of `x`
      let bindLike : Option (Expr × Expr × Bool) :=
        if n == ``Option.bind && args.size == 4 then some (args[2]!, args[3]!, false)
        else if n == ``Bind.bind && args.size == 6 then some (args[4]!, args[5]!, false)
        else if n == ``Option.map && args.size == 4 then some (args[3]!, args[2]!, true)
        else if n == ``Functor.map && args.size == 6 then some (args[5]!, args[4]!, true)
        else none
      if let some (x, g, isMap) := bindLike then
        let g ← (do if g.isLambda then pure g else Core.betaReduce (← etaExpand g)) <|> pure g
        if g.isLambda then
          return ← lambdaBoundedTelescope g 1 fun ys body => do
            if ys.size < 1 then return false
            let env ← bindValue self env ys[0]! x (fuel - 1)
            if isMap then return ← isPartIn env body
            returnsPart self env body comp j q (fuel - 1)
    -- a value returned as it is (a pair, a variable, a call)
    isPartIn env e

/-- What is known of a variable bound to the value of `v`. -/
partial def bindValue (self : Option Expr × Summary) (env : PEnv) (x : Expr) (v : Expr)
    (fuel : Nat) : PartM PEnv := do
  let x := x.fvarId!
  let mut env := env.addPart x ((← partOf self env v fuel) ++ (← callComp self env v 0 fuel))
  let mut cs : List (Nat × PartAt) := []
  for c in [1, 2] do
    cs := cs ++ (← callComp self env v c fuel).map (c, ·)
  unless cs.isEmpty do env := { env with comps := env.comps.insert x cs }
  return env

/-- The largest summary that the body checks, assuming it for the recursive calls
(an induction on the calls). -/
partial def checkSummary (selfE : Expr) (pe : PEnv) (body : Expr) (cand : Summary) (fuel : Nat) :
    PartM Summary := do
  let mut cand := cand
  for _ in [0:6] do
    let mut keep : Summary := []
    for (c, j, q) in cand do
      if ← returnsPart (some selfE, cand) pe body c j q fuel then keep := keep ++ [(c, j, q)]
    if keep.length == cand.length then return keep
    cand := keep
  return []

/-- The components of the value of the definition `n` that are parts of one of its
parameters (`Summary`), checked on the definition. -/
partial def partSummaryM (n : Name) (fuel : Nat := 6) : PartM Summary := do
  if fuel == 0 then return []
  if let some r := (← get).byName[(n, fuel)]? then return r
  let r ← partSummaryCore n fuel
  modify fun st => { st with byName := st.byName.insert (n, fuel) r }
  return r

partial def partSummaryCore (n : Name) (fuel : Nat) : PartM Summary := do
  let some (.defnInfo d) := (← getEnv).find? n | return []
  let env ← getEnv
  if (Elab.WF.eqnInfoExt.find? env n).isSome then return []
  let v := match Elab.Structural.eqnInfoExt.find? env n with
    | some ei => ei.value
    | none => d.value
  lambdaTelescope v fun xs0 body0 => do
    -- (a definition whose value is a function not written as one: `Budget.fix F`)
    let t ← whnf (← inferType body0)
    forallTelescope (if t.isForall then t else mkConst ``True) fun ys _ => do
    let xs := xs0 ++ ys
    let body := (mkAppN body0 ys).headBeta
    let pe : PEnv := { part := (Array.range xs.size).foldl (fun m i => m.insert xs[i]!.fvarId! [(i, [])]) {} }
    let selfE : Expr := .const n (d.levelParams.map Level.param)
    -- what the definition requires of its parameters that are functions is assumed
    let mine := (← read).reqs[n]?.getD #[]
    withReader (fun r => { r with assumed := mine.foldl (fun m (i, sm) =>
        if h : i < xs.size then m.insert xs[i].fvarId! sm else m) r.assumed }) do
    -- only the parameters that are data: lists, pairs, inductive values
    checkSummary selfE pe body (summaryCandidates xs.size) (fuel * 8)

/-- The same for the step `fun rec a => body` of a recursion on a budget. -/
partial def fixSummaryM (rec a body : Expr) (fuel : Nat := 48) : PartM Summary := do
  if fuel == 0 then return []
  let pe : PEnv := { part := ({} : Std.HashMap FVarId (List PartAt)).insert a.fvarId! [(0, [])] }
  checkSummary rec pe body (summaryCandidates 1) fuel

end

/-- The components of the value of the definition `n` that are parts of one of its
parameters. -/
def partSummary (n : Name) (pc : PCtx := {}) : MetaM Summary := ((partSummaryM n).run pc).run' {}

/-- The same for the step `fun rec a => body` of a recursion on a budget. -/
def fixSummary (rec a body : Expr) (pc : PCtx := {}) : MetaM Summary :=
  ((fixSummaryM rec a body).run pc).run' {}

/-- Whether the function `g` returns the component `c` of its value as a part of
its argument of index `j`: what a definition requires of a parameter that is a
function, checked on the function given. -/
def fnReturnsPart (g : Expr) (c j : Nat) (pc : PCtx) : MetaM Bool := do
  let t ← whnf (← inferType g)
  unless t.isForall do return false
  forallTelescope t fun ys _ => do
    unless j < ys.size do return false
    let body := (mkAppN g ys).headBeta
    let pe : PEnv := { part := (Array.range ys.size).foldl (fun m i => m.insert ys[i]!.fvarId! [(i, [])]) {} }
    ((returnsPart (none, []) pe body c j [] 48).run pc).run' {}

abbrev RecM := ReaderT RecCtx (StateRefT (Option String) MetaM)

def fail (reason : String) : RecM Unit := modify fun s => s.orElse fun _ => some reason

def mentions (e : Expr) (c : RecCtx) (res : Bool) : Bool :=
  (e.find? fun t => match t with
    | .fvar x => if res then c.res.contains x || c.selfFVar == some x else c.par.contains x
    | .const n _ => res && n == c.self
    | _ => false).isSome

/-- Adds `k` uses of the parameter `r`. -/
def addRoot (m : Array (Nat × Nat)) (r k : Nat) : Array (Nat × Nat) :=
  match m.findIdx? (·.1 == r) with
  | some i => m.set! i (r, m[i]!.2 + k)
  | none => m.push (r, k)

/-- The provenance of a variable bound from the tracked variable
`y`, by the alternative `key`, at the position `slot` of the discriminants. -/
def provFrom (c : RecCtx) (y : FVarId) (key : FVarId) (slot : Nat) (comp : Nat := 0) : Prov :=
  match c.prov.get? y with
  | some p =>
    -- a component of a pair: the component's own provenance, if known
    match p.comps.find? (·.1 == comp) with
    | some (_, q) => { q with parent := some (y, key, slot) }
    | none =>
      { roots := p.roots, parent := some (y, key, slot), isOpaque := p.isOpaque,
        resultPart := p.resultPart,
        path := p.path.map fun q => if comp == 1 || comp == 2 then q ++ [comp] else q }
  | none => { roots := #[] }

/-- For the variables `xs` of the alternative `i` of a match,
the index of the discriminant whose pattern binds each; `none` if unknown. -/
def fieldDiscrs (ma : MatcherApp) (i : Nat) (xs : Array Expr) : MetaM (Array (Option Nat)) := do
  try
    withLocalDeclD `motive (← inferType ma.motive) fun motive => do
      let m := mkAppN (.const ma.matcherName ma.matcherLevels.toList) (ma.params ++ #[motive] ++ ma.discrs)
      let altT ← forallBoundedTelescope (← inferType m) (some ma.alts.size) fun alts _ => do
        if h : i < alts.size then inferType alts[i] else throwError "alt"
      let k := min xs.size (ma.altNumParams[i]?.getD 0)
      let body ← instantiateForall altT (xs.extract 0 k)
      let args := body.getAppArgs
      let pats := args.extract (args.size - ma.discrs.size) args.size
      return (xs.extract 0 k).map fun x =>
        pats.findIdx? fun pat => pat.containsFVar x.fvarId!
  catch _ => return #[]

/-- The variable `x`, then the variables it is part of, each with
the alternative that bound it. -/
partial def provPath (c : RecCtx) (x : FVarId) (fuel : Nat := 64) :
    Array (FVarId × Option (FVarId × Nat)) :=
  match c.prov.get? x with
  | some { parent := some (y, k, j), .. } =>
    if fuel == 0 then #[(x, some (k, j))] else #[(x, some (k, j))] ++ provPath c y (fuel - 1)
  | _ => #[(x, none)]

/-- The provenance of a use of `x` (component `comp`, `0` the whole). -/
def useProv (c : RecCtx) (x : FVarId) (comp : Nat) : Option Prov :=
  match c.prov.get? x with
  | some p => match p.comps.find? (·.1 == comp) with
    | some (_, q) => some q
    | none => some { p with path := p.path.map fun q => if comp == 1 || comp == 2 then q ++ [comp] else q }
  | none => none

/-- Whether two uses (a variable and a component, `0` for the
whole) are of disjoint parts of the input: two components of a variable, or
two variables bound by one alternative of a match on a common variable, or
parts of those. -/
def disjointUses (c : RecCtx) (u v : FVarId × Nat) : Bool := Id.run do
  let (x, cx) := u; let (y, cy) := v
  -- parts of one parameter at independent paths
  if let (some pu, some pv) := (useProv c x cx, useProv c y cy) then
    if let (some qu, some qv) := (pu.path, pv.path) then
      if pu.roots.size == 1 && pv.roots.size == 1 && pu.roots == pv.roots &&
          !(qu.isPrefixOf qv) && !(qv.isPrefixOf qu) then
        return true
  if x == y then return cx != 0 && cy != 0 && cx != cy
  let px := provPath c x; let py := provPath c y
  if px.any (·.1 == y) || py.any (·.1 == x) then return false
  let some ix := px.findIdx? fun e => py.any (·.1 == e.1) | return false
  let some iy := py.findIdx? (·.1 == px[ix]!.1) | return false
  if ix == 0 || iy == 0 then return false
  let a := px[ix - 1]!; let b := py[iy - 1]!
  return a.2.isSome && a.2 == b.2 && a.1 != b.1

/-- The dependencies of the argument of index `i` of a recursive
call on the parameters, from the uses `ua` of its term: one parameter counts
once when the parts of it that are used are disjoint, and as many times as
they are used otherwise. -/
def useRoots (c : RecCtx) (x : FVarId) (comp : Nat) : Array (Nat × Nat) :=
  ((useProv c x comp).map (·.roots)).getD #[]

/-- Whether a use of `x` (component `comp`) is a part of the
parameters although `x` holds (a part of) the result of a recursive call. -/
def usePart (c : RecCtx) (x : FVarId) (comp : Nat) : Bool :=
  match c.prov.get? x with
  | some p => p.resultPart || p.comps.any (·.1 == comp)
  | none => false

/-- Whether a use of `x` is opaque. -/
def useOpaque (c : RecCtx) (x : FVarId) (comp : Nat) : Bool :=
  match c.prov.get? x with
  | some p => p.isOpaque && !(p.comps.any (·.1 == comp))
  | none => false

def argDeps (c : RecCtx) (i : Nat) (ua : Use) : Array (Nat × Nat × Nat) := Id.run do
  let us := ua.uses.toList.filter fun ((x, comp), _) => c.prov.contains x && !(useRoots c x comp).isEmpty
  let mult (x : FVarId) (comp : Nat) (j : Nat) : Nat :=
    ((useRoots c x comp).find? (·.1 == j)).map (·.2) |>.getD 0
  let mut roots : Array Nat := #[]
  for ((x, comp), _) in us do
    for (r, _) in useRoots c x comp do
      unless roots.contains r do roots := roots.push r
  let mut out := #[]
  for j in roots do
    let mine := us.filter fun ((x, comp), _) => mult x comp j > 0
    let count := mine.foldl (fun n ((x, comp), k) => n + k * mult x comp j) 0
    let disj := mine.all (fun ((x, comp), k) => k == 1 && mult x comp j == 1) &&
      mine.all fun (a, _) => mine.all fun (b, _) => a == b || disjointUses c a b
    out := out.push (i, j, if disj then 1 else count)
  return out

/-- Whether the sizes of the arguments can compound from call to
call. Draw an edge from the parameter `j` to the parameter `i`, of weight `w`,
when an argument of index `i` of a recursive call is built from `w` parts of
the parameter `j` (a parameter passed unchanged depends on itself). The sizes
of the arguments after `n` calls are then bounded by the `n`-th power of this
matrix: polynomial in `n` exactly when, in each strongly connected component,
every node receives at most one unit of weight from the component, so that the
component is a single cycle. -/
def depsCheck (n : Nat) (deps : Array (Nat × Nat × Nat)) : Option String := Id.run do
  if n == 0 then return none
  let mut w : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
  for (i, j, k) in deps do
    if i < n && j < n then
      w := w.set! i (w[i]!.set! j (max (w[i]!)[j]! k))
  -- r[a][b]: a path from `a` to `b`, an edge being from `j` to `i`
  let mut r : Array (Array Bool) := Array.replicate n (Array.replicate n false)
  for i in [0:n] do
    for j in [0:n] do
      if (w[i]!)[j]! > 0 then r := r.set! j (r[j]!.set! i true)
  for k in [0:n] do
    for a in [0:n] do
      for b in [0:n] do
        if (r[a]!)[k]! && (r[k]!)[b]! then r := r.set! a (r[a]!.set! b true)
  for i in [0:n] do
    let mut s := 0
    for j in [0:n] do
      if (w[i]!)[j]! > 0 && (j == i || ((r[i]!)[j]! && (r[j]!)[i]!)) then s := s + (w[i]!)[j]!
    if s > 1 then
      return some s!"the arguments of the recursive calls compound: the argument {i} is built from several parts of the arguments that it feeds back into"
  return none

/-- In the stricter mode: a value that grows with the recursion is read. Allowed
when its own type has values of bounded size. -/
def spaceRead (e : Expr) (what : String) : RecM Unit := do
  if (← read).space then
    unless ← (do sizeBounded (← inferType e)) <|> pure false do
      fail s!"space: {what} is read by a test"

/-- In the stricter mode: whether a term is a part of the parameters written
out: a parameter, a variable bound by matching one, a field, or a suffix,
a prefix, or an element. -/
partial def spacePart (c : RecCtx) (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar x => c.par.contains x
  | .proj _ _ b => spacePart c b
  | e' =>
    match e'.getAppFn with
    | .const n _ =>
      let args := e'.getAppArgs
      ([``List.tail, ``List.drop, ``List.take, ``List.dropLast, ``Prod.fst, ``Prod.snd].contains n
        && args.size > 0 && spacePart c args[args.size - 1]!)
    | _ => false

/-- In the stricter mode: whether a term of type `ℕ` is a counter: a part of the
parameters moved by a numeral. -/
partial def spaceCounter (c : RecCtx) (e : Expr) : Bool :=
  let e := e.consumeMData
  if spacePart c e || e.isRawNatLit then true
  else if e.isAppOfArity ``OfNat.ofNat 3 then !e.hasFVar
  else if e.isAppOfArity ``Nat.succ 1 || e.isAppOfArity ``Nat.pred 1 then spaceCounter c e.appArg!
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    spaceCounter c e.getAppArgs[4]! && spaceCounter c e.getAppArgs[5]!
  else false

/-- In the stricter mode: whether an argument of a recursive call keeps the state
of the recursion in logarithmic space: a part of the parameters, a counter, or a
parameter that is a function, called at other indices. -/
def spaceArg (c : RecCtx) (a : Expr) : MetaM Bool := do
  if spacePart c a then return true
  if ← isNat a then return spaceCounter c a
  let a := a.consumeMData
  if a.isLambda then
    return ← lambdaTelescope a fun xs b => do
      let .fvar g := b.getAppFn | return false
      unless c.par.contains g do return false
      -- the arguments mention nothing but the variables of the function
      return b.getAppArgs.all fun t =>
        (t.find? fun u => u.isFVar && !xs.contains u).isNone
  return false

/-- The uses of the recursive call and of its result in `e`, on the worst path. -/
partial def walk (e : Expr) : RecM Use := do
  let c ← read
  if !(mentions e c true) && !(c.inArg && mentions e c false) then return {}
  let skip ← (do
    let t ← inferType e
    if ← isProp t then return true
    return (← whnf t).isSort) <|> pure false
  if skip then return {}
  if !c.reading then
    if ← (do sizeBounded (← inferType e)) <|> pure false then
      return ← withReader (fun (r : RecCtx) => { r with reading := true }) (walk e)
  let e := e.consumeMData
  let head := match e.getAppFn with | .const n _ => toString n | _ => "a function application"
  let seqAll (es : Array Expr) (additive : Bool) : RecM Use := do
    let mut u : Use := {}
    for a in es do
      let under := if additive || !c.additive then c.under else head
      u := u.seq (← withReader (fun c => { c with additive := additive, under := under }) (walk a))
    return u
  match e with
  | .fvar x =>
    if c.selfFVar == some x then
      fail s!"the recursive function is passed to {if c.under == "" then "a function" else c.under}"
      return {}
    if c.res.contains x || (c.inArg && c.par.contains x) then
      if c.reading then
        if c.res.contains x then spaceRead e "a value that grows with the recursion"
        return {}
      unless c.additive do fail s!"a value that grows with the recursion is used under {c.under}"
      return Use.one x 0
    return {}
  | .letE n t v b _ =>
    -- A `let` holding the result of the recursive call: the variable is
    -- tracked, so that the call is counted once however the variable is used.
    if mentions v c true then
      let uv ← withReader (fun c => { c with additive := true }) (walk v)
      let ub ← withLetDecl n t v fun x =>
        withReader (fun c => { c with res := c.res.insert x.fvarId! }) (walk (b.instantiate1 x))
      return uv.seq ub
    walk (b.instantiate1 v)
  | .lam .. =>
    let u ← lambdaTelescope e fun _ b =>
      withReader (fun c => { c with additive := false, under := "a function" }) (walk b)
    if u.calls > 0 || !u.uses.isEmpty then
      fail "the recursive call, or a value that grows with the recursion, is used inside a function"
    return u
  | .proj _ i b =>
    if let .fvar x := b.consumeMData then
      if c.res.contains x || (c.inArg && c.par.contains x) then
        if c.reading then
          if c.res.contains x then spaceRead e "a value that grows with the recursion"
          return {}
        unless c.additive do fail s!"a value that grows with the recursion is used under {c.under}"
        return Use.one x (i + 1)
    walk b
  | .app .. =>
    let args := e.getAppArgs
    let fn := e.getAppFn
    let isSelf := match fn with
      | .const n _ => n == c.self
      | .fvar x => c.selfFVar == some x
      | _ => false
    if let .const n _ := fn then
      if n == `Coding.Budget.run then
        fail "Budget.run is applied to a recursive call: the budget has to be passed along, not started again"
      -- The recursive function mapped over a list: one call per element.
      if [``List.mapM, ``List.forM, ``List.filterMapM, ``List.allM, ``List.anyM].contains n then
        if let some i := args.findIdx? fun a => match a.consumeMData with
            | .fvar x => c.selfFVar == some x | _ => false then
          let mut u : Use := { calls := 1 }
          for j in [0:args.size] do
            if j == i then continue
            let a := args[j]!
            let isList ← (do return (← whnfR (← inferType a)).isAppOfArity ``List 1) <|> pure false
            let bounded ← (do
              let t ← whnfR (← inferType a)
              if t.isAppOfArity ``List 1 then sizeBounded t.getAppArgs[0]! else pure false) <|> pure false
            if isList && !bounded then
              let ua ← withReader (fun c => { c with additive := true, inArg := true }) (walk a)
              if ua.twice then fail "the list of arguments of the recursive calls uses a parameter twice"
              -- As for a single call: no result of a call in the arguments.
              if ua.uses.toList.any fun ((x, comp), _) => c.res.contains x && !usePart c x comp then
                fail "the result of a recursive call is used in the arguments of recursive calls"
              if ua.uses.toList.any fun ((x, comp), _) => useOpaque c x comp then
                fail "the arguments of the recursive calls are computed by an operation that does not keep sizes"
              u := { u with calls := u.calls + ua.calls }
            else
              u := u.seq (← seqAll #[a] false)
          return u
    if isSelf then
      if true then
        unless c.additive || c.reading do fail s!"the result of the recursive call is used under {c.under}"
        if c.reading then spaceRead e "the result of the recursive call"
        if c.inArg then fail "a recursive call inside an argument of a recursive call"
        if args.size < c.params.size then fail "the recursive call is partially applied"
        let mut u : Use := { calls := 1 }
        for i in [0:args.size] do
          let a := args[i]!
          if i < c.params.size && a == c.params[i]! then
            u := { u with deps := u.deps.push (i, i, 1) }
            continue
          -- An argument of a type of bounded size cannot grow.
          if ← (do sizeBounded (← inferType a)) <|> pure false then
            u := u.seq (← seqAll #[a] false)
            continue
          if c.space then
            unless ← spaceArg c a do
              fail s!"space: the argument {i + 1} of the recursive call is built during the recursion"
          let ua ← withReader (fun c => { c with additive := true, inArg := true }) (walk a)
          if ua.twice then fail "an argument of the recursive call uses a parameter twice"
          if i < c.params.size then u := { u with deps := u.deps ++ argDeps c i ua }
          -- The result of a call in an argument of a later call:
          -- nested calls then apply the base case to its own output, and
          -- `rec (n, rec (n, l))` with the base case `l ++ l` is exponential.
          -- Only a value of bounded size read from the result is allowed.
          -- (A part of the argument that the recursion returns, by its own part
          -- summary, is allowed: `selfParts`.)
          if ua.uses.toList.any fun ((x, comp), _) => c.res.contains x && !usePart c x comp then
            fail "the result of a recursive call is used in an argument of a recursive call"
          -- A value computed by an operation that does not keep
          -- sizes (the result of another function, say) is not a part of the
          -- parameters: in an argument, nothing bounds how it grows. (A part
          -- that a helper returns, by its part summary, is allowed.)
          if ua.uses.toList.any fun ((x, comp), _) => useOpaque c x comp then
            fail "an argument of the recursive call is computed by an operation that does not keep sizes"
          for ((x, i), k) in ua.uses do
            if c.res.contains x then
              u := u.seq { uses := ({} : Std.HashMap (FVarId × Nat) Nat).insert (x, i) k }
          u := { u with calls := u.calls + ua.calls }
        return u
    if let .const n _ := fn then
      if let some ma ← matchMatcherApp? e (alsoCasesOn := true) then
        let ud ← seqAll ma.discrs true
        let tRes := ma.discrs.any (mentions · c true)
        if c.space && !c.reading then
          for d in ma.discrs do
            if mentions d c true then
              let ok ← (do
                let t ← whnfR (← inferType d)
                if ← sizeBounded t then return true
                let .const tn _ := t.getAppFn | return false
                let .inductInfo i ← getConstInfo tn | return false
                return !i.isRec) <|> pure false
              unless ok do fail "space: a value that grows with the recursion is taken apart"
        let tPar := ma.discrs.any (mentions · c false)
        let mut ua : Use := {}
        -- The provenance of each discriminant: a tracked
        -- variable, or a computed term, which counts each parameter as many
        -- times as it uses it, and is opaque when computed by an operation that
        -- does not keep sizes; a computed term stands as a variable of its own.
        let mut dsrc : Array FVarId := #[]
        let mut prov0 := c.prov
        -- The provenance of a computed term: the parameters it uses, with
        -- multiplicities, opaque when it goes through an operation that does
        -- not keep sizes.
        let exprProv := fun (d : Expr) => (do
          -- a component of a variable, known to be a part: that part
          let d' := d.consumeMData
          let compOf : Option (FVarId × Nat) :=
            match d' with
            | .proj _ i b => match b.consumeMData with | .fvar y => some (y, i + 1) | _ => none
            | _ =>
              if (d'.isAppOfArity ``Prod.fst 3 || d'.isAppOfArity ``Prod.snd 3) then
                match d'.appArg!.consumeMData with
                | .fvar y => some (y, if d'.isAppOf ``Prod.fst then 1 else 2)
                | _ => none
              else none
          if let some (y, comp) := compOf then
            if let some p := c.prov.get? y then
              if let some (_, q) := p.comps.find? (·.1 == comp) then return q
          let saved ← get
          let ud ← withReader (fun c => { c with inArg := true, additive := true, res := {} }) (walk d)
          let failed := (← get) != saved
          set saved
          let mut m : Array (Nat × Nat) := #[]
          let mut op := failed
          -- A use of a variable bound inside the term (by a `match` of a helper
          -- that was unfolded): how it relates to the parameters is not known here.
          if ud.uses.toList.any fun ((x, _), _) => !c.prov.contains x then op := true
          for ((x, comp), k) in ud.uses do
            if c.prov.contains x then
              -- (a component known to be a part counts as that part)
              for (r, w) in useRoots c x comp do m := addRoot m r (k * w)
              op := op || useOpaque c x comp
          return ({ roots := m, isOpaque := op } : Prov) : RecM Prov)
        -- The components of a discriminant that is a call: those
        -- that the function returns as a part of an argument (its part summary,
        -- or the recursion's own), standing as parts of that argument.
        let mut dcomp : Array (Array (Nat × FVarId)) := #[]
        for d in ma.discrs do
          let mut cs : Array (Nat × FVarId) := #[]
          let f := (stripLift d).getAppFn; let dargs := (stripLift d).getAppArgs
          let isSelfCall := (f.isConst && f.constName! == c.self) || (f.isFVar && c.selfFVar == some f.fvarId!)
          let summ : Summary ← (do
            if isSelfCall then return c.selfParts
            if let .fvar g := f then
              if let some sm := c.pctx.assumed[g]? then return sm
            if let .const g _ := f then
              if (← isTask g) && g != c.self then return ← partSummary g c.pctx
            return [])
          -- the most precise entries first (the longest paths)
          let summ := summ.toArray.qsort (fun a b => a.2.2.length > b.2.2.length) |>.toList
          for (comp, j, q) in summ do
            if cs.any (·.1 == comp) then continue
            if h : j < dargs.size then
              let (a, _) := selectPath dargs[j] q
              let pr ← (do
                if let .fvar y := a.consumeMData then
                  if let some p := c.prov.get? y then return p
                exprProv a)
              unless pr.isOpaque do
                let pid ← mkFreshFVarId
                prov0 := prov0.insert pid { pr with resultPart := isSelfCall, parent := none }
                cs := cs.push (comp, pid)
          dcomp := dcomp.push cs
        if tPar then
          for d in ma.discrs do
            match d.consumeMData with
            | .fvar y => dsrc := dsrc.push y
            | _ =>
              let pid ← mkFreshFVarId
              prov0 := prov0.insert pid (← exprProv d)
              dsrc := dsrc.push pid
        let cProv := { c with prov := prov0 }
        for ai in [0:ma.alts.size] do
          let alt := ma.alts[ai]!
          let u ← lambdaTelescope alt fun xs b => do
            let mut prov := prov0
            if (tPar || dcomp.any (!·.isEmpty)) && xs.size > 0 then
              let ps ← fieldPos ma ai xs
              let key := xs[0]!.fvarId!
              for xi in [0:xs.size] do
                let p : Option Prov := match ps[xi]? with
                  | some (some (j, comp)) =>
                    match (dcomp[j]?.getD #[]).find? (·.1 == comp) with
                    | some (_, pid) => some (provFrom cProv pid key j)
                    | none =>
                      if !tPar then none
                      else if h : j < dsrc.size then some (provFrom cProv dsrc[j] key j comp)
                      else some { roots := #[], isOpaque := true }
                  | _ => if tPar then some { roots := #[], isOpaque := true } else none
                if let some p := p then prov := prov.insert xs[xi]!.fvarId! p
            withReader (fun c => { c with
              res := if tRes then xs.foldl (fun s x => s.insert x.fvarId!) c.res else c.res,
              par := if tPar then xs.foldl (fun s x => s.insert x.fvarId!) c.par else c.par,
              prov })
              (walk b)
          ua := ua.alt u
        let ur ← seqAll ma.remaining false
        return (ud.seq ua).seq ur
      if n == ``ite && args.size == 5 then
        let uc ← seqAll #[args[1]!, args[2]!] false
        return uc.seq ((← walk args[3]!).alt (← walk args[4]!))
      if n == ``dite && args.size == 5 then
        let uc ← seqAll #[args[1]!, args[2]!] false
        let br (b : Expr) : RecM Use := lambdaTelescope b fun _ body => walk body
        return uc.seq ((← br args[3]!).alt (← br args[4]!))
      if n == ``cond && args.size == 4 then
        let uc ← seqAll #[args[1]!] false
        return uc.seq ((← walk args[2]!).alt (← walk args[3]!))
      if (n == ``Prod.fst || n == ``Prod.snd) && args.size == 3 then
        if let .fvar x := args[2]!.consumeMData then
          if c.res.contains x || (c.inArg && c.par.contains x) then
            if c.reading then
              if c.res.contains x then spaceRead e "a value that grows with the recursion"
              return {}
            unless c.additive do fail s!"a value that grows with the recursion is used under {c.under}"
            return Use.one x (if n == ``Prod.fst then 1 else 2)
      -- A fold inside the term: when its step uses its accumulator once and
      -- under operations that add to its size, the result adds to the size
      -- of the initial value; when its step uses the element in that way
      -- too, the result adds to the size of the list.
      if (n == ``List.foldl || n == ``List.foldr) && args.size == 5 && !c.reading && c.depth < 16 then
        let accI := if n == ``List.foldl then 0 else 1
        let F ← (do Core.betaReduce (← etaExpand args[2]!)) <|> pure args[2]!
        let (okAcc, okElem) ← lambdaBoundedTelescope F 2 fun xs body => do
          if xs.size < 2 then return (false, false)
          let free (x : Expr) : RecM Bool := (do sizeBounded (← inferType x)) <|> pure false
          let run (x : Expr) : RecM Bool := do
            if ← free x then return true
            let res := ({} : FVarIdSet).insert x.fvarId!
            let (u, reason) ← ((walk body).run
              { self := .anonymous, params := #[], res, depth := c.depth + 1, space := c.space }).run none
            return reason.isNone && !u.twice
          return (← run xs[accI]!, ← run xs[1 - accI]!)
        let uf ← seqAll #[args[2]!] false
        let ui ← seqAll #[args[3]!] (c.additive && okAcc)
        let ul ← seqAll #[args[4]!] (c.additive && okAcc && okElem)
        return (uf.seq ui).seq ul
      -- A field of a structure: a part of its argument, as a projection is.
      if let some info ← getProjectionFnInfo? n then
        if !info.fromClass && args.size == info.numParams + 1 then
          if let .fvar x := args[info.numParams]!.consumeMData then
            if c.res.contains x || (c.inArg && c.par.contains x) then
              if c.reading then
                if c.res.contains x then spaceRead e "a value that grows with the recursion"
                return {}
              unless c.additive do fail s!"a value that grows with the recursion is used under {c.under}"
              return Use.one x (info.i + 1)
          return ← seqAll args c.additive
      -- An index into a list: `l.drop n` and `l.take n` are parts
      -- of `l` whatever `n` is, so `n` is only read. A parser can thus pass
      -- on what is left as `l.drop n`, for `n` taken from an earlier result.
      if c.space && !c.reading && [``List.headD, ``List.head?, ``List.tail, ``List.getLast?, ``List.getD,
          ``List.drop, ``List.take, ``List.dropLast, ``List.filter, ``GetElem?.getElem?,
          ``GetElem.getElem].contains n && args.any (mentions · c true) then
        fail s!"space: a value that grows with the recursion is taken apart by {n}"
      if (n == ``List.drop || n == ``List.take) && args.size == 3 then
        let un ← withReader (fun (r : RecCtx) => { r with reading := true }) (walk args[1]!)
        return un.seq (← seqAll #[args[2]!] c.additive)
      -- A number clamped by a value that is the same at every
      -- call (it mentions neither the parameters nor the results): `min r k`
      -- is at most `k` whatever `r` is, so `r` is only read.
      if c.inArg && ((n == ``Min.min && args.size == 4) || (n == ``Nat.min && args.size == 2)) then
        let a := args[args.size - 2]!; let b := args[args.size - 1]!
        let fixed (t : Expr) : Bool := !(mentions t c true) && !(mentions t c false)
        if ← isNat a then
          if fixed b && mentions a c true then
            return ← withReader (fun (r : RecCtx) => { r with reading := true }) (walk a)
          if fixed a && mentions b c true then
            return ← withReader (fun (r : RecCtx) => { r with reading := true }) (walk b)
      let isCtor := match (← getEnv).find? n with | some (.ctorInfo _) => true | _ => false
      if isCtor || [``HAdd.hAdd, ``HAppend.hAppend, ``Nat.succ, ``Nat.cast, ``id, ``Nat.add,
          ``List.append, ``Int.ofNat, ``Max.max, ``Min.min, ``Prod.fst, ``Prod.snd, ``Nat.bit,
          ``Insert.insert, ``Bool.and, ``Bool.or, ``Bool.not, ``and, ``or, ``not, ``Bool.toNat,
          ``Option.getD, ``Option.isSome, ``Option.isNone, ``List.reverse, ``Nat.pred,
          ``List.length, ``Union.union, ``Decidable.decide, ``Pure.pure, `Coding.Budget.ofOption,
          ``List.flatten, ``List.toFinset, ``Option.some,
          -- a part of the argument
          ``List.headD, ``List.head?, ``List.tail, ``List.getLast?, ``List.getD, ``List.drop,
          ``List.take, ``List.dropLast, ``List.filter, ``GetElem?.getElem?,
          ``GetElem.getElem].contains n then
        return ← seqAll args c.additive
      if n == ``HDiv.hDiv && args.size == 6 then
        return (← seqAll #[args[4]!] c.additive).seq (← seqAll #[args[5]!] false)
      -- `x.bind g`, `x.map g` on options: `g` receives the value of `x`, as a `match` would.
      let optFn : Option (Expr × Expr) :=
        if n == ``Option.bind && args.size == 4 then some (args[2]!, args[3]!)
        else if n == ``Option.map && args.size == 4 then some (args[3]!, args[2]!)
        else if n == ``Bind.bind && args.size == 6 then some (args[4]!, args[5]!)
        else if n == ``Functor.map && args.size == 6 then some (args[5]!, args[4]!)
        else none
      if let some (x, g) := optFn then
        let g ← if g.isLambda then pure g else (do Core.betaReduce (← etaExpand g)) <|> pure g
        if g.isLambda then
          let ux ← seqAll #[x] c.additive
          let tRes := mentions x c true
          let tPar := mentions x c false
          -- The source of the bound value, as for a discriminant.
          let mut src : Option FVarId := none
          let mut prov0 := c.prov
          if tPar && !tRes then
            match x.consumeMData with
            | .fvar y => src := some y
            | _ =>
              let pid ← mkFreshFVarId
              let saved ← get
              let ud ← withReader (fun c => { c with inArg := true, additive := true }) (walk x)
              let failed := (← get) != saved
              set saved
              let mut m : Array (Nat × Nat) := #[]
              let mut op := failed
              -- A use of a variable bound inside the term (by a `match` of a helper
              -- that was unfolded): how it relates to the parameters is not known here.
              if ud.uses.toList.any fun ((y, _), _) => !c.prov.contains y then op := true
              for ((y, comp), k) in ud.uses do
                if c.prov.contains y then
                  -- (a component known to be a part counts as that part)
                  for (r, w) in useRoots c y comp do m := addRoot m r (k * w)
                  op := op || useOpaque c y comp
              prov0 := prov0.insert pid { roots := m, isOpaque := op }
              src := some pid
          let cProv := { c with prov := prov0 }
          -- The components of the value bound that the function
          -- called returns as parts of an argument (its part summary, or the
          -- recursion's own): they stand as parts of that argument.
          let mut bcomps : Array (Nat × Prov) := #[]
          do
            let f := (stripLift x).getAppFn; let xargs := (stripLift x).getAppArgs
            let isSelfCall := (f.isConst && f.constName! == c.self) || (f.isFVar && c.selfFVar == some f.fvarId!)
            let summ : Summary ← (do
              if isSelfCall then return c.selfParts
              if let .fvar g := f then
                if let some sm := c.pctx.assumed[g]? then return sm
              if let .const n' _ := f then
                if (← isTask n') && n' != c.self then return ← partSummary n' c.pctx
              return [])
            let summ := summ.toArray.qsort (fun a b => a.2.2.length > b.2.2.length) |>.toList
            for (comp, j, q) in summ do
              if bcomps.any (·.1 == comp) then continue
              if h : j < xargs.size then
                let (a, _) := selectPath xargs[j] q
                let pr ← (do
                  if let .fvar y := a.consumeMData then
                    if let some p := c.prov.get? y then return p
                  let saved ← get
                  let ud ← withReader (fun c => { c with inArg := true, additive := true, res := {} }) (walk a)
                  let failed := (← get) != saved
                  set saved
                  let mut m : Array (Nat × Nat) := #[]
                  let mut op := failed
                  -- A use of a variable bound inside the term (by a `match` of a helper
                  -- that was unfolded): how it relates to the parameters is not known here.
                  if ud.uses.toList.any fun ((y, _), _) => !c.prov.contains y then op := true
                  for ((y, comp), k) in ud.uses do
                    if c.prov.contains y then
                      -- (a component known to be a part counts as that part)
                      for (r, w) in useRoots c y comp do m := addRoot m r (k * w)
                      op := op || useOpaque c y comp
                  return ({ roots := m, isOpaque := op } : Prov))
                unless pr.isOpaque do
                  bcomps := bcomps.push (comp, { pr with resultPart := isSelfCall, parent := none })
          let ug ← lambdaTelescope g fun xs b =>
            let base : Prov :=
              if mentions x c true then { roots := #[] }
              else match src with
                | some y => provFrom cProv y xs[0]!.fvarId! 0
                | none => { roots := #[], isOpaque := true }
            let base := match bcomps.find? (·.1 == 0) with
              | some (_, q) => q
              | none => base
            withReader (fun c => { c with
              res := if tRes then c.res.insert xs[0]!.fvarId! else c.res,
              par := if tPar then c.par.insert xs[0]!.fvarId! else c.par,
              -- The result of a recursive call is not a part
              -- of the parameter: it does not count in the dependencies,
              -- except for the parts that the recursion returns.
              prov := if !tPar && bcomps.isEmpty then c.prov
                else prov0.insert xs[0]!.fvarId! { base with comps := bcomps.filter (·.1 != 0) } })
              (walk b)
          return ux.seq ug
      if n == ``HSub.hSub && args.size == 6 then
        return (← seqAll #[args[4]!] c.additive).seq (← seqAll #[args[5]!] false)
      if n == ``HMul.hMul && args.size == 6 then
        let a := args[4]!; let b := args[5]!
        if !a.hasFVar then return ← seqAll #[b] c.additive
        if !b.hasFVar then return ← seqAll #[a] c.additive
      -- A definition of the task that is not recursive: what is checked is
      -- its body, with the arguments in place of the parameters.
      if c.depth < 16 && (← isTask n) then
        let env ← getEnv
        if (Elab.Structural.eqnInfoExt.find? env n).isNone && (Elab.WF.eqnInfoExt.find? env n).isNone then
          let unfolded : Option Expr ← (unfoldDefinition? e : MetaM (Option Expr))
          if let some e' := unfolded then
            let e' ← Core.betaReduce e'
            return ← withReader (fun (r : RecCtx) => { r with depth := r.depth + 1 }) (walk e')
    return (← seqAll #[fn] false).seq (← seqAll args false)
  | _ => return {}

/-- Whether the recursion of the structural definition `self` is accepted;
otherwise the reason. -/
def recCheck (self : Name) (params : Array Expr) (body : Expr) (pctx : PCtx := {}) : MetaM (Option String) := do
  let par := params.foldl (fun (s : FVarIdSet) x => s.insert x.fvarId!) {}
  let prov := (params.zipIdx).foldl (fun (m : Std.HashMap FVarId Prov) (x, j) =>
    if x.isFVar then m.insert x.fvarId! { roots := #[(j, 1)], path := some [] } else m) {}
  -- (the summary of the recursion itself, under what is assumed of its parameters)
  let mine : Array (Nat × Summary) := (params.zipIdx).filterMap fun (x, i) =>
    if x.isFVar then (pctx.assumed[x.fvarId!]?).map (i, ·) else none
  let selfParts ← partSummary self { pctx with reqs := pctx.reqs.insert self mine }
  let space ← spaceMode
  let (u, reason) ← ((walk body).run { self, params, par, prov, selfParts, pctx, space }).run none
  if reason.isSome then return reason
  if let some m := depsCheck params.size u.deps then return some m
  if u.calls > 1 then return some "two recursive calls on the same path"
  if u.twice then return some "the result of the recursive call is used twice"
  return none

/-- Whether the recursion `fun rec a => body` given to `Budget.fix` is
accepted; otherwise the reason. The budget bounds the number of calls; what
is checked is that no value doubles from call to call. -/
def fixCheck (rec a : Expr) (body : Expr) (pctx : PCtx := {}) : MetaM (Option String) := do
  if ← spaceMode then return some "space: a recursion on a budget"
  let par := ({} : FVarIdSet).insert a.fvarId!
  let prov := ({} : Std.HashMap FVarId Prov).insert a.fvarId! { roots := #[(0, 1)], path := some [] }
  let selfParts ← fixSummary rec a body pctx
  let (u, reason) ← ((walk body).run
    { self := .anonymous, selfFVar := some rec.fvarId!, params := #[a], par, prov, selfParts, pctx }).run none
  if reason.isSome then return reason
  if let some m := depsCheck 1 u.deps then return some m
  if u.twice then return some "the result of a recursive call is used twice"
  return none

/-- Whether the step `f` of a fold is accepted; otherwise the reason. A fold
is a recursion with one call per element, whose result is the accumulator,
the parameter of `f` of index `acc`: as for a recursion, the step has to use
it at most once and under operations that add to its size. An accumulator of
a type of bounded size is free. -/
def stepCheck (f : Expr) (acc : Nat) : MetaM (Option String) := do
  let F ← Core.betaReduce (← etaExpand f)
  lambdaBoundedTelescope F 2 fun xs body => do
    if xs.size < 2 then return some "the step is not a function of two arguments"
    let x := xs[acc]!
    if ← (do sizeBounded (← inferType x)) <|> pure false then return none
    -- A step given by a definition of the task: its body is what is checked.
    let mut body ← Core.betaReduce body
    for _ in [0:8] do
      let .const n _ := body.getAppFn | break
      unless ← isTask n do break
      let some b ← unfoldDefinition? body | break
      body ← Core.betaReduce b
    let res := ({} : FVarIdSet).insert x.fvarId!
    let (u, reason) ← ((walk body).run { self := .anonymous, params := #[], res, space := ← spaceMode }).run none
    if reason.isSome then return reason
    if u.twice then return some "the accumulator is used twice"
    return none

/-- What the part analysis may use in the definition being traversed. -/
def curPCtx : M PCtx := do
  let st ← get
  return { reqs := st.partReqs, assumed := st.curPartReqs.foldl (fun m (i, sm) =>
    if h : i < st.curParams.size then
      if st.curParams[i].isFVar then m.insert st.curParams[i].fvarId! ((m[st.curParams[i].fvarId!]?.getD []) ++ sm) else m
    else m) {} }

/-- Runs the check of a recursion. When it fails and the definition being
traversed has parameters that are functions (the reader of an element, given to
the reader of a list), the check is run again assuming that such a parameter
returns one component of its value as a part of one of its arguments; the
assumption under which it passes, on as few parameters as possible, becomes a
requirement of the definition, checked wherever it is applied. -/
def checkAssuming (check : PCtx → MetaM (Option String)) : M (Option String) := do
  let base ← curPCtx
  let r ← check base
  if r.isNone then return none
  let st ← get
  let mut fps : Array Nat := #[]
  for i in [0:st.curParams.size] do
    let x := st.curParams[i]!
    if x.isFVar then
      let t ← whnf (← inferType x)
      if t.isForall && !(← isProp t) && !(← isProp (← inferType x)) then fps := fps.push i
  if fps.isEmpty then return r
  let mk (is : Array Nat) (cand : Nat × Nat × List Nat) : PCtx :=
    { base with assumed := is.foldl (fun m i =>
        let x := st.curParams[i]!.fvarId!
        m.insert x ((m[x]?.getD []) ++ [cand])) base.assumed }
  for cand in [(2, 0, []), (0, 0, []), (1, 0, []), (2, 1, []), (0, 1, []), (1, 1, [])] do
    if (← check (mk fps cand)).isNone then
      let mut keep := fps
      for i in fps do
        let k' := keep.filter (· != i)
        if (← check (mk k' cand)).isNone then keep := k'
      for i in keep do
        modify fun s => { s with curPartReqs := s.curPartReqs.push (i, [cand]) }
      return none
  return r

mutual

partial def visit (e : Expr) (small : Option Reqs := none) : M Unit := do
  let skip ← (do
    let t ← inferType e
    if ← isProp t then return true
    return (← whnf t).isSort) <|> pure false
  if skip then return
  match e with
  | .const n ls => visitConst n ls #[]
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let mut smallArgs : Option Reqs := none
    if let .const n _ := f then
      if (n == `Coding.Budget.raw || n == `Coding.Budget.mk) then
        emitFlag "opaque" s!"{n}, which is for proofs only"
      if n == `Coding.Budget.fix && args.size ≥ 3 then
        -- A recursion on a budget: the body is traversed as any definition,
        -- and checked for values that double from call to call.
        let F ← Core.betaReduce (← etaExpand args[2]!)
        let ok ← lambdaBoundedTelescope F 2 fun xs body => do
          if xs.size < 2 then return false
          for x in xs do
            modify fun s => { s with fv := s.fv.insert x.fvarId! {} }
          visit body
          -- A step given by a definition of the task: its body is
          -- what is checked (as for a fold), so that its part summary is found.
          let fbody ← unfoldStep body
          match ← checkAssuming (fun pc => fixCheck xs[0]! xs[1]! fbody pc) with
          | some r => emitFlag (if r.startsWith "space: " then "space" else "recursion") s!"on a budget: {r}"
          | none => modify fun s => { s with out := s.out.insert s!"BUDGET\t{s.field}\t{s.cur}" }
          return true
        unless ok do emitFlag "recursion" "Budget.fix is not applied to a function of the recursive call and of the argument"
        for a in args[3:] do visit a
        return
    if let .const n ls := f then
      if boundedFirst.contains n || boundedAll.contains n then
        let mut first := true
        for a in args do
          if ← isNat a then
            if first || boundedAll.contains n then
              need (← countReqs a) "iteration bound" s!"{n} {← pp a}"
            first := false
      if n == ``HPow.hPow && args.size == 6 then
        let a := args[4]!; let b := args[5]!
        let r1 ← (do
          let some ra ← fixedReqs a | return none
          unless ← isNat b do return none
          let some rb ← countReqs b | return none
          return some (ra ++ rb) : M (Option Reqs))
        let r2 ← (do
          if r1.isSome then return r1
          unless ← isNat a do return none
          let some ra ← countReqs a | return none
          let some rb ← fixedReqs b | return none
          return some (ra ++ rb) : M (Option Reqs))
        need r2 "power" s!"{← pp a} ^ {← pp b}"
      if n == `Monoid.npow && args.size == 4 then
        let r ← (do
          let some ra ← fixedReqs args[3]! | return none
          let some rb ← countReqs args[2]! | return none
          return some (ra ++ rb) : M (Option Reqs))
        need r "power" s!"{← pp args[3]!} ^ {← pp args[2]!}"
      if piEnum.contains n && args.size ≥ 1 then
        need (← fixedReqs args[0]!) "enumeration" s!"functions from {← pp args[0]!}"
      if badEnum.contains n then
        let tys ← args.filterM fun a => (do return (← whnf (← inferType a)).isSort) <|> pure false
        emitFlag "enumeration" s!"{n} {" | ".intercalate (← tys.mapM pp).toList}"
      if (n == ``List.foldl || n == ``List.foldr) && args.size ≥ 3 then
        if let some r ← stepCheck args[2]! (if n == ``List.foldl then 0 else 1) then
          emitFlag (if r.startsWith "space: " then "space" else "recursion") s!"the step of {n}: {r}"
      if n == ``Nat.digits && args.size ≥ 1 then
        -- In base 0 or 1 the digits of a number are as many as its value.
        let base ← (do return (← instantiateMVars (← whnf args[0]!)).rawNatLit?) <|> pure none
        let ok : Bool := match args[0]!.nat?, base with
          | some k, _ => decide (k ≥ 2)
          | none, some k => decide (k ≥ 2)
          | none, none => false
        unless ok do emitFlag "iteration bound" s!"Nat.digits in the base {← pp args[0]!}, which is not a numeral at least 2"
      if iterators.contains n then
        for a in args do
          if let some b := rangeBound? a then
            if let some r ← countReqs b then smallArgs := some r
        if [``Nat.decidableBallLT, ``Nat.decidableExistsLT, ``Nat.decidableBallLE,
            ``Nat.decidableExistsLE].contains n && args.size ≥ 1 then
          if let some r ← countReqs args[0]! then smallArgs := some r
      if (← isTask n) && !skipped n && !(← get).active.contains n then
        let reqs ← summary n
        if reqs.any (fun r => r.1 ≥ args.size) then
          let e' ← Core.betaReduce (← etaExpand e)
          if e'.isLambda then
            visit e' small
            return
      visitConst n ls args
    else
      visit f
    for a in args do visit a smallArgs
  | .lam .. =>
    lambdaTelescope e fun xs b => do
      for i in [0:xs.size] do
        let x := xs[i]!
        let t ← inferType x
        let fixedIf ← finiteFixedType t
        let countIf := if i == 0 && small.isSome && (← isNat x) then small else fixedIf
        let st : FV := FV.mk fixedIf countIf
        modify fun s => { s with fv := s.fv.insert x.fvarId! st }
      visit b
  | .letE n t v b _ =>
    visit v
    withLetDecl n t v fun x => do
      let fixedIf ← fixedReqs v
      let countIf ← (do if ← isNat v then countReqs v else pure none : M (Option Reqs))
      let st : FV := FV.mk fixedIf countIf
      modify fun s => { s with fv := s.fv.insert x.fvarId! st }
      visit (b.instantiate1 x)
  | .mdata _ b => visit b small
  | .proj _ _ b => visit b
  | _ => pure ()

/-- A constant applied to `args`: a constant of another module is reported; a
definition of the task is summarized, and its requirements are checked on
the arguments. -/
partial def visitConst (n : Name) (ls : List Level) (args : Array Expr) : M Unit := do
  let _ := ls
  let info ← getConstInfo n
  let st ← get
  unless ← isTask n do
    modify fun s => { s with out := s.out.insert s!"LEAF\t{s.field}\t{s.cur}\t{n}" }
    unless known.contains n.toString || (← structural n) || (← symbolic n) do
      let isRec := match info with | .recInfo _ => true | _ => false
      unless isRec || nameHas n ".brecOn" || nameHas n "WellFounded" do
        emitFlag "library" s!"{n} is not among the library functions that the linter knows"
    if (← spaceMode) && notSpace.contains n.toString then
      emitFlag "space" s!"{n} is not known to run in logarithmic space"
    let recursive ← (match info with
      | .recInfo r => do
        let .inductInfo i ← getConstInfo r.getMajorInduct | return true
        return i.isRec
      | _ => pure (nameHas n ".brecOn" || n == ``WellFounded.fix || n == `WellFounded.Nat.fix))
    if recursive && !skipped st.cur then emitFlag "recursion" s!"direct use of {n}"
    return
  if skipped n then return
  -- The size of an instance is fixed by the problem file, which is frozen and
  -- reviewed: its value is a count, and its computation is not traversed (a
  -- statement could not change it).
  if n == `Problem.size then return
  if st.active.contains n then
    if n == st.cur then
      let unchanged := (Array.range st.curParams.size).map fun i =>
        i < args.size && args[i]! == st.curParams[i]!
      modify fun s => { s with selfCalls := s.selfCalls.push unchanged }
    else emitFlag "recursion" s!"mutual recursion with {n}"
    return
  let reqs ← summary n
  for (i, fixed) in reqs do
    if h : i < args.size then
      let a := args[i]
      if fixed then
        need (← fixedReqs a) "argument" s!"parameter {i + 1} of {n} has to be fixed, receives {← pp a}"
      else
        need (← countReqs a) "argument" s!"parameter {i + 1} of {n} has to be a count, receives {← pp a}"
    else
      emitFlag "argument" s!"{n} is partially applied, its parameter {i + 1} cannot be checked"
  -- What the definition requires of its parameters that are functions: the
  -- function given returns that component of its value as a part of its argument.
  for (i, sm) in (← get).partReqs[n]?.getD #[] do
    for (c, j, _) in sm do
      if h : i < args.size then
        let a := args[i].consumeMData
        let st ← get
        -- a parameter of the definition being traversed: it requires the same
        if let some k := st.curParams.findIdx? (· == a) then
          unless st.curPartReqs.contains (k, [(c, j, [])]) do
            modify fun s => { s with curPartReqs := s.curPartReqs.push (k, [(c, j, [])]) }
        else unless ← fnReturnsPart a c j (← curPCtx) do
          emitFlag "argument" s!"parameter {i + 1} of {n} has to return a part of its argument (it is passed on to a recursive call), which is not found for {← pp a}"
      else
        emitFlag "argument" s!"{n} is partially applied, its parameter {i + 1} cannot be checked"

/-- The requirements on the parameters of a definition of the task, after its
body was traversed. -/
partial def summary (n : Name) : M Reqs := do
  if let some r := (← get).summaries[n]? then return r
  let info ← getConstInfo n
  let env ← getEnv
  let saved ← get
  modify fun s => { s with cur := n, curParams := #[], curReqs := #[], selfCalls := #[], curPartReqs := #[] }
  modify fun s => { s with active := s.active.insert n }
  let mut reqs : Reqs := #[]
  match info with
  | .defnInfo d =>
    let structural := Elab.Structural.eqnInfoExt.find? env n
    let wf := Elab.WF.eqnInfoExt.find? env n
    let v := match structural, wf with
      | some ei, _ => ei.value
      | _, some ei => ei.value
      | _, _ => d.value
    reqs ← lambdaTelescope v fun xs body => do
      for i in [0:xs.size] do
        -- A parameter can be required to be fixed only when its type is of
        -- the fixed part: an instance or a structure never is.
        let t ← instantiateMVars (← inferType xs[i]!)
        let clean := isFixedParam t && (← fixedReqs t).isSome
        let st : FV := FV.mk (if clean then some #[(i, true)] else none) (some #[(i, false)])
        modify fun s => { s with fv := s.fv.insert xs[i]!.fvarId! st }
      modify fun s => { s with curParams := xs }
      visit body
      let st ← get
      let mut rs : Reqs := st.curReqs.foldl (fun a r => if a.contains r then a else a.push r) #[]
      if wf.isSome then
        emitFlag "recursion" "well-founded recursion"
      else if let some ei := structural then
        let mut reason : Option String := none
        if ei.declNames.size > 1 then reason := some "mutual recursion"
        if reason.isNone then reason ← checkAssuming (fun pc => recCheck n xs body pc)
        if reason.isNone then
          for (i, _) in rs do
            if st.selfCalls.any fun u => !u[i]! then
              reason := some s!"parameter {i + 1}, used as a bound or as an arity, changes in the recursive call"
        match reason with
        | some r => emitFlag (if r.startsWith "space: " then "space" else "recursion") r
        | none =>
          for i in [0:xs.size] do
            if (← isNat xs[i]!) && st.selfCalls.any fun u => !u[i]! then
              if !rs.contains (i, false) then rs := rs.push (i, false)
          modify fun s => { s with out := s.out.insert s!"RECOK\t{s.field}\t{n}" }
      return rs
  | .opaqueInfo _ => emitFlag "opaque" "opaque definition"
  | .axiomInfo _ => emitFlag "opaque" "axiom"
  | .recInfo r =>
    if let .inductInfo i ← getConstInfo r.getMajorInduct then
      if i.isRec && !skipped saved.cur then
        emitFlagAt saved.cur "recursion" s!"direct use of {n}"
  | _ => pure ()
  modify fun s => { s with cur := saved.cur, curParams := saved.curParams }
  modify fun s => { s with curReqs := saved.curReqs, selfCalls := saved.selfCalls }
  modify fun s => { s with partReqs := s.partReqs.insert n s.curPartReqs, curPartReqs := saved.curPartReqs }
  modify fun s => { s with active := saved.active, summaries := s.summaries.insert n reqs }
  return reqs

end

/-- The `n` such that `Fin n` is a summand, or a factor, of the type `t`. -/
partial def summands (t : Expr) (fuel : Nat) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let t ← whnf t
  if t.isAppOfArity ``Fin 1 then
    let n := t.getAppArgs[0]!
    return #[n, ← instantiateMVars (← whnfR n)]
  if t.isAppOfArity ``Sum 2 || t.isAppOfArity ``Prod 2 then
    return (← summands t.getAppArgs[0]! (fuel - 1)) ++ (← summands t.getAppArgs[1]! (fuel - 1))
  if t.isAppOfArity ``Option 1 then return ← summands t.getAppArgs[0]! (fuel - 1)
  return #[]

def fieldsOfM (c : Name) (wanted : List Name) : M Unit := do
  let info ← getConstInfo c
  lambdaTelescope info.value! fun ps body => do
    let body ← whnf body
    let .const ctor _ := body.getAppFn | throwError "{c}: not a structure instance"
    let .ctorInfo ci ← getConstInfo ctor | throwError "{c}: not a structure instance"
    let fields := getStructureFields (← getEnv) ci.induct
    let args := body.getAppArgs
    for p in ps do
      let fixed := isFixedParam (← instantiateMVars (← inferType p))
      let r : Option Reqs := if fixed then some #[] else none
      let st : FV := FV.mk r r
      modify fun s => { s with fv := s.fv.insert p.fvarId! st }
    for i in [0:fields.size] do
      if wanted.contains fields[i]! then
        modify fun (s : St) => { s with field := toString fields[i]!, cur := c, summaries := {}, partReqs := {}, curPartReqs := #[] }
        modify fun (s : St) => { s with active := {}, curReqs := #[], curParams := #[] }
        let fld ← etaExpand args[ci.numParams + i]!
        let some iu := fields.findIdx? (· == `Univ) | visit fld
        -- A field of the encoding: its first argument is the instance, and
        -- the sizes of the summands of the universe of that instance are counts.
        let .lam nm t _ _ := fld | visit fld
        withLocalDeclD nm t fun x => do
          modify fun (s : St) => { s with fv := s.fv.insert x.fvarId! {} }
          let bounds ← summands (mkApp args[ci.numParams + iu]! x).headBeta 8
          modify fun (s : St) => { s with univBounds := bounds }
          visit (← Core.betaReduce (mkApp fld x))
          modify fun (s : St) => { s with univBounds := #[] }

/-- The theorems of the namespace `Spec.Bound` in the module `Spec`. -/
def certificates : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == `Spec) | return #[]
  let mut out := #[]
  for n in env.header.moduleData[idx]!.constNames do
    if (`Spec.Bound).isPrefixOf n && !n.isInternal then
      if let some (.thmInfo _) := env.find? n then out := out.push n
  return out

def fieldsOf (c : Name) (wanted : List Name) : MetaM (Array String) := do
  let (_, s) ← (fieldsOfM c wanted).run { certs := ← certificates }
  return s.out.toArray.qsort (· < ·)

run_meta do
  for l in ← fieldsOf `Spec.encoding [`deceq, `fintype, `relBool] do IO.println l
  for l in ← fieldsOf `Spec.decoding [`dec] do IO.println l
  IO.println "LINT DONE"

end CodingLint
