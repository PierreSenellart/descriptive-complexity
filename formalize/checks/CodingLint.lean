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
                   count, or not fixed, where its body needs one
  opaque           an opaque definition or an axiom of the task
  library          a function of the library, or of Mathlib, that is not in the
                   list of those that the linter knows (`known` below);
                   a vocabulary of the library and its symbols are accepted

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
  the calls change in the same way. `Budget.run` is not applied to a
  recursive call, and the field `raw` is for proofs only.
* **Size certificates.** A theorem of the namespace `Spec.Bound`, of the form
  `∀ x⃗, t ≤ b`, makes the term `t` a count when `b` is one. Its only
  hypotheses may be that structures are well-formed (`Spec.wellFormed`): the
  decoder is run on well-formed structures only, so a bound, and the budget of
  a recursion, need to be counts on those only.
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

def Use.one (x : FVarId) (i : Nat) : Use :=
  { uses := ({} : Std.HashMap (FVarId × Nat) Nat).insert (x, i) 1 }

/-- Whether a variable is used twice: one of its components twice, or the
variable itself and one of its components. -/
def Use.twice (u : Use) : Bool :=
  u.tw || u.uses.toList.any fun ((x, i), k) =>
    k > 1 || (i != 0 && (u.uses.getD (x, 0) 0) > 0)

def Use.seq (a b : Use) : Use :=
  { calls := a.calls + b.calls, tw := a.tw || b.tw,
    uses := b.uses.fold (fun m x k => m.insert x (m.getD x 0 + k)) a.uses }

/-- Two alternative paths. A variable used as a whole on one path and by its
components on the other is used twice on neither: it is recorded as used as a
whole, which is what a later use on the same path has to be compared with. -/
def Use.alt (a b : Use) : Use :=
  let m := b.uses.fold (fun m x k => m.insert x (max (m.getD x 0) k)) a.uses
  let m := m.fold (fun acc (x, i) k =>
    if i != 0 && (m.getD (x, 0) 0) > 0 then (acc.erase (x, i)).insert (x, 0) (max (acc.getD (x, 0) 0) k)
    else acc) m
  { calls := max a.calls b.calls, tw := a.twice || b.twice, uses := m }

structure RecCtx where
  self : Name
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

abbrev RecM := ReaderT RecCtx (StateRefT (Option String) MetaM)

def fail (reason : String) : RecM Unit := modify fun s => s.orElse fun _ => some reason

def mentions (e : Expr) (c : RecCtx) (res : Bool) : Bool :=
  (e.find? fun t => match t with
    | .fvar x => if res then c.res.contains x || c.selfFVar == some x else c.par.contains x
    | .const n _ => res && n == c.self
    | _ => false).isSome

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
      if c.reading then return {}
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
        if c.reading then return {}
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
              u := { u with calls := u.calls + ua.calls }
            else
              u := u.seq (← seqAll #[a] false)
          return u
    if isSelf then
      if true then
        unless c.additive || c.reading do fail s!"the result of the recursive call is used under {c.under}"
        if c.inArg then fail "a recursive call inside an argument of a recursive call"
        if args.size < c.params.size then fail "the recursive call is partially applied"
        let mut u : Use := { calls := 1 }
        for i in [0:args.size] do
          let a := args[i]!
          if i < c.params.size && a == c.params[i]! then continue
          -- An argument of a type of bounded size cannot grow.
          if ← (do sizeBounded (← inferType a)) <|> pure false then
            u := u.seq (← seqAll #[a] false)
            continue
          let ua ← withReader (fun c => { c with additive := true, inArg := true }) (walk a)
          if ua.twice then fail "an argument of the recursive call uses a parameter twice"
          for ((x, i), k) in ua.uses do
            if c.res.contains x then
              u := u.seq { uses := ({} : Std.HashMap (FVarId × Nat) Nat).insert (x, i) k }
          u := { u with calls := u.calls + ua.calls }
        return u
    if let .const n _ := fn then
      if let some ma ← matchMatcherApp? e (alsoCasesOn := true) then
        let ud ← seqAll ma.discrs true
        let tRes := ma.discrs.any (mentions · c true)
        let tPar := ma.discrs.any (mentions · c false)
        let mut ua : Use := {}
        for alt in ma.alts do
          let u ← lambdaTelescope alt fun xs b =>
            withReader (fun c => { c with
              res := if tRes then xs.foldl (fun s x => s.insert x.fvarId!) c.res else c.res,
              par := if tPar then xs.foldl (fun s x => s.insert x.fvarId!) c.par else c.par })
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
            if c.reading then return {}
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
              { self := .anonymous, params := #[], res, depth := c.depth + 1 }).run none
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
              if c.reading then return {}
              unless c.additive do fail s!"a value that grows with the recursion is used under {c.under}"
              return Use.one x (info.i + 1)
          return ← seqAll args c.additive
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
          let ug ← lambdaTelescope g fun xs b =>
            withReader (fun c => { c with
              res := if tRes then c.res.insert xs[0]!.fvarId! else c.res,
              par := if tPar then c.par.insert xs[0]!.fvarId! else c.par })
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
def recCheck (self : Name) (params : Array Expr) (body : Expr) : MetaM (Option String) := do
  let par := params.foldl (fun (s : FVarIdSet) x => s.insert x.fvarId!) {}
  let (u, reason) ← ((walk body).run { self, params, par }).run none
  if reason.isSome then return reason
  if u.calls > 1 then return some "two recursive calls on the same path"
  if u.twice then return some "the result of the recursive call is used twice"
  return none

/-- Whether the recursion `fun rec a => body` given to `Budget.fix` is
accepted; otherwise the reason. The budget bounds the number of calls; what
is checked is that no value doubles from call to call. -/
def fixCheck (rec a : Expr) (body : Expr) : MetaM (Option String) := do
  let par := ({} : FVarIdSet).insert a.fvarId!
  let (u, reason) ← ((walk body).run
    { self := .anonymous, selfFVar := some rec.fvarId!, params := #[a], par }).run none
  if reason.isSome then return reason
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
    let (u, reason) ← ((walk body).run { self := .anonymous, params := #[], res }).run none
    if reason.isSome then return reason
    if u.twice then return some "the accumulator is used twice"
    return none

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
          match ← fixCheck xs[0]! xs[1]! body with
          | some r => emitFlag "recursion" s!"on a budget: {r}"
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
          emitFlag "recursion" s!"the step of {n}: {r}"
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

/-- The requirements on the parameters of a definition of the task, after its
body was traversed. -/
partial def summary (n : Name) : M Reqs := do
  if let some r := (← get).summaries[n]? then return r
  let info ← getConstInfo n
  let env ← getEnv
  let saved ← get
  modify fun s => { s with cur := n, curParams := #[], curReqs := #[], selfCalls := #[] }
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
        if reason.isNone then reason ← recCheck n xs body
        if reason.isNone then
          for (i, _) in rs do
            if st.selfCalls.any fun u => !u[i]! then
              reason := some s!"parameter {i + 1}, used as a bound or as an arity, changes in the recursive call"
        match reason with
        | some r => emitFlag "recursion" r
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
        modify fun (s : St) => { s with field := toString fields[i]!, cur := c, summaries := {} }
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
