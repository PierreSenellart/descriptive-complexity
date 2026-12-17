/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Syntax
public import DescriptiveComplexity.Vocabulary
public import DescriptiveComplexity.Interpretation
public import DescriptiveComplexity.Ordered
public import DescriptiveComplexity.Composition
public import DescriptiveComplexity.OrderedComposition
public import DescriptiveComplexity.OrderedReorder
public import DescriptiveComplexity.Complexity
public import DescriptiveComplexity.Encoding
public import DescriptiveComplexity.Encoding.BinarySubsetSum
public import DescriptiveComplexity.Encoding.UnaryBlowup
public import DescriptiveComplexity.Decoding
public import DescriptiveComplexity.SecondOrder
public import DescriptiveComplexity.Block
public import DescriptiveComplexity.SecondOrderLift
public import DescriptiveComplexity.SecondOrderPull
public import DescriptiveComplexity.SecondOrderOrdered
public import DescriptiveComplexity.SecondOrderParam
public import DescriptiveComplexity.SecondOrderMerge
public import DescriptiveComplexity.SecondOrderHorn
public import DescriptiveComplexity.SecondOrderHornPull
public import DescriptiveComplexity.SecondOrderHornBoolean
public import DescriptiveComplexity.ClauseDischarge
public import DescriptiveComplexity.SecondOrderKrom
public import DescriptiveComplexity.SecondOrderKromPull
public import DescriptiveComplexity.SecondOrderNew
public import DescriptiveComplexity.SecondOrderNewKernel
public import DescriptiveComplexity.Relativize
public import DescriptiveComplexity.SecondOrderNewBdd
public import DescriptiveComplexity.SecondOrderNewBddPull
public import DescriptiveComplexity.ParamFormula
public import DescriptiveComplexity.SubstFormula
public import DescriptiveComplexity.SecondOrderNewCount
public import DescriptiveComplexity.SecondOrderNewMeans
public import DescriptiveComplexity.SecondOrderNewMeansB
public import DescriptiveComplexity.SecondOrderNewExp
public import DescriptiveComplexity.SecondOrderNewRead
public import DescriptiveComplexity.SecondOrderNewPoint
public import DescriptiveComplexity.SecondOrderNewExpPull
public import DescriptiveComplexity.SecondOrderNewExpBuild
public import DescriptiveComplexity.SecondOrderNewExpConv
public import DescriptiveComplexity.SecondOrderNewExpInvent
public import DescriptiveComplexity.SecondOrderNewPull
public import DescriptiveComplexity.SecondOrderNewOrdered
public import DescriptiveComplexity.RecursivelyEnumerable
public import DescriptiveComplexity.Decidable
public import DescriptiveComplexity.LogSpace
public import DescriptiveComplexity.TwoCnf
public import DescriptiveComplexity.TransitiveClosure
public import DescriptiveComplexity.TransitiveClosureKrom
public import DescriptiveComplexity.KromImplication
public import DescriptiveComplexity.KromTransitiveClosure
public import DescriptiveComplexity.InductiveCounting
public import DescriptiveComplexity.TransitiveClosureCompl
public import DescriptiveComplexity.ImmermanSzelepcsenyi
public import DescriptiveComplexity.TransitiveClosureReach
public import DescriptiveComplexity.TransitiveClosureDet
public import DescriptiveComplexity.TransitiveClosurePull
public import DescriptiveComplexity.DetLogSpace
public import DescriptiveComplexity.UnambiguousWalk
public import DescriptiveComplexity.TransitiveClosureUnamb
public import DescriptiveComplexity.UnambLogSpace
public import DescriptiveComplexity.Isolation
public import DescriptiveComplexity.MinUnique
public import DescriptiveComplexity.HeadRelation
public import DescriptiveComplexity.UnambLogSpaceCollapse
public import DescriptiveComplexity.TransitiveClosureFlattenUnamb
public import DescriptiveComplexity.TransitiveClosureUnambClosure
public import DescriptiveComplexity.HeadAutomaton
public import DescriptiveComplexity.HeadProgram
public import DescriptiveComplexity.HeadEval
public import DescriptiveComplexity.HeadCapture
public import DescriptiveComplexity.WalkBudget
public import DescriptiveComplexity.HeadLex
public import DescriptiveComplexity.HeadCaptureDet
public import DescriptiveComplexity.HeadArith
public import DescriptiveComplexity.HeadEvalArith
public import DescriptiveComplexity.HeadBit
public import DescriptiveComplexity.HeadEvalBit
public import DescriptiveComplexity.Iterate
public import DescriptiveComplexity.FixedPoint
public import DescriptiveComplexity.FixedPointDirect
public import DescriptiveComplexity.OrderWalk
public import DescriptiveComplexity.FixedPointHorn
public import DescriptiveComplexity.FixedPointStep
public import DescriptiveComplexity.SecondOrderBlockHom
public import DescriptiveComplexity.FixedPointInflationary
public import DescriptiveComplexity.FixedPointInflationaryLFP
public import DescriptiveComplexity.FixedPointPartial
public import DescriptiveComplexity.Hierarchy
public import DescriptiveComplexity.Counting
public import DescriptiveComplexity.Counting.SharpP
public import DescriptiveComplexity.Counting.Relativized
public import DescriptiveComplexity.Counting.Class
public import DescriptiveComplexity.Counting.Sized
public import DescriptiveComplexity.Counting.SizedPairs
public import DescriptiveComplexity.Counting.Post
public import DescriptiveComplexity.Counting.Encoding
public import DescriptiveComplexity.Counting.PossibleWorlds
public import DescriptiveComplexity.Counting.Probability
public import DescriptiveComplexity.Counting.FP
public import DescriptiveComplexity.Counting.DigitDefinable
public import DescriptiveComplexity.Counting.Digits.SetArith
public import DescriptiveComplexity.Counting.Digits.Tower
public import DescriptiveComplexity.Counting.Digits.Formulas
public import DescriptiveComplexity.Counting.Digits.Closure
public import DescriptiveComplexity.Counting.Digits.SumSweep
public import DescriptiveComplexity.Counting.Digits.ProdSem
public import DescriptiveComplexity.Counting.Digits.ProdSweep
public import DescriptiveComplexity.Counting.Digits.Bounds
public import DescriptiveComplexity.Counting.Digits.Term
public import DescriptiveComplexity.Counting.Digits.NormalForm
public import DescriptiveComplexity.Counting.Digits.Sub
public import DescriptiveComplexity.Counting.Digits.Div
public import DescriptiveComplexity.Counting.Digits.Arith
public import DescriptiveComplexity.Counting.Digits.ArithFP
public import DescriptiveComplexity.Counting.Digits.Stack
public import DescriptiveComplexity.Counting.Digits.NumTerm
public import DescriptiveComplexity.Counting.Independence
public import DescriptiveComplexity.Counting.WeightedFacts
public import DescriptiveComplexity.Counting.QuantitativeBinders
public import DescriptiveComplexity.Counting.WeightedTerms
public import DescriptiveComplexity.Problems.HornSat.Number
public import DescriptiveComplexity.Problems.HornSat.NumberHardness
public import DescriptiveComplexity.Problems.LinearExtensions
public import DescriptiveComplexity.Problems.Matchings
public import DescriptiveComplexity.Problems.Shapley
public import DescriptiveComplexity.Problems.Datalog
public import DescriptiveComplexity.Problems.XorSat
public import DescriptiveComplexity.Problems.Csp
public import DescriptiveComplexity.Problems.MachineNumber
public import DescriptiveComplexity.Counting.Quantitative
public import DescriptiveComplexity.Counting.QuantitativePull
public import DescriptiveComplexity.Counting.Reduction
public import DescriptiveComplexity.Counting.Restrict
public import DescriptiveComplexity.Counting.QSO
public import DescriptiveComplexity.Counting.QSOWitness
public import DescriptiveComplexity.Counting.QSOQuantifiers
public import DescriptiveComplexity.Counting.QSOSharpP
public import DescriptiveComplexity.Counting.RelClosure
public import DescriptiveComplexity.Counting.Subtractive
public import DescriptiveComplexity.Counting.TruthTable
public import DescriptiveComplexity.Counting.PostArith
public import DescriptiveComplexity.Counting.TruthTableOneCall
public import DescriptiveComplexity.Counting.TruthTableCatalog
public import DescriptiveComplexity.Counting.TruthTableParam
public import DescriptiveComplexity.Counting.TruthTableFP
public import DescriptiveComplexity.Counting.Solve.TruthTable
public import DescriptiveComplexity.Defines
public import DescriptiveComplexity.Counting.KernelPair
public import DescriptiveComplexity.Counting.DecisionClasses
public import DescriptiveComplexity.Counting.UpperBounds
public import DescriptiveComplexity.Counting.Indicator
public import DescriptiveComplexity.Counting.FPSPACE
public import DescriptiveComplexity.Counting.FPSPACESupport
public import DescriptiveComplexity.PSpaceBoolean
public import DescriptiveComplexity.FixedPointPartialValue
public import DescriptiveComplexity.Problems.MarkCount
public import DescriptiveComplexity.MarkWalk
public import DescriptiveComplexity.StageComparison
public import DescriptiveComplexity.Counting.UnitWeights
public import DescriptiveComplexity.Counting.WeightedWorlds
public import DescriptiveComplexity.Randomized
public import DescriptiveComplexity.Permanent.Basic
public import DescriptiveComplexity.Permanent.Minor
public import DescriptiveComplexity.Permanent.Attach
public import DescriptiveComplexity.Permanent.Xor
public import DescriptiveComplexity.Permanent.AttachAll
public import DescriptiveComplexity.Permanent.Flat
public import DescriptiveComplexity.Permanent.CycNext
public import DescriptiveComplexity.Permanent.Ladder
public import DescriptiveComplexity.Permanent.Widths
public import DescriptiveComplexity.SecondOrderTransitiveClosure
public import DescriptiveComplexity.SecondOrderTransitiveClosurePull
public import DescriptiveComplexity.PSpace
public import DescriptiveComplexity.SecondOrderTransitiveClosureFree
public import DescriptiveComplexity.FixedPointPartialSpace
public import DescriptiveComplexity.FixedPointStepRel
public import DescriptiveComplexity.FixedPointParam
public import DescriptiveComplexity.FixedPointPartialMachine
public import DescriptiveComplexity.AbiteboulVianuOrdered
public import DescriptiveComplexity.Invariant.Pebble
public import DescriptiveComplexity.Invariant.EquivK
public import DescriptiveComplexity.Invariant.Stages
public import DescriptiveComplexity.Invariant.OrderedPebble
public import DescriptiveComplexity.Invariant.Structure
public import DescriptiveComplexity.Invariant.Simulation
public import DescriptiveComplexity.Invariant.OrderDef
public import DescriptiveComplexity.Invariant.Backward
public import DescriptiveComplexity.Invariant.Bare
public import DescriptiveComplexity.Invariant.TwoPebble
public import DescriptiveComplexity.Invariant.TwoInvariance
public import DescriptiveComplexity.Invariant.TwoStages
public import DescriptiveComplexity.FirstOrderDefinable
public import DescriptiveComplexity.FirstOrderPull
public import DescriptiveComplexity.Arithmetic
public import DescriptiveComplexity.ArithmeticDefinable
public import DescriptiveComplexity.ArithmeticFixedPoint
public import DescriptiveComplexity.LogTime.Definable
public import DescriptiveComplexity.LogTime.Bits
public import DescriptiveComplexity.LogTime.Fields
public import DescriptiveComplexity.LogTime.Pow
public import DescriptiveComplexity.LogTime.Small
public import DescriptiveComplexity.LogTime.Translate
public import DescriptiveComplexity.LogTime.BitSum.Sizes
public import DescriptiveComplexity.LogTime.BitSum.Blocks
public import DescriptiveComplexity.LogTime.BitSum.Counter
public import DescriptiveComplexity.LogTime.BitSum.Ones
public import DescriptiveComplexity.LogTime.BitSum.Table
public import DescriptiveComplexity.LogTime.BitSum.Sum
public import DescriptiveComplexity.LogTime.BitSum.Level2
public import DescriptiveComplexity.LogTime.BitSum.Level1
public import DescriptiveComplexity.LogTime.BitSum.Columns
public import DescriptiveComplexity.LogTime.BitSum.Times
public import DescriptiveComplexity.LogTime.Machine
public import DescriptiveComplexity.LogTime.BitLogic
public import DescriptiveComplexity.LogTime.Simulate
public import DescriptiveComplexity.LogTime.Arith
public import DescriptiveComplexity.LogTime.Compile
public import DescriptiveComplexity.LogTime
public import DescriptiveComplexity.Games.Ehrenfeucht
public import DescriptiveComplexity.Games.Bare
public import DescriptiveComplexity.Games.Distance
public import DescriptiveComplexity.Games.LinearOrder
public import DescriptiveComplexity.Games.Gaifman
public import DescriptiveComplexity.Games.Hanf
public import DescriptiveComplexity.Games.Cycles
public import DescriptiveComplexity.Games.Extension
public import DescriptiveComplexity.Games.ZeroOne
public import DescriptiveComplexity.Problems.EvenWalk
public import DescriptiveComplexity.Problems.Reachability.NotFirstOrder
public import DescriptiveComplexity.Problems.Connectivity
public import DescriptiveComplexity.Problems.Acyclicity
public import DescriptiveComplexity.TransitiveClosureFO
public import DescriptiveComplexity.FixedPointOrderTransfer
public import DescriptiveComplexity.FixedPointStratify
public import DescriptiveComplexity.AbiteboulVianu
public import DescriptiveComplexity.PSpaceCompl
public import DescriptiveComplexity.PSpaceHierarchy
public import DescriptiveComplexity.Exponential
public import DescriptiveComplexity.Difference
public import DescriptiveComplexity.Padding
public import DescriptiveComplexity.EqPattern
public import DescriptiveComplexity.OccurrenceOrder
public import DescriptiveComplexity.OccurrencePrefix
public import DescriptiveComplexity.OccurrenceFormulas
public import DescriptiveComplexity.OccurrenceSlack
public import DescriptiveComplexity.OccurrenceVar
public import DescriptiveComplexity.Numbers
public import DescriptiveComplexity.Numbers.Primes
public import DescriptiveComplexity.Diophantine
public import DescriptiveComplexity.Machines
public import DescriptiveComplexity.IsoGadget
public import DescriptiveComplexity.TwoCopies
public import DescriptiveComplexity.GadgetDouble
public import DescriptiveComplexity.Degree
public import DescriptiveComplexity.Problems
public import DescriptiveComplexity.ClassDegrees
public import DescriptiveComplexity.SecondOrderRelPull
public import DescriptiveComplexity.FixedPointReduction
public import DescriptiveComplexity.FixedPointReductionComposition
public import DescriptiveComplexity.FixedPointExpand
public import DescriptiveComplexity.FixedPointReductionClosure
public import DescriptiveComplexity.FixedPointExpandLevels
public import DescriptiveComplexity.FixedPointReductionStrict
public import DescriptiveComplexity.TransitiveClosureParam
public import DescriptiveComplexity.TransitiveClosureReduction
public import DescriptiveComplexity.TransitiveClosureReductionDet
public import DescriptiveComplexity.TransitiveClosureParamPull
public import DescriptiveComplexity.TransitiveClosureTower
public import DescriptiveComplexity.TransitiveClosureReductionComposition
public import DescriptiveComplexity.TransitiveClosureReductionStrict
public import DescriptiveComplexity.TransitiveClosureDecide
public import DescriptiveComplexity.TransitiveClosureDecideFormula
public import DescriptiveComplexity.TransitiveClosureDecideReach
public import DescriptiveComplexity.TransitiveClosureDecideReachDet
public import DescriptiveComplexity.TransitiveClosureFlatten
public import DescriptiveComplexity.TransitiveClosureSentenceDecide
public import DescriptiveComplexity.TransitiveClosureReductionClosure
public import DescriptiveComplexity.TransitiveClosureReductionTrans
public import DescriptiveComplexity.FixedPointReductionHierarchy
public import DescriptiveComplexity.FixedPointStratifyPartial
public import DescriptiveComplexity.FixedPointReductionSpace
public import DescriptiveComplexity.Computability
public import DescriptiveComplexity.Strings
public import DescriptiveComplexity.Examples

-- The rows of the catalog table below cannot be broken across lines.
set_option linter.style.longLine false

/-!
# Descriptive complexity in Lean 4

A library for descriptive complexity built on Mathlib's `ModelTheory`:
machine-model-free hardness reductions and a logically-defined polynomial
hierarchy, in the style of Immerman's *Descriptive Complexity*
([Immerman 1999][immerman1999descriptive]).

Complexity theory is largely absent from Mathlib because formalizing a model
of computation with resource bounds is hard. The observation this library
rests on is that many classical NP-hardness reductions do not need the full
strength of a Turing machine: they are *first-order expressible*. Classically,
an FO reduction is computable in AC⁰ ⊆ LOGSPACE ⊆ PTIME, so exhibiting one is
strictly stronger than exhibiting a Karp reduction
([Karp 1972][karp1972reducibility]), while needing no machine model at all –
only first-order logic, which Mathlib already provides.

This page is the high-level map of the library, part by part. The `README`
gives the general pitch; the paper
[Senellart and Gnatenko 2026][senellart2026descriptive] presents the design and
the main results; the worked examples in
`DescriptiveComplexity.Examples.ConjunctiveQueries` (conjunctive-query
evaluation and containment) and `DescriptiveComplexity.Examples.GraphCrawling`
(Web data acquisition, with a cardinality threshold, a reachability
certificate and an ordered reduction) are the hands-on tutorials, with
`DescriptiveComplexity.Examples.ProbabilisticQueries` (query evaluation over
probabilistic databases, a hard query and an easy one) for the counting side;
individual declarations are documented on their own pages.

## The framework: problems, interpretations, reductions

* `DescriptiveComplexity.Interpretation` – a `DescriptiveComplexity.DecisionProblem`
  is an isomorphism-invariant property of finite structures of a *relational*
  language (invariance is baked into the notion, as is standard in descriptive
  complexity; so is relationality, via an `IsRelational` instance argument –
  the standing convention of the field, so every class equality below is a
  statement about relational problems). A
  `DescriptiveComplexity.FOInterpretation` is a tagged,
  `dim`-dimensional first-order interpretation of one language in another,
  and a `DescriptiveComplexity.FOReduction` (notation `P ≤ᶠᵒ Q`) is one that
  maps yes-instances exactly to yes-instances, on the *finite* nonempty
  structures – the only ones membership and hardness ever read. Tags replace
  the linear order that textbook FO reductions use to encode constantly-many
  sorts of elements.
* `DescriptiveComplexity.Composition` – the pullback of a formula through an
  interpretation and the composition of interpretations, giving reflexivity
  and transitivity of `≤ᶠᵒ` (a `Preorder` on problems, usable in `calc`).
* `DescriptiveComplexity.Ordered` and
  `DescriptiveComplexity.OrderedComposition` – reductions over the ordered
  expansion of the source language, `DescriptiveComplexity.OrderedFOReduction`
  (notation `P ≤ᶠᵒ[≤] Q`): order-invariant FO(≤) reductions, correct on every
  finite linearly ordered input. This is the standard notion of the field and
  the home of gadget constructions that genuinely need an order.
  `DescriptiveComplexity.OrderedReorder` lets such a reduction replace the
  order of its input by any linear order it can define
  (`DescriptiveComplexity.FOInterpretation.reorder`), which is how a problem
  reading its output in the order of the universe is reached from one that
  carries the order of significance as a relation.
* Logarithmic-space and polynomial-time reductions are *stronger* notions, and
  need a logic captruthTable those classes to state: they appear below, as
  `DescriptiveComplexity.TCReduction` (notation `P ≤ᵗᶜ Q`) and
  `DescriptiveComplexity.LFPReduction` (notation `P ≤ˡᶠᵖ Q`), once the walk
  and fixed-point layers are in place.

## Writing a problem down

Three authoring aids, used by the tutorials of
`DescriptiveComplexity.Examples` and by the catalog. They are macros and
commands: what they elaborate to is what one would have written by hand, so
they change nothing that reads the declarations they produce.

* `DescriptiveComplexity.Syntax` – a surface syntax for formulas, `fo%`.
  Mathlib's `FirstOrder.Language.BoundedFormula` is locally nameless, so a
  variable bound by the `k`-th enclosing block is written `Sum.inr i` under
  `k - 1` applications of `Sum.inl`; `fo% ∀ x y, R(x, y) → ∃ z, S(y, z)` names
  the variables instead and elaborates to the same `Formula.iAlls` term.
* `DescriptiveComplexity.Vocabulary` – `fo_language`, declaring a relational
  language from a list of `name : arity` lines: the symbol inductive, the
  `Language`, its `IsRelational` instance and the abbreviation naming each
  symbol; and `fo_predicates`, the predicates reading those symbols off a
  structure.
* `DescriptiveComplexity.Block` – `fo_block`, declaring a
  `DescriptiveComplexity.SOBlock` and the vocabulary of a kernel: the index
  type with its `Fintype` instance, the block, the summed language, and one
  symbol of the sum for each symbol of the base vocabulary and each relation
  variable.

## The abstract complexity layer

* `DescriptiveComplexity.Complexity` – `DescriptiveComplexity.ComplexityClass`,
  with membership, hardness and completeness, closed by construction under
  (ordered) FO reductions. Membership and hardness depend only on the
  *finite* instances of a problem, making explicit that these statements say
  nothing about infinite structures.
* `DescriptiveComplexity.Encoding` – bringing your own instance types: a
  `DescriptiveComplexity.Encoding` bundles a concrete instance type, its declared
  size, a computable encoding into finite structures, and polynomial bounds
  *both ways* between size and universe – no padding, no compression – so an
  encoding cannot be built size-dishonest. Semantic agreement is the separate
  predicate `DescriptiveComplexity.Encoding.Faithful`. That the bounds have
  teeth is a theorem: no unary encoding of subset-sum passes them
  (`DescriptiveComplexity.no_unary_encoding`, in
  `DescriptiveComplexity.Encoding.UnaryBlowup`).
* `DescriptiveComplexity.Encoding.BinarySubsetSum` – the positive contrast,
  worked out in full and in both directions. The honest binary encoding of a
  list of weights and a target (`DescriptiveComplexity.binarySubsetSumEncoding`),
  its decoding lemmas and `DescriptiveComplexity.binarySubsetSumEncoding_faithful`
  make `DescriptiveComplexity.knapsack_NP_complete` a statement about concrete
  lists of binary-written numbers; `DescriptiveComplexity.bwDecoding` reads
  *hardness* back the same way, and needs no well-formedness condition, a
  structure whose order is not linear being a definite no-instance. Both rest
  on `DescriptiveComplexity.hasSubsetSum_iff_index`, which reads the problem
  along any injective indexing of the items, and on the
  `DescriptiveComplexity.selection_toIndex`/`selection_ofIndex` pair that any
  other problem quantifying over selections of items reuses.
* `DescriptiveComplexity.Decoding` – the decoding direction, for reading
  *hardness* concretely: well-formedness conditions as decision problems
  (`DescriptiveComplexity.DecisionProblem.ofSentence`, restricting a problem to
  its non-junk instances as `W ⊓ P` with one-line upgrades of existing
  completeness proofs), and computable decodings
  (`DescriptiveComplexity.Decoding`) from concretely presented structures back
  to concrete instances, with the same executable hygiene as the encoders.
  Both tutorials – `DescriptiveComplexity.Examples.ConjunctiveQueries` and
  `DescriptiveComplexity.Examples.GraphCrawling` – open with a concrete
  instance type and its bundled encoding, and close the loop with a decoder
  and a well-formed completeness theorem;
  `DescriptiveComplexity.Problems.SubgraphIso.Encoding` does the same for a
  problem of the catalog, with a decoder that needs no well-formedness
  condition at all.
* `DescriptiveComplexity.Degree` – completeness *without a class*: the downward
  closure `DescriptiveComplexity.ComplexityClass.below Q₀` of a fixed problem
  under ordered FO reductions is itself a `ComplexityClass`, so
  `(below Q₀).Complete P` is literally “`P` is `Q₀`-complete”, with no logic
  anywhere – the notion behind “GI-complete”
  (`DescriptiveComplexity.GI`, the degree of `DescriptiveComplexity.GraphIso`).
  Hardness needs no new proof: `DescriptiveComplexity.CofinalHard` is already
  parameterized by an arbitrary membership predicate. Completeness for a degree
  is mutual reducibility
  (`DescriptiveComplexity.ComplexityClass.complete_below_iff`), and the degree
  depends only on the degree
  (`DescriptiveComplexity.ComplexityClass.below_congr`). The construction is
  checked against the classes that have complete problems, in
  `DescriptiveComplexity.ClassDegrees`: `NP = below SAT`,
  `coNP = below TAUT`, `PTIME = below HORN-SAT`, `NL = below 2SAT` and
  `RE = below FINSAT` (`DescriptiveComplexity.NP_eq_below_sat` and siblings),
  so “SAT-hardness is NP-hardness” is a lemma rather than folklore.

## The polynomial hierarchy, defined logically

* `DescriptiveComplexity.SecondOrder` (with `…Lift`, `…Pull`, `…Ordered`) –
  existential/universal second-order definability with `k` quantifier-block
  alternations.
* `DescriptiveComplexity.Hierarchy` – the levels `Σₖᵖ`/`Πₖᵖ` and `PH` as
  complexity classes, via Fagin's ([Fagin 1974][fagin1974generalized]) and
  Stockmeyer's ([Stockmeyer 1976][stockmeyer1976polynomial]) theorems. The
  level inclusions and the duality `Πₖᵖ = co-Σₖᵖ` are proved, not assumed.
  Level 0 is `DescriptiveComplexity.PTIME`, polynomial time, defined by the Horn
  fragment SO-Horn (below); the level-0 statements that would amount to
  closure under complement are the one thing the fragment does not give, and
  are restricted to levels `≥ 1`. Everything remains a definition or a
  theorem: the library declares **no axioms** (check with `#print axioms`).

## Polynomial time, by the Horn fragment

* `DescriptiveComplexity.SecondOrderHorn` – SO-Horn ([Grädel
  1992][gradel1992captruthTable]): existential second-order logic whose kernel is a
  conjunction of Horn clauses in the quantified relation variables, the
  fragment that captures polynomial time on ordered structures. The kernel is
  represented as *data* (`DescriptiveComplexity.HornProgram`, a list of clauses with a
  first-order guard over the ordered expansion, body atoms and an optional
  head), which is Grädel's clausal normal form and what a reduction consuming
  such a definition needs to read.
* `DescriptiveComplexity.SecondOrderHornPull` – the pullback of an SO-Horn definition
  through an interpretation *stays Horn*: the Horn condition constrains only
  the second-order atoms, and an interpretation rewrites the
  input-vocabulary ones, which live in the guard. This closure is what makes
  `DescriptiveComplexity.PTIME` (in `DescriptiveComplexity.Hierarchy`) a genuine complexity
  class, and hence level 0 of the hierarchy, *defined* by SO-Horn definability
  just as NP is defined by `Σ₁`-definability. HORN-SAT is PTIME-complete – hard
  by the Horn discharge, and a member by the Horn program that computes unit
  propagation along the order – which also yields the four inclusions of level
  0 into level 1, and with them the monotonicity of the hierarchy
  (`DescriptiveComplexity.sigmaP_mono`, `DescriptiveComplexity.piP_mono`): the padding
  step of `DescriptiveComplexity.Hierarchy` climbs only from level 1 up, its level-0
  step being the Horn discharge. See `DescriptiveComplexity.Problems.HornSat` for what
  is and is not claimed.

* `DescriptiveComplexity.Difference` – **the class DP**
  (`DescriptiveComplexity.DP`), the conjunctions of an NP condition and a coNP one
  ([Papadimitriou & Yannakakis 1984][papadimitriou1984complexity]), with
  `NP ⊆ DP` and `coNP ⊆ DP`. Closure under reductions is the interesting part:
  the two halves of a DP definition are individually *not* order-invariant, so
  an ordered reduction cannot be pulled back half by half in the usual way. The
  order is instead quantified in opposite directions on the two sides –
  existentially on the `Σ` half, universally on the `Π` half – whose conjunction
  is again the pullback, each half then handled by the sentence-level order
  elimination of `DescriptiveComplexity.SecondOrderOrdered`. The upper bounds
  `DP ⊆ Σ₂ᵖ ∩ Π₂ᵖ` merge the two kernels into one alternation, in either block
  order. SAT-UNSAT, the canonical DP problem, is defined in
  `DescriptiveComplexity.Problems.SatUnsat` and proved DP-complete: *in* DP by
  projecting each of its two sides onto a plain CNF instance and inheriting
  definability from SAT, and DP-hard in
  `DescriptiveComplexity.Problems.SatUnsat.Hardness` by running the Cook–Levin
  discharge of the `Σ₁` half and of the complement of the `Π₁` half side by side
  into one paired instance.

* `DescriptiveComplexity.FixedPoint` – FO(LFP) ([Immerman
  1986][immerman1986relational]; [Vardi 1982][vardi1982complexity]), in the same
  clausal style: a rule system defining a least fixed point, plus an
  *unrestricted* first-order output sentence read at it. Because the output may
  negate fixed-point atoms, FO(LFP) definability is closed under complement by
  construction (`DescriptiveComplexity.LFPDefinable.compl`) – the one thing the Horn
  fragment cannot do head-on – and every SO-Horn definition transports into it
  (`DescriptiveComplexity.SigmaSOHornDefinable.lfpDefinable`).

* `DescriptiveComplexity.FixedPointDirect` – an existential second-order
  certificate for FO(LFP): guess a closed set of tagged atoms and a strict
  derivation order, and check the original output at the certified least fixed
  point (`DescriptiveComplexity.LFPDefinable.mem_NP`). This route avoids the Horn
  translation altogether.

* `DescriptiveComplexity.FixedPointHorn` – the converse translation, the hard half of
  Grädel's equivalence: every FO(LFP) definition compiles back into the Horn
  fragment, by deriving the *complement* of the fixed point stage by stage
  along the order and evaluating the output sentence clausewise
  (`DescriptiveComplexity.LFPDefinable.sigmaSOHornDefinable`). The two formalisms are
  therefore interchangeable
  (`DescriptiveComplexity.lfpDefinable_iff_sigmaSOHornDefinable`), which read against
  the definition of the class is **Immerman–Vardi**, `PTIME = FO(≤, LFP)`
  (`DescriptiveComplexity.lfpDefinable_iff_mem_PTIME`); SO-Horn definability
  is closed under complement (`DescriptiveComplexity.SigmaSOHornDefinable.compl`), and
  level 0 of the hierarchy collapses: `PiP 0 = SigmaP 0`
  (`DescriptiveComplexity.piP_zero_eq`), polynomial time closed under complement.
  With intersection, which is two Horn programs side by side on a merged block
  (`DescriptiveComplexity.SecondOrderHornBoolean`,
  `DescriptiveComplexity.inf_mem_PTIME`), it is closed under union as well
  (`DescriptiveComplexity.sup_mem_PTIME`). The
  order-walking machinery shared with the HORN-SAT program lives in
  `DescriptiveComplexity.OrderWalk`.

## The inflationary and partial fixed points

* `DescriptiveComplexity.FixedPointStep` – **one iteration skeleton for
  FO(IFP) and FO(PFP)** (`DescriptiveComplexity.StepDef`): a block of relation
  variables, one unrestricted first-order step formula per variable, an output
  sentence. The two logics differ only in what a step does with the previous
  stage – accumulate into it or replace it – so the stages, their
  stabilization on finite structures (through the orbit pigeonholes of
  `DescriptiveComplexity.Iterate`, a file free of library concepts), their
  transport along isomorphisms and their pullback through an interpretation
  are all built once, on `DescriptiveComplexity.StepDef.next` alone.
* `DescriptiveComplexity.SecondOrderBlockHom` – **morphisms of blocks**: an
  arity-preserving map of relation variables induces a morphism of the
  blocks' vocabularies, along which sentences transport
  (`DescriptiveComplexity.SOBlock.realize_homSentence`) – the bookkeeping for
  reading a formula written for one block inside a larger block containing a
  copy of it, which the translations between the fixed-point logics need.
* `DescriptiveComplexity.FixedPointInflationary` – **FO(IFP)**
  ([Gurevich–Shelah 1986][gurevich1986fixed]; [Abiteboul–Vianu
  1989][abiteboul1989fixpoint]): iterate inflationarily, read the output at
  the limit. Ordered (`DescriptiveComplexity.IFPDefinable`) and order-free
  (`DescriptiveComplexity.IFPDefinableFree`) definability are kept apart – for
  the fixed-point logics, unlike for SO(TC), the two must differ or the
  Abiteboul–Vianu theorem would be trivial. Closed under complement by
  construction and under (ordered) reductions; FO(LFP) embeds by reading a
  rule system as one simultaneous step
  (`DescriptiveComplexity.LFPDefinable.ifpDefinable`), which needs no
  positivity because inflation supplies the monotonicity.
* `DescriptiveComplexity.FixedPointInflationaryLFP` – **FO(≤, IFP) = FO(LFP)**
  (`DescriptiveComplexity.ifpDefinable_iff_lfpDefinable`), whence the capture
  theorem **FO(≤, IFP) = PTIME**
  (`DescriptiveComplexity.ifpDefinable_iff_mem_PTIME`): an inflationary
  definition compiles back into FO(LFP) by walking the stages
  (`DescriptiveComplexity.FixedPointHorn`'s stage apparatus) with a *dual*
  positive evaluator deriving truth and falsity of the step formulas'
  subformulas per stage – inflation is what makes the complement of a stage
  advance positively, which is precisely why PFP admits no such translation
  and goes to SO(TC) instead. The output sentence survives unchanged modulo
  the block injection, which is why the target is FO(LFP) and not SO-Horn.
* `DescriptiveComplexity.FixedPointPartial` – **FO(PFP)** ([Abiteboul–Vianu
  1989][abiteboul1989fixpoint]): iterate by replacement, read the output at
  the first stable stage – requiring convergence, a divergence convention
  chosen deliberately and compared precisely with the textbook one
  (`DescriptiveComplexity.StepDef.realize_pfpValue_iff`). FO(IFP) is contained
  in it by disjoining each variable's own atom onto its step
  (`DescriptiveComplexity.StepDef.inflate`) – the easy inclusion of
  Abiteboul–Vianu, in both the ordered and the order-free form. The PSPACE
  capture lives with the other PSPACE files, below.
* `DescriptiveComplexity.Invariant.Pebble`,
  `DescriptiveComplexity.Invariant.EquivK`,
  `DescriptiveComplexity.Invariant.Stages` – **the `≡ᵏ`-invariant layer**:
  the `k`-pebble refinement over an abstract initial relation
  (`DescriptiveComplexity.EquivK`, a greatest fixed point with its coinduction
  principle `DescriptiveComplexity.le_equivK`, expansion lemma
  `DescriptiveComplexity.equivK_inf_eq` and pair-substructure closure
  `DescriptiveComplexity.equivK_of_pairSub`), its instantiation at agreement
  on the atomic type over a relational structure – relative to a family of
  relation symbols, since a definition only mentions finitely many
  (`DescriptiveComplexity.StepDef.exists_usesRels`) – the `k`-variable
  invariance lemma (`DescriptiveComplexity.realize_equivK` – a formula with
  enough room for its quantifier depth cannot separate `≡ᵏ`-equivalent
  tuples; no syntactic `k`-variable fragment is ever defined), and the
  `≡ᵏ`-invariance of every inflationary and partial stage of a `StepDef`
  within its variable budget
  (`DescriptiveComplexity.StepDef.inflLimit_invariant`,
  `DescriptiveComplexity.StepDef.partStage_invariant`).
* `DescriptiveComplexity.Invariant.OrderedPebble`,
  `DescriptiveComplexity.Invariant.OrderDef` – **the canonical order on
  `≡ᵏ`-classes**: the ordered pebble refinement, a strict order on `k`-tuples
  growing as the classes split, whose incomparability is stage by stage the
  pebble refinement (`DescriptiveComplexity.ordStage_invariant`) and at the
  limit `≡ᵏ` (`DescriptiveComplexity.incompRel_ordK_eq`) – a linear order on
  the classes, *inflationary by construction*, so computed by one relation
  variable of a simultaneous induction (`DescriptiveComplexity.ordStepDef`,
  with `DescriptiveComplexity.inflStage_ordStepDef` matching the two
  round for round) and canonical because inflationary stages transport along
  isomorphisms.
* `DescriptiveComplexity.Invariant.Structure`,
  `DescriptiveComplexity.Invariant.Simulation`,
  `DescriptiveComplexity.Invariant.Backward` – **the invariant structure
  `Iᵏ A`** (`DescriptiveComplexity.InvMap`: the `≡ᵏ`-classes of `k`-tuples,
  with atomic-type bits, substitution and rearrangement relations, and the
  linear order induced by the canonical order,
  `DescriptiveComplexity.invLinearOrder`) **and the two-way simulation**: the
  pebble compiler (`DescriptiveComplexity.pebbleCompile`) runs a `k`-variable
  induction over `A` on the classes –
  `DescriptiveComplexity.StepDef.pfpHolds_invStepDef`, every quantifier
  spending a pebble along a substitution relation – and the class compiler
  (`DescriptiveComplexity.backCompile`) runs an induction over the *ordered*
  invariant vocabulary back on `A`, each class variable becoming `k` element
  variables and the order read off the (frozen) order variable
  (`DescriptiveComplexity.StepDef.ifpHolds_backStepDef`).
* `DescriptiveComplexity.FixedPointStratify` – **stratification**: nested
  inflationary inductions are one induction
  (`DescriptiveComplexity.StepDef.ifpHolds_stratify`) – the second stratum,
  a `StepDef` over the base vocabulary *expanded by the first stratum's
  block*, is gated on an arity-`0` variable derived exactly when the first
  stratum's step formulas add nothing, so it replays its own stages over the
  frozen limit.
* `DescriptiveComplexity.FixedPointOrderTransfer` – **order relativization**:
  FO(≤, IFP)/FO(≤, PFP) definability of `P` is order-free definability of
  `DescriptiveComplexity.DecisionProblem.withOrder P` («the order symbol is a
  linear order, and `P` holds on the reduct») over the ordered expansion, and
  order-free definability implies ordered definability
  (`DescriptiveComplexity.StepDef.liftOrder`).

## Reductions with a logic inside: FO(TC) and FO(LFP)

Every reduction above is first-order, hence computable in AC⁰; the textbook
notions for the classes from logarithmic space up are the *logarithmic-space*
and the *polynomial-time* reduction. Without machines, those are
interpretations whose formulas are written in a logic captruthTable that class –
Immerman's **FO(TC)** and **FO(LFP) reductions**, built here on the walk and
the inflationary layers above. They nest,
`≤ᶠᵒ[≤]` ⊆ `≤ᵈᵗᶜ` ⊆ `≤ᵗᶜ` ⊆ `≤ˡᶠᵖ`, with the first inclusion strict.

* `DescriptiveComplexity.FixedPointReduction` – a
  `DescriptiveComplexity.LFPInterpretation` is a relativized first-order
  interpretation whose formulas may read the value of a simultaneous
  induction over the base structure, and a
  `DescriptiveComplexity.LFPReduction` (notation `P ≤ˡᶠᵖ Q`) is one mapping
  yes-instances exactly to yes-instances, for every linear order on the
  input. Every first-order reduction is one
  (`DescriptiveComplexity.FOReduction.toLFP`,
  `DescriptiveComplexity.OrderedFOReduction.toLFP`,
  `DescriptiveComplexity.RelOrderedFOReduction.toLFP`), which is the statement
  that an FO reduction is in particular a polynomial-time reduction.
* `DescriptiveComplexity.FixedPointReductionComposition` – **transitivity**
  (`DescriptiveComplexity.LFPReduction.trans`), i.e., the substitution
  property of the logic: the outer induction pulls back through the inner
  interpretation and the two inductions stratify into one
  (`DescriptiveComplexity.StepDef.stratify`), while the interpretations
  compose with the guarded pullback a definable domain requires.
* `DescriptiveComplexity.SecondOrderRelPull` – second-order definability pulls
  back through a *relativized* interpretation
  (`DescriptiveComplexity.SigmaSODefinable.of_relOrderedReduction` and its
  universal twin), the transfer of assignments being a retraction rather than
  a bijection: off-domain junk in a guess is never read.
* `DescriptiveComplexity.FixedPointExpand` – **an induction can be eliminated
  from a `Σ₁` definition**
  (`DescriptiveComplexity.sigmaSODefinable_of_ifpExpand`), by making the
  guessed relations part of the vocabulary – over which the induction defines
  a PTIME problem, hence a `Σ₁` one with no induction left – and merging the
  two existential blocks into one.
* `DescriptiveComplexity.FixedPointReductionClosure` – PTIME, NP and coNP are
  closed under `≤ˡᶠᵖ` (`DescriptiveComplexity.mem_PTIME_of_lfpReduction`,
  `DescriptiveComplexity.mem_NP_of_lfpReduction`,
  `DescriptiveComplexity.mem_coNP_of_lfpReduction`), each by a different
  argument – stratification, the elimination above, complementation – and
  `DescriptiveComplexity.CofinalHardLFP` states hardness under these
  reductions, implied by the library's own
  (`DescriptiveComplexity.CofinalHard.toLFP`).
* `DescriptiveComplexity.FixedPointExpandLevels` – the same elimination under a
  quantifier prefix of **any** length and either polarity
  (`DescriptiveComplexity.exists_expand_sorealize`): the blocks are peeled from
  the outside in, each commuting with the expansion, and the recursion ends at
  one block, where the induction becomes a quantifier of that block's own
  polarity and merges into it – `DescriptiveComplexity.PTIME_subset_NP`
  existentially, `DescriptiveComplexity.PTIME_subset_coNP` universally.
* `DescriptiveComplexity.FixedPointReductionHierarchy` – with it, **every
  level of the polynomial hierarchy and `PH` itself** are closed under `≤ˡᶠᵖ`,
  and so under `≤ᵗᶜ` and `≤ᵈᵗᶜ`
  (`DescriptiveComplexity.mem_sigmaP_of_lfpReduction`,
  `DescriptiveComplexity.mem_piP_of_lfpReduction`,
  `DescriptiveComplexity.mem_PH_of_lfpReduction` and their siblings).
* `DescriptiveComplexity.FixedPointStratifyPartial` – **an inflationary
  induction followed by a partial iteration is one partial iteration**
  (`DescriptiveComplexity.StepDef.pfpHolds_stratifyPFP`). What a partial
  iteration cannot do is gate itself; it does not have to, the gate being an
  arity-`0` variable of the state that the inflationary stratum sets and the
  partial stratum is conjoined with. This is the walk-with-a-preliminary-phase
  of the SO(TC) reading, written as an iteration.
* `DescriptiveComplexity.FixedPointReductionSpace` – hence **PSPACE is closed
  under `≤ˡᶠᵖ`** (`DescriptiveComplexity.mem_PSPACE_of_lfpReduction`, and so
  under `≤ᵗᶜ` and `≤ᵈᵗᶜ`), which closes every class of this library from PTIME
  to PSPACE under all four reduction notions.
* `DescriptiveComplexity.FixedPointReductionStrict` – the embedding of the
  first-order reductions into these is **strict**, unconditionally:
  `DescriptiveComplexity.EVEN` reduces to
  `DescriptiveComplexity.NONEMPTYMARK` in FO(LFP) and by no first-order
  reduction (`DescriptiveComplexity.exists_lfpReduction_not_orderedReduction`),
  since the target is first-order definable and EVEN is not.
* `DescriptiveComplexity.TransitiveClosureParam` – the logarithmic-space
  notion needs walks as *relations*, which
  `DescriptiveComplexity.TCSpec` (a sentence) is not: a
  `DescriptiveComplexity.ParamTCSpec` is a walk with parameters, and a finite
  family of them is a block of relation variables holding their reachability
  relations. Those relations are the value of one inflationary induction
  (`DescriptiveComplexity.TCFamily.inflLimit_toStepDef`) – a walk is a fixed
  point of a very restricted shape – and any existing `TCSpec` becomes a
  formula over them (`DescriptiveComplexity.TCSpec.acceptsF`).
* `DescriptiveComplexity.TransitiveClosureReduction` – a
  `DescriptiveComplexity.TCReduction` (notation `P ≤ᵗᶜ Q`) is an
  interpretation whose formulas may read those relations. It is an FO(LFP)
  reduction (`DescriptiveComplexity.TCReduction.toLFP`), so PTIME, NP and coNP
  are closed under it as well, and so is **NL** – the closure the notion is
  named for – by Immerman's normal form, proved below as an algebra of walks
  (`DescriptiveComplexity.mem_NL_of_tcReduction`,
  `DescriptiveComplexity.TransitiveClosureReductionClosure`). Composition with
  a first-order reduction on the outside is proved
  (`DescriptiveComplexity.TCReduction.trans_rel`,
  `DescriptiveComplexity.TransitiveClosureReductionComposition`): the outer
  reduction contributes no walks, so the composite consults the same ones.
  **Transitivity with itself** is `DescriptiveComplexity.TCReduction.trans`
  (`DescriptiveComplexity.TransitiveClosureReductionTrans`), so `≤ᵗᶜ` is a
  reduction order.
* `DescriptiveComplexity.TransitiveClosureParamPull` – a walk on the
  interpreted structure **is** a walk on the base one
  (`DescriptiveComplexity.ParamTCSpec.comapRel`), its tuples spread over their
  coordinates and the tags of its points carried in the mode. Over a definable
  domain the encoding is no longer a bijection, so the pulled walk is guarded
  and the correspondence
  (`DescriptiveComplexity.ParamTCSpec.reachAt_comapRel_iff`) is stated between
  in-domain nodes – which is where the formulas that read it evaluate it.
* `DescriptiveComplexity.TransitiveClosureTower` – what those pulled walks
  are: a `DescriptiveComplexity.TCTower` is a list of families, each over the
  vocabulary the ones below it expand, so its walks may read the reachability
  relations of earlier walks. That is FO(TC) *with nesting*, and it costs
  nothing – `DescriptiveComplexity.TCTower.inflLimit_toStepDef` says a tower's
  relations are still the value of one inflationary induction, the
  stratification (`DescriptiveComplexity.StepDef.stratify`) of its families'.
* `DescriptiveComplexity.TransitiveClosureReductionDet` – the *deterministic*
  reading, `DescriptiveComplexity.DTCReduction` (notation `P ≤ᵈᵗᶜ Q`), which is
  the many-one reduction of the textbooks: every walk is read through its
  determinization (`DescriptiveComplexity.ParamTCSpec.det`, determinism as a
  formula rather than as a hypothesis, exactly as
  `DescriptiveComplexity.TCSpec.det`), and a walk that is already functional
  loses nothing by it
  (`DescriptiveComplexity.ParamTCSpec.reachAt_det_of_functional`). **LOGSPACE
  is closed under it** (`DescriptiveComplexity.mem_LOGSPACE_of_dtcReduction`).
* **Immerman's normal form, as an algebra of walks.** A
  `DescriptiveComplexity.Decider` (`DescriptiveComplexity.TransitiveClosureDecide`)
  is a walk with two exits, `yes` and `no`, and parameters; it *decides* a
  proposition when, from its start mode and any tuple, `yes` is reachable
  exactly if the proposition holds and `no` exactly if it fails. Negation
  swaps the exits, conjunction runs one decider after the other, and the
  universal quantifier iterates a decider along the order with the bound
  variable frozen into a coordinate – so every first-order formula over an
  expansion by decided relations is decided
  (`DescriptiveComplexity.Decider.exists_of_formula`,
  `DescriptiveComplexity.TransitiveClosureDecideFormula`), and every
  construction preserves *functionality*, which is what serves the
  deterministic logic. The atoms are the reachability relations of walks:
  `DescriptiveComplexity.ParamTCSpec.reachDecider`
  (`DescriptiveComplexity.TransitiveClosureDecideReach`) runs the walk for
  `yes` and, for `no`, the inductive-counting walk of
  `DescriptiveComplexity.TransitiveClosureCompl` – **Immerman–Szelepcsényi with
  parameters**, obtained from the sentence-level theorem by turning the
  parameters into constants of the vocabulary
  (`DescriptiveComplexity.constStructure`, `DescriptiveComplexity.toConst`,
  `DescriptiveComplexity.fromConst`) rather than by touching the counting
  machine; `DescriptiveComplexity.ParamTCSpec.detReachDecider`
  (`DescriptiveComplexity.TransitiveClosureDecideReachDet`) follows the one
  run of a determinized walk with a step budget counted over the walk's own
  nodes, and is functional. A walk over an expansion whose steps are decided
  is then **suspended** into a walk over the base
  (`DescriptiveComplexity.ParamTCSpec.flat`,
  `DescriptiveComplexity.TransitiveClosureFlatten`), the candidate successor
  guessed (`DescriptiveComplexity.ParamTCSpec.reachAt_flat_iff`) or searched in
  the order of nodes, which is functional and simulates a functional outer
  walk (`DescriptiveComplexity.ParamTCSpec.reachAt_flat_iff_of_functional`);
  and a sentence – some source reaches some target – is one decider
  (`DescriptiveComplexity.ParamTCSpec.sentenceDecider`,
  `DescriptiveComplexity.TransitiveClosureSentenceDecide`), hence one
  `DescriptiveComplexity.TCSpec` (`DescriptiveComplexity.Decider.toSpec`).
  `DescriptiveComplexity.TransitiveClosureReductionClosure` pulls the walk
  deciding `Q` back through the reduction
  (`DescriptiveComplexity.TCSpec.pullSpec`) and assembles the two closures,
  `DescriptiveComplexity.TCDefinable.of_tcReduction` and
  `DescriptiveComplexity.DTCDefinable.of_dtcReduction`, with coNL and
  coLOGSPACE in their wake.
* `DescriptiveComplexity.TransitiveClosureReductionTrans` – **transitivity** of
  `≤ᵗᶜ` (`DescriptiveComplexity.TCReduction.trans`) and of `≤ᵈᵗᶜ`
  (`DescriptiveComplexity.DTCReduction.trans`), by the same pieces and no
  normal form on formulas: the outer reduction's walks are pulled back through
  the inner interpretation (`DescriptiveComplexity.TCInterpretation.pulled`),
  flattened (`DescriptiveComplexity.TCInterpretation.flatFamily`) and added to
  the inner family, and the inner interpretation is *extended* to the outer
  family's vocabulary (`DescriptiveComplexity.TCInterpretation.CompositeBlock.extendOuter`),
  a reachability atom of an outer walk being read as “the endpoints have
  encodings between which the flat walk reaches”; the guarded composition
  `DescriptiveComplexity.RelFOInterpretation.compRel` then substitutes those
  formulas for the atoms, and produces exactly the outer reduction's input
  (`DescriptiveComplexity.TCInterpretation.CompositeBlock.extendOuterLEquiv`).
  The composite family is kept abstract
  (`DescriptiveComplexity.TCInterpretation.CompositeBlock`) so that it may be
  read as it is or through its determinization, which is the deterministic
  case – where the pullback of a determinized walk is functional
  (`DescriptiveComplexity.ParamTCSpec.comapRel_functional`), as the searching
  flat walk requires.
* `DescriptiveComplexity.TransitiveClosureReductionStrict` – the same
  separation two notions lower: EVEN reduces to
  `DescriptiveComplexity.NONEMPTYMARK` in FO(≤, TC) and by no first-order
  reduction (`DescriptiveComplexity.exists_tcReduction_not_orderedReduction`),
  and indeed in FO(≤, DTC)
  (`DescriptiveComplexity.exists_dtcReduction_not_orderedReduction`), the
  parity walk never having a choice
  (`DescriptiveComplexity.evenSpec_functional`) – so the gap opens already at
  the deterministic logarithmic-space notion, with a walk along the order
  rather than a fixed point. The same observation gives EVEN its FO(DTC)
  definition (`DescriptiveComplexity.even_dtcDefinable`).

## Inexpressibility: Ehrenfeucht–Fraïssé games

The one part of the library that proves things logic *cannot* do, with no
complexity-theoretic assumption anywhere – the payoff a machine-first
development has no counterpart for.

* `DescriptiveComplexity.FirstOrderDefinable` – plain first-order
  definability of a decision problem, order-free
  (`DescriptiveComplexity.FODefinableFree`) and order-invariant
  (`DescriptiveComplexity.FODefinable`), the bottom of every ladder above and
  the notion these results refute.
* `DescriptiveComplexity.Games.Ehrenfeucht` – **the Ehrenfeucht–Fraïssé
  game** ([Ehrenfeucht 1961][ehrenfeucht1961application]) between two
  structures: legal positions (`DescriptiveComplexity.PartialIso`, agreement
  on the atomic type read across two structures), the graded refinement
  `DescriptiveComplexity.efStage` – whose rounds *append* a coordinate over
  two structures, which is why it is not an instance of the `≡ᵏ` pebble
  skeleton of `DescriptiveComplexity.Invariant.Pebble` – and **the
  methodology lemma** (`DescriptiveComplexity.realize_sentence_of_efEquiv`):
  `n`-round equivalent structures satisfy the same sentences of quantifier
  rank at most `n`, the measure being the `DescriptiveComplexity.qdepth`
  shared with the invariant layer. Everything below is a contrapositive of it.
* `DescriptiveComplexity.Games.Bare` – the strategy on **bare sets**: two
  sets with at least `n` elements each are `n`-round equivalent
  (`DescriptiveComplexity.efEquiv_bare`), so an order-free first-order
  definable property of a bare set is constant beyond a threshold
  (`DescriptiveComplexity.exists_card_bound_of_foDefinableFree`) – first-order
  logic counts up to its quantifier rank and no further.
* `DescriptiveComplexity.Games.Distance`,
  `DescriptiveComplexity.Games.LinearOrder` – **Ehrenfeucht's theorem on
  linear orders**: two finite linear orders with at least `2 ^ n` elements
  each are `n`-round equivalent (`DescriptiveComplexity.efEquiv_linearOrder`).
  The duplicator's invariant is one equation per pair of points – equal
  distances *up to truncation at* `2 ^ n` (`DescriptiveComplexity.truncAt`),
  with the two ends of the order joined to the position as sentinels so that
  distances to them are distances like any other – and a round is one
  application of the answer lemma `DescriptiveComplexity.exists_answer`, where
  the budget halves: copy the distance to the nearer neighbor, or, when both
  are far, land in the middle of a gap the invariant makes twice as wide on
  the other side.
* `DescriptiveComplexity.Games.Gaifman`, `DescriptiveComplexity.Games.Hanf` –
  **Hanf's locality theorem** ([Hanf 1965][hanf1965model]): two finite
  structures are `n`-round equivalent as soon as some bijection matches every
  element with one whose neighborhood of radius `3 ^ n` in the Gaifman graph is
  isomorphic (`DescriptiveComplexity.efEquiv_of_locSim`). The duplicator keeps
  the neighborhoods of the two positions isomorphic
  (`DescriptiveComplexity.BallIso`) at a radius shrinking with the rounds; a
  point picked near the position is answered by its image, one picked far by
  counting, gluing the two isomorphisms (`DescriptiveComplexity.BallIso.glue`).
  One strategy for every structure, so an inexpressibility proof is two
  structures with the same local pictures and nothing more
  (`DescriptiveComplexity.not_foDefinableFree_of_efEquiv`).
* `DescriptiveComplexity.Games.Cycles` – the standard pair: one directed cycle
  of length `2 m` and two of length `m`, with marks, are `n`-round equivalent
  for `m` large against `3 ^ n` (`DescriptiveComplexity.Cycles.efEquiv`). Read
  without quantifiers in another vocabulary, the equivalence survives
  (`DescriptiveComplexity.EFEquiv.transfer`), so the one pair serves
  reachability, connectivity, and acyclicity.
* `DescriptiveComplexity.Games.Extension`, `DescriptiveComplexity.Games.ZeroOne`
  – **the 0-1 law** ([Glebskii et al. 1969][glebskii1969range]; [Fagin
  1976][fagin1976probabilities]): over a finite relational vocabulary without
  nullary symbols, the proportion of the structures on `{0, …, n - 1}`
  satisfying a first-order sentence tends to `0` or to `1`
  (`DescriptiveComplexity.zero_one_law`). The proof stays finite: structures
  satisfying the `k`-th extension axioms are `k`-round equivalent
  (`DescriptiveComplexity.efEquiv_of_extAxioms`), and almost every structure
  satisfies them (`DescriptiveComplexity.tendsto_prob_not_extAxioms`), by a
  union bound over independent blocks of facts. So a problem whose proportion
  of yes-instances oscillates is not first-order without an order
  (`DescriptiveComplexity.FODefinableFree.tendsto_prob`), EVEN for one
  (`DescriptiveComplexity.even_not_foDefinableFree_of_zero_one`).
* `DescriptiveComplexity.Invariant.Bare` – **the order no induction defines**:
  over the empty vocabulary `≡ᵏ` is the equality pattern
  (`DescriptiveComplexity.equivK_bare`, the pebble twin of
  `DescriptiveComplexity.efStage_bare`), so a transposition of the universe
  leaves it alone and every binary variable of an order-free inflationary
  limit is symmetric – whence
  `DescriptiveComplexity.not_isLinearOrder_inflLimit`: **no order-free
  `StepDef` defines a linear order on a bare set**. This is the
  order-invariance of the definability notions of this library as a theorem:
  the order they are handed is not a convenience but something no
  isomorphism-invariant logic can build. It is a statement about a defined
  *relation*; the class-level one needs the two-structure game below, since
  `≡ᵏ` relates tuples inside one structure.
* `DescriptiveComplexity.Invariant.TwoPebble`,
  `DescriptiveComplexity.Invariant.TwoInvariance`,
  `DescriptiveComplexity.Invariant.TwoStages` – **the `k`-pebble game between
  two structures**, the pebble counterpart of the round game above and the
  layer a *Boolean* query needs: the same chain, coinduction and stabilization
  with the two sides in different types (`DescriptiveComplexity.EquivK₂`), the
  `k`-variable invariance lemma across the pair
  (`DescriptiveComplexity.realize_equivK₂`), the collapse on bare sets
  (`DescriptiveComplexity.equivK₂_bare`: `k` pebbles cannot count past `k`,
  whatever the two sizes), and the transfer of an inflationary induction stage
  by stage (`DescriptiveComplexity.StepDef.inflStage_invariant₂`), so that its
  output sentence cannot separate the two structures
  (`DescriptiveComplexity.StepDef.ifpHolds_equivK₂`).
* `DescriptiveComplexity.Problems.Even` – **EVEN is not first-order
  definable** (`DescriptiveComplexity.even_not_foDefinableFree`), and **not
  even order-invariantly so** (`DescriptiveComplexity.even_not_foDefinable`):
  over the empty vocabulary, deciding the parity of the universe is beyond
  first-order logic however it is allowed to use a linear order. It is a
  single walk along that order, though – step to the successor, flip a bit –
  so it *is* FO(≤, TC) definable (`DescriptiveComplexity.even_tcDefinable`),
  hence in `DescriptiveComplexity.NL` (`DescriptiveComplexity.even_mem_NL`).
  Together with the trivial inclusion
  (`DescriptiveComplexity.FODefinable.tcDefinable`, in
  `DescriptiveComplexity.TransitiveClosureFO`: a sentence is the walk that
  takes no step – and a walk with no step is deterministic for want of a
  competitor, so the same construction gives
  `DescriptiveComplexity.FODefinable.dtcDefinable`, the `FO(≤) ⊆ L` end of the
  chain below) that is **`FO ⊊ FO(TC)`**, unconditionally
  (`DescriptiveComplexity.exists_tcDefinable_not_foDefinable`) – a strict
  inclusion proved outright, where every other separation in this library is
  conditional. The same problem separates the *arithmetic* logic from the bare
  order, in the other direction: EVEN **is** AC⁰ definable
  (`DescriptiveComplexity.even_ac0Definable`), the greatest element having rank
  `Nat.card A - 1`, whence **`FO(≤) ⊊ AC⁰`**
  (`DescriptiveComplexity.exists_ac0Definable_not_foDefinable`). That is the
  parity of the *universe*, i.e., of the input's length; the parity of a marked
  *subset* is PARITY, the problem outside AC⁰, about which nothing here is
  claimed – no AC⁰ lower bound is proved in this library. EVEN also settles the
  *unordered* fixed-point question:
  `DescriptiveComplexity.even_not_ifpDefinableFree`, whence
  `DescriptiveComplexity.exists_mem_PTIME_not_ifpDefinableFree` – **order-free
  FO(IFP) does not capture PTIME**, against
  `DescriptiveComplexity.lfpDefinable_iff_mem_PTIME`, which says it does over
  ordered structures. The order in every capture theorem here is doing real
  work.
* `DescriptiveComplexity.StageComparison` – **the stage comparison of a least
  fixed point**: for a monotone operator on the subsets of a finite set, the
  relation “derived, and no later than”. Four conditions that one application
  of the operator checks (`DescriptiveComplexity.StageComparison.IsStageCert`)
  have it as their only solution
  (`DescriptiveComplexity.StageComparison.isStageCert_iff`), which gives a
  least fixed point a first-order certificate with exactly one witness – what
  counting needs, a fixed point alone not being unique.
* `DescriptiveComplexity.MarkWalk` – **walking a marked subset of the order**,
  from its least element to its greatest, each step moving to the next marked
  element. Neither walk built on it counts: `DescriptiveComplexity.syncSpec`
  moves through two markings in step, so the one that runs out first is the
  smaller, and `DescriptiveComplexity.modSpec` moves through one carrying the
  rank of the element held modulo `k`. Both are functional outright, so what
  they decide is in LOGSPACE.
* `DescriptiveComplexity.Problems.MarkCount` – **comparing the sizes of two
  marked subsets** (`DescriptiveComplexity.markCount`), **in LOGSPACE** for
  “more”, “as many”, and “not a multiple of `k`”
  (`DescriptiveComplexity.markCount_gt_mem_LOGSPACE`,
  `DescriptiveComplexity.markCount_eq_mem_LOGSPACE`,
  `DescriptiveComplexity.markCount_mod_mem_LOGSPACE`), by those two walks.
  These are the comparisons the decision classes defined by counting make of
  two witness counts.
* `DescriptiveComplexity.Problems.Parity` – **PARITY**, the parity of a *marked
  subset* rather than of the universe: the problem the AC⁰ lower bound is about,
  in the catalog so that the distinction from EVEN is a definition and not a
  warning. It is **in LOGSPACE** (`DescriptiveComplexity.parity_mem_LOGSPACE`) by
  one deterministic walk – the counter walk of `DescriptiveComplexity.MarkWalk`
  at modulus two, functional outright so that determinizing is free – and
  **not first-order
  definable** (`DescriptiveComplexity.parity_not_foDefinable`), EVEN being the
  instance where everything is marked
  (`DescriptiveComplexity.even_fo_reduction_parity`). With
  `DescriptiveComplexity.even_ac0Definable` and
  `DescriptiveComplexity.ac0Definable_mem_PTIME` that is three sides of
  `AC⁰ ⊊ LOGSPACE`; the fourth, PARITY ∉ AC⁰, is the switching lemma
  ([Ajtai 1983][ajtai1983sigma11]; [Furst, Saxe & Sipser 1984][furst1984parity];
  [Håstad 1986][hastad1986almost]) and is not proved here – this library proves
  **no** AC⁰ lower bound.
* `DescriptiveComplexity.Problems.Reachability.NotFirstOrder`,
  `DescriptiveComplexity.Problems.Connectivity`,
  `DescriptiveComplexity.Problems.Acyclicity` – **REACH, CONN (weak
  connectivity, `DescriptiveComplexity.CONN`), and ACYCLIC
  (`DescriptiveComplexity.ACYCLIC`) are not first-order definable**, twice
  over. Without an order by Hanf's theorem and the cycles above
  (`DescriptiveComplexity.reach_not_foDefinableFree`,
  `DescriptiveComplexity.conn_not_foDefinableFree`,
  `DescriptiveComplexity.acyclic_not_foDefinableFree`); with one,
  order-invariantly, by ordered reductions from EVEN
  (`DescriptiveComplexity.reach_not_foDefinable`,
  `DescriptiveComplexity.conn_not_foDefinable`,
  `DescriptiveComplexity.acyclic_not_foDefinable`), all three built on the walk
  joining each element of the order to the one two steps further
  (`DescriptiveComplexity.Problems.EvenWalk`). Neither proof gives the other:
  locality says nothing once an order is present, and the reductions nothing
  about sentences that do not use one.

## Nondeterministic logarithmic space, by the Krom fragment

* `DescriptiveComplexity.SecondOrderKrom` – SO-Krom ([Grädel
  1992][gradel1992captruthTable]): the same clausal style with the *Krom* (2-CNF)
  restriction in place of the Horn one, at most two second-order literals per
  clause and of either sign (`DescriptiveComplexity.KromProgram`, whose literals carry
  a sign and sit in two `Option` slots, so unit and goal clauses need no
  special case). It captures nondeterministic logarithmic space on ordered
  structures. Neither fragment contains the other: Horn clauses may be wide,
  Krom clauses may have two positive literals – and the difference is exactly
  determinism, a Horn program having a least model where a 2-CNF has none.
* `DescriptiveComplexity.SecondOrderKromPull` – the pullback stays Krom, for the reason
  it stays Horn (the shape constrains second-order atoms; an interpretation
  rewrites input-vocabulary ones, which live in the guard), so
  `DescriptiveComplexity.NL` in `DescriptiveComplexity.LogSpace` is a genuine complexity
  class. The pieces shared with the Horn pullback (atoms, guard pullback, tag
  assignments) live in `DescriptiveComplexity.SecondOrder` and
  `DescriptiveComplexity.SecondOrderPull`.
* `DescriptiveComplexity.LogSpace` – the class `DescriptiveComplexity.NL`. Its inclusion
  in the classes above is *not* syntactic (a Krom kernel is not a Horn kernel)
  and goes through the complete problem: `DescriptiveComplexity.NL_subset_PTIME` and
  `DescriptiveComplexity.NL_subset_NP`, both downstream with 2SAT. That the class is
  closed under complement – `NL = coNL` – is *not* the definitional duality
  that gives `PiP k` from `SigmaP k` but Immerman–Szelepcsényi, proved in
  `DescriptiveComplexity.ImmermanSzelepcsenyi` (`DescriptiveComplexity.NL_eq_coNL`).
* `DescriptiveComplexity.TransitiveClosure` – FO(TC) ([Immerman
  1987][immerman1987languages]), the logic that captures NL on ordered
  structures, in the same kernel-as-data style: a `DescriptiveComplexity.TCSpec` is an
  arity, a finite *mode* component, a first-order transition formula on
  `k`-tuples per pair of modes and two endpoint formulas, with
  `Relation.ReflTransGen` supplying the closure. Modes are what tuples of
  elements cannot supply – a one-element universe has one tuple – and play the
  role tags play in an interpretation. It is the logic in which REACH is stated
  head-on (`DescriptiveComplexity.reach_tcDefinable`) and in which
  Immerman–Szelepcsényi is proved, the bridge that gives `REACH ∈ NL`, the
  clausal fragments defining only the complement.
* `DescriptiveComplexity.TwoCnf` – the criterion for 2-satisfiability ([Aspvall,
  Plass & Tarjan 1979][aspvall1979linear]) with no logic in it at all: over a
  finite type of variables, a 2-CNF is satisfiable iff no literal reaches its
  own negation and back in the implication graph. It is needed once for CNF
  structures (2SAT ∈ PTIME) and once for the atoms of a Krom program (turning a
  Krom definition into a transitive closure); the two differ only in what plays
  the part of a variable.
* `DescriptiveComplexity.KromImplication` and
  `DescriptiveComplexity.KromTransitiveClosure` – **the converse translation**: the
  complement of an SO-Krom definable problem is FO(TC) definable
  (`DescriptiveComplexity.TCDefinable.compl_of_sigmaSOKromDefinable`). A Krom program
  instantiated in a structure *is* a 2-CNF, whose variables are the atoms of
  its block at tuples of elements, so it is satisfiable exactly when no goal
  clause fires and no literal reaches its own negation and back
  (`DescriptiveComplexity.KromImpl.exists_holds_iff`); the second file expresses the
  implication graph as first-order transition formulas
  (`DescriptiveComplexity.KromTC.realize_edgeF`) and walks the cycle-witnessing graph
  of `DescriptiveComplexity.TwoCnf.carryReach_iff`, the start literal, the current one
  and the flag being the mode and the two atoms' arguments the two halves of
  the tuple. With the direction below it gives `co-NL(Krom) = NL(TC)`
  (`DescriptiveComplexity.mem_NL_iff_tcDefinable_compl`); `NL(Krom) = NL(TC)`, and
  with it `REACH ∈ NL`, needs the complementation of FO(TC) itself, which is
  `DescriptiveComplexity.TCDefinable.compl`.
* `DescriptiveComplexity.TransitiveClosureKrom` – the translation that *is* free:
  the complement of an FO(TC) definable problem is SO-Krom definable
  (`DescriptiveComplexity.SigmaSOKromDefinable.compl_of_tcDefinable`), hence in NL, by
  the program guessing the nodes from which an accepting node is reachable, one
  `k`-ary relation variable per mode. `DescriptiveComplexity.unreach_mem_NL` is its
  single-mode, arity-one instance, written out by hand as a worked example.
* `DescriptiveComplexity.InductiveCounting` and `DescriptiveComplexity.TransitiveClosureCompl` –
  **FO(TC) is closed under complement** (`DescriptiveComplexity.TCDefinable.compl`), by
  inductive counting. The machine is combinatorial, on an abstract finite
  linearly ordered node set: eight registers, each a node or a count read as a
  rank, and four nested loops – the stages, the outer scan, the inner scan and
  a certifying walk – that compute `|Rset (d+1)|` from `|Rset d|`, the count
  check leaving a guessed set of layer nodes no room to be too small. The
  first-order layer stores a register as one `k`-tuple beside a mode kept in
  the control, so a configuration *is* a mode with an `8k`-tuple, and compiles
  every atomic constraint of the machine into a formula once the modes are
  known – mode-level conditions (“the least mode”, “this mode covers that
  one”) being decided outside the formula.
* `DescriptiveComplexity.ImmermanSzelepcsenyi` – **`NL = coNL`**
  (`DescriptiveComplexity.NL_eq_coNL`), assembled from the complementation of FO(TC)
  and the two translations against the Krom fragment. It also gives what those
  translations alone could not: NL *is* FO(TC)
  (`DescriptiveComplexity.tcDefinable_iff_mem_NL`), the Krom fragment is closed under
  complement, and `REACH ∈ NL` (`DescriptiveComplexity.reach_mem_NL`).
* `DescriptiveComplexity.TransitiveClosureReach` – **REACH is NL-complete**
  (`DescriptiveComplexity.REACH_NL_complete`), the discharge of FO(TC) into its
  canonical problem. Unlike the clausal discharges, this one emits nothing: the
  graph of the walk of a `DescriptiveComplexity.TCSpec` already *is* a marked graph –
  a node is a mode with a `k`-tuple, which is exactly the universe
  `Tag × A^dim` of a tagged interpretation – so the three defining formulas are
  the specification's own, relabeled
  (`DescriptiveComplexity.reach_hard_of_tcDefinable`). No junk arises, so the
  reduction needs no relativization; the one adjustment is
  `DescriptiveComplexity.TCSpec.pad`, adding a spare mode so that the tag type is
  nonempty, since a reduction must map nonempty structures to nonempty ones.
  UNREACH is complete too (`DescriptiveComplexity.UNREACH_NL_complete`), by
  complementing that reduction – which is again `NL = coNL`, each fragment
  defining only one of the two problems head-on.
* `DescriptiveComplexity.TransitiveClosureDet` and
  `DescriptiveComplexity.TransitiveClosurePull` – FO(DTC), and closure of both
  reachability logics under reductions. Determinism is a *formula*, not a side
  condition: a `DescriptiveComplexity.TCSpec` is read through
  `DescriptiveComplexity.TCSpec.det`, which conjoins to each transition the statement
  that no other transition leaves the current node – a finite conjunction over
  the modes, the mode comparison being static. Every specification then denotes
  a deterministic walk and nothing has to be preserved by a pullback, which is
  what makes the closure argument syntactic. The pullback itself
  (`DescriptiveComplexity.TCSpec.comap`) walks the interpreted structure while
  writing everything on the base one: `k` tags ride along in the mode, the
  coordinates flatten to a `k · d`-tuple, and the resulting bijection of nodes
  carries steps to steps – whence determinism travels for free, “no competing
  successor” being invariant under a bijection.
* `DescriptiveComplexity.DetLogSpace` – the class `DescriptiveComplexity.LOGSPACE`
  (named in full, `L` being a vocabulary everywhere in this development),
  defined by FO(DTC) definability. It is defined by an operator-as-data logic
  rather than by the shape of a kernel, unlike PTIME and NL: no fragment of
  ∃SO comparable to SO-Horn or SO-Krom is known for deterministic logarithmic
  space. `DescriptiveComplexity.LOGSPACE_subset_NL` is a determinized walk being a
  walk, followed by the FO(TC)/SO-Krom translation.
* `DescriptiveComplexity.UnambiguousWalk` – **unambiguity** of a walk on an
  arbitrary relation (`DescriptiveComplexity.UnambiguousWalk`): at most one
  accepting run, a run being a list of nodes from a starting node to an
  accepting one. `DescriptiveComplexity.unambiguousWalk_iff` restates it without
  lists, through the *useful* nodes, those between a starting node and an
  accepting one: at most one useful starting node, steps functional between
  useful nodes, and no useful accepting node with a useful successor.
* `DescriptiveComplexity.TransitiveClosureUnamb` and
  `DescriptiveComplexity.UnambLogSpace` – unambiguous FO(TC) definability
  (`DescriptiveComplexity.ULDefinable`: one transitive closure, unambiguous on
  every instance and for every order) and the class `DescriptiveComplexity.UL` it
  defines, unambiguous logarithmic space. Unambiguity is a promise and not a
  formula, unlike determinism; it survives the pullback through an
  interpretation because the pulled walk has the same nodes
  (`DescriptiveComplexity.ULDefinable.of_orderedReduction`).
  `DescriptiveComplexity.UL_subset_NL` forgets the promise.
* `DescriptiveComplexity.TransitiveClosureFlattenUnamb` and
  `DescriptiveComplexity.TransitiveClosureUnambClosure` – **UL is closed under
  logarithmic-space reductions** (`DescriptiveComplexity.mem_UL_of_dtcReduction`,
  `DescriptiveComplexity.ULDefinable.of_dtcReduction`). The walk pulled back
  through the reduction gets one starting mode and one final mode, so that its
  source and target formulas are steps like the others
  (`DescriptiveComplexity.ParamTCSpec.withEnds`), and is flattened with the
  successor guessed: a functional decider turns a wrong guess into a stuck
  run and a right one into a single run, so the flat walk has the accepting
  runs of the pulled one
  (`DescriptiveComplexity.ParamTCSpec.flat_unambiguous`).
* `DescriptiveComplexity.Isolation.Weights` – **the isolation theorem for layered
  digraphs** (`DescriptiveComplexity.Isolation.exists_minIsolating`,
  [Hoza 2026][hoza2026nl]): vertex weights read off a seed and a code, the
  weight of a vertex being scaled by a power of the base that grows with the
  2-adic valuation of its layer, such that for every layered digraph some seed
  makes the path of minimum weight unique between any two vertices. Pure
  combinatorics, stated as a count of seeds: a pair of minimum-weight paths
  that part at the layer of greatest valuation rules out all but `2 ^ (ℓ - d)`
  seeds, `d` being the distance of the code.
* `DescriptiveComplexity.Isolation.Code` – **a code for the isolation theorem,
  carried by the seed**: blocks of Toeplitz matrices over the two-element
  field, a seed of `K · (μ + m)` bits giving each `m`-bit name a codeword of
  `K · μ` bits. Counting shows that some seed gives a code of the distance the
  isolation theorem needs (`DescriptiveComplexity.Isolation.exists_code`, a
  Gilbert–Varshamov bound), so no explicit code is constructed;
  `DescriptiveComplexity.Isolation.exists_code_minIsolating` is the two
  existence statements together.
* `DescriptiveComplexity.MinUnique` – **unambiguous inductive counting**
  ([Reinhardt and Allender 2000][reinhardt2000making]). A graph is *min-unique*
  from a vertex when every vertex reachable from it has exactly one shortest
  path from it (`DescriptiveComplexity.MinUnique.MinUniqueFrom`, stated on
  the last edge of a shortest path;
  `DescriptiveComplexity.MinUnique.minUniqueFrom_iff_walk` is the statement on
  whole paths). The machine
  `DescriptiveComplexity.MinUnique.MStep` looks for a marked source that
  reaches a marked target and from which the graph is min-unique: stage by
  stage it knows the size of the ball around the source and the sum of the
  distances in it, and these two numbers leave a scan of the ball a single
  way to succeed. It accepts exactly the graphs that have such a source
  (`DescriptiveComplexity.MinUnique.sound`,
  `DescriptiveComplexity.MinUnique.complete`) and has at most one accepting
  run on every graph, min-unique or not
  (`DescriptiveComplexity.MinUnique.unambiguous`).
  `DescriptiveComplexity.MinUnique.muSpec` runs it inside one transitive
  closure, on the graph of an arbitrary single-`TC` specification, with the
  register encoding of the Immerman–Szelepcsényi construction; the tuple of a
  register that holds nothing is pinned, which is what keeps the closure
  unambiguous (`DescriptiveComplexity.MinUnique.muSpec_unambiguous`).
* `DescriptiveComplexity.HeadRelation` – **a head program as a relation a
  reduction may read**: the deterministic compilation of a head program is a
  walk of a `DescriptiveComplexity.TCFamily`, and “started with its heads on
  these elements, the program exits `true`” is a formula with those elements
  free (`DescriptiveComplexity.HeadProgram.exitF`), which holds exactly where
  a deciding program's property does
  (`DescriptiveComplexity.HeadProgram.realize_exitF_of_decides`). At the bit
  program it is `BIT` (`DescriptiveComplexity.HeadProgram.bitF`), which no
  first-order reduction can define.
* `DescriptiveComplexity.Isolation.Graph` – **from isolating weights to a
  min-unique graph**: a vertex of weight `w` becomes a chain of `w` edges
  (`DescriptiveComplexity.Isolation.ChainE`), up to a number of extra edges
  that depends on the layer alone, and min-isolating weights make the chain
  graph min-unique from the start of every chain of the first layer
  (`DescriptiveComplexity.Isolation.minUniqueFrom_chain`). A graph on
  arbitrary vertices *draws* the chains
  (`DescriptiveComplexity.Isolation.Draws`) when each one runs from an entry
  to an exit by steps without a choice, and is then min-unique as well
  (`DescriptiveComplexity.Isolation.Draws.minUniqueFrom`).
  `DescriptiveComplexity.Isolation.Counter` supplies the stretches of a
  prescribed length: the tuples below given bounds, walked in lexicographic
  order, are as many as the product of the bounds
  (`DescriptiveComplexity.Isolation.steps_ctr`).
* `DescriptiveComplexity.Problems.MinUniqueReach` – **MIN-UNIQUE REACH is in
  UL** (`DescriptiveComplexity.muReach_mem_UL`): over graphs with marked
  sources and targets, some marked source reaches a marked target and the
  graph is min-unique from it (`DescriptiveComplexity.MUREACH`).
* `DescriptiveComplexity.Isolation.Gadget` and
  `DescriptiveComplexity.Isolation.Seed` – **the graph of the reduction**. A
  vertex is a place and a tuple of elements
  (`DescriptiveComplexity.Isolation.Gadget.GV`): the seeds of the code and of
  the weights, a vertex of the digraph and a layer, and the working
  coordinates of a walk that computes one bit of the codeword by a parity loop
  and then spends, when that bit and the bit of the seed are set, as many
  steps as a power of eight in a counter. The edges
  (`DescriptiveComplexity.Isolation.Gadget.GE`) are stated on ranks, with no
  formula, and draw the chains of the layered digraph with self-loops
  (`DescriptiveComplexity.Isolation.Gadget.draws`). A tuple carries a pair of
  seeds and every pair is carried by some tuple
  (`DescriptiveComplexity.Isolation.Gadget.exists_tuple`), the length of a
  chain is the weight of its vertex up to a constant
  (`DescriptiveComplexity.Isolation.Gadget.gLen_eq`), so some tuple makes the
  graph min-unique (`DescriptiveComplexity.Isolation.Gadget.exists_seed`) and
  reachability in the digraph is the existence of a marked entry from which
  the graph is min-unique and reaches a marked vertex
  (`DescriptiveComplexity.Isolation.Gadget.exists_good_iff`).
* `DescriptiveComplexity.Isolation.Definable` – **predicates a reduction may
  read, without writing their formulas**: a predicate on valuations is
  definable (`DescriptiveComplexity.Isolation.Dfn`) when one formula over the
  ordered vocabulary of marked graphs expanded by `BIT` says it at every
  instance, and the definable predicates are closed under the connectives, the
  quantifiers over an element or a tuple, and finite conjunctions and
  disjunctions. `DescriptiveComplexity.Isolation.Formulas` shows this way that
  the edges of the graph are definable
  (`DescriptiveComplexity.Isolation.Gadget.dfn_ge`).
* `DescriptiveComplexity.Isolation.Reduction` – **REACH reduces to MIN-UNIQUE
  REACH in deterministic logarithmic space**
  (`DescriptiveComplexity.Isolation.reach_dtc_reduction_muReach`). In a
  universe of at most eight elements, where the counting of the isolation
  theorem does not go through, the emitted graph has no edge and marks every
  vertex exactly when a marked source reaches a marked target in seven steps.
* `DescriptiveComplexity.UnambLogSpaceCollapse` – **NL = UL**
  (`DescriptiveComplexity.UL_eq_NL`, [Hoza 2026][hoza2026nl]), from the three
  items above and the closure of UL under logarithmic-space reductions, with
  `DescriptiveComplexity.reach_mem_UL`,
  `DescriptiveComplexity.reach_UL_complete`,
  `DescriptiveComplexity.UL_eq_coUL`, and
  `DescriptiveComplexity.LOGSPACE_subset_UL`.
* `DescriptiveComplexity.Problems.Game` – **GAME, alternating reachability**
  (`DescriptiveComplexity.GAME`), and `DescriptiveComplexity.game_mem_PTIME`.
  An AND/OR graph is a directed graph whose nodes are split between two players,
  with a set of nodes that win outright; a node is winning when it wins
  outright, or belongs to the existential player and *some* successor wins, or
  belongs to the universal player, *has* a successor and *all* its successors
  win. Read with the universal player removed those are the three clauses of
  `DescriptiveComplexity.REACH`, so this is reachability with alternation – one
  operator more, one class up. A universal node with no successor **loses**,
  which is the convention `DescriptiveComplexity.ATMData.AltWin` already uses,
  and matching them is what will let an alternating machine's configuration
  graph be an instance with nothing to adjust. Membership is FO(LFP)
  definability (`DescriptiveComplexity.game_lfpDefinable`) with one twist: the
  universal clause is not a Horn body, so a second relation variable computes
  “every successor at least `y` wins” by a scan of the order from its greatest
  element down (`DescriptiveComplexity.order_induction_down`). Hardness
  (`DescriptiveComplexity.game_PTIME_hard`) is unit propagation read as a game:
  variables are existential nodes, clauses universal ones, a clause with no
  negative literal wins outright, and the goal clauses are the marked starts, so
  the existential player wins exactly when the Horn formula is
  *un*satisfiable – hardness of the complement, carried back by
  `DescriptiveComplexity.piP_zero_eq`, the same last step CVP's hardness takes.
  Whence `DescriptiveComplexity.game_PTIME_complete`.
* `DescriptiveComplexity.Problems.Datalog` – **the data complexity of
  Datalog**: the query of a fixed Datalog program
  (`DescriptiveComplexity.DatalogQuery`, pure Datalog, its semantics the
  least model as an inductive predicate) is in `PTIME`
  (`DescriptiveComplexity.datalogQuery_mem_PTIME`, the program read as an
  FO(LFP) definition whose guards are its extensional atoms), and the query of
  the dual-rail circuit program is `PTIME`-complete
  (`DescriptiveComplexity.datalogQuery_cvpProgram_PTIME_complete`,
  [Vardi 1982][vardi1982complexity]): that query is CVP itself
  (`DescriptiveComplexity.datalogQuery_cvpProgram`).
* `DescriptiveComplexity.Problems.Csp` – **constraint satisfaction and
  pp-interpretations**: the CSP of a template (`DescriptiveComplexity.CSP`,
  a homomorphism to it), in NP for a finite template over a finite vocabulary
  (`DescriptiveComplexity.csp_mem_NP`), and the first-order reduction, without
  order, from `CSP(B)` to `CSP(B')` when `B'` pp-interprets `B`
  (`DescriptiveComplexity.PPInterpretation.cspReduction`,
  [Jeavons 1998][jeavons1998algebraic]). An instance becomes one with a
  variable per coordinate of each element, and witnesses for the quantified
  variables of the domain formula at each element and of the formula of each
  relation at each constraint; every other tagged tuple is a variable with no
  constraint, which is why no domain formula is needed. pp-definability is
  the case of dimension one (`DescriptiveComplexity.PPInterpretation.ofDefinable`).
  **Schaefer's theorem** for Boolean templates
  (`DescriptiveComplexity.csp_schaefer`, [Chen 2006][chen2006rendezvous]): a
  constant, conjunction, disjunction, or majority as a polymorphism puts the
  CSP in PTIME, by SO-Horn or SO-Krom definitions, and so does minority, by a
  first-order reduction to XOR-SAT
  (`DescriptiveComplexity.csp_mem_PTIME_of_min`); with none of Schaefer's six
  polymorphisms, the only polymorphisms are projections and negated
  projections, the template pp-interprets the triangle, and the CSP is
  NP-complete (`DescriptiveComplexity.csp_NP_complete_of_not_schaeferTractable`).
* `DescriptiveComplexity.Problems.XorSat` – **XOR-SAT**, linear equations over
  the two-element field, one equation and one unknown per element of a marked
  graph (`DescriptiveComplexity.XorSat`), **is in PTIME**
  (`DescriptiveComplexity.xorSat_mem_PTIME`): Gauss–Jordan elimination on
  systems that may be singular, rows never exchanged and columns without
  pivot skipped (`DescriptiveComplexity.Echelon.solvable_iff`), is two
  inflationary sweeps over the column tuples
  (`DescriptiveComplexity.Echelon.Sys2.exists_stepDef`).
* `DescriptiveComplexity.MachinesAltSpace` and
  `DescriptiveComplexity.Problems.MachineAltSpace` – **alternating acceptance in
  bounded space** (`DescriptiveComplexity.ATMAcceptSpace`), the EXPTIME
  candidate. It is `DescriptiveComplexity.ATMData.AltAccepts` with the step
  budget dropped, exactly as `DescriptiveComplexity.TMData.AcceptsSpace` is
  `DescriptiveComplexity.TMData.Accepts` with it dropped, so winning becomes the
  least fixed point of the game operator – an inductive predicate
  (`DescriptiveComplexity.ATMData.AltWin`), agreeing with the budgeted
  definition over a finite configuration space
  (`DescriptiveComplexity.ATMData.altWin_iff_exists_altAcc`). The alternation is
  *unbounded*: `DescriptiveComplexity.ATMData.BlocksWellFormed` is dropped for
  `DescriptiveComplexity.ATMData.BlocksSplit`, which only asks that the two
  marks of `FirstOrder.Language.truthTableAlt 2` partition the states, so no second
  machine record and no restated transport lemma is needed. With no universal
  state the model is the space-bounded nondeterministic one
  (`DescriptiveComplexity.ATMData.altAcceptsSpace_true_iff_acceptsSpace`), so it
  is a conservative extension.
* `DescriptiveComplexity.Problems.MachineAltSpace.Membership` –
  **`ATMAcceptSpace ∈ EXPTIME`**
  (`DescriptiveComplexity.atmAcceptSpace_mem_EXPTIME`), a natural problem
  of EXPTIME and the half of `APSPACE = EXPTIME` ([Chandra–Kozen–Stockmeyer
  1981][chandra1981alternation]) that this design reaches. The machine is a
  `DescriptiveComplexity.SOGameSpec` at the block with one variable for the
  state, one for the head and one – binary – for the tape; its `move` sentence
  is `DescriptiveComplexity.TMData.Step` with seven elements of the *base*
  quantified (the transition, the two states, the two head positions, the symbol
  read and the symbol written) and one universal pair for the cells the head
  does not touch, so nothing quantifies over a configuration and the sentence is
  first-order over the base. The correspondence with
  `DescriptiveComplexity.ATMData.AltWin` is a bisimulation between two
  inductives of the same shape, needing only *a move lands on a configuration*
  and *a start is a configuration*, so the block's junk assignments are never
  reached. The two promises `DescriptiveComplexity.TMData.WellFormed` and
  `DescriptiveComplexity.ATMData.BlocksSplit` ride on the `start` sentence:
  `DescriptiveComplexity.ExpDefinable` compares `P A` with `Q (X.Map A)` and has
  nowhere else to put a condition on `A` alone.
* `DescriptiveComplexity.Exponential.GameInterp` – **`ATMAcceptSpace` is
  EXPTIME-complete** (`DescriptiveComplexity.atmAcceptSpace_EXPTIME_complete`),
  i.e., **`APSPACE = EXPTIME`** ([Chandra–Kozen–Stockmeyer
  1981][chandra1981alternation]): an alternating machine given as much space as
  its input has positions decides exactly the problems of deterministic
  exponential time. Hardness is a machine *written* by the reduction, from
  `EXPTIME = SO-GAME`: the tape holds two assignments of the game's block, cell
  by cell, and the control walks the six questions of the game
  (`DescriptiveComplexity.GameQuestion`) as quantifier prefixes, the existential
  player claiming the truth value of every block atom and the universal player
  challenging one of them – the challenge being *sought* on the tape, which is
  why no evaluator for arbitrary formulas is ever needed. The nine rule
  families and their walks are `DescriptiveComplexity.Exponential.GameMachine`;
  the simulation is `DescriptiveComplexity.altAcceptsSpace_iff_accepts`, forward
  in `DescriptiveComplexity.Exponential.GamePlay` and backwards in
  `DescriptiveComplexity.Exponential.GamePlayBack`, whose induction has to
  follow the universal sweep *forward* along a chain its motive quantifies over,
  a mid-sweep configuration having nothing true to say. The reduction is an
  ordinary ordered one, not a relativized one: the machine's `Posn` excludes the
  junk tuples by a relation rather than by the universe.
* `DescriptiveComplexity.Problems.ReachabilityDet` – **REACHd is LOGSPACE-complete**
  (`DescriptiveComplexity.REACHd_LOGSPACE_complete`). The outdegree bound of the
  textbook statement is imposed semantically rather than as a promise: the walk
  follows an arc only when it is the only arc out of its source
  (`DescriptiveComplexity.DetEdge`), so every marked graph is a legal instance and
  invariance is free. Membership is `DescriptiveComplexity.reachSpec` read through its
  determinization; hardness reuses the FO(TC) interpretation verbatim, the graph
  of a determinized walk being functional, so that its forced arcs are all of
  its arcs. Both halves are cheaper than REACH's, whose membership needs
  Immerman–Szelepcsényi – the fragment asymmetry that forces it does not arise
  for an operator-based logic.
* `DescriptiveComplexity.HeadAutomaton` – **the machine model of the
  logarithmic-space level**, and the containment “machine ⊆ logic” for it. The
  model is a *two-way `k`-head automaton over the structure*: a finite control,
  `k` heads each holding an element of the universe, **no work tape**; a step
  reads the truth values of a fixed finite list of **quantifier-free** tests of
  the head positions (the `test_qf` field is what keeps the model a machine
  rather than first-order logic in disguise) and moves each head to the least or
  greatest element, to another head, or to the immediate successor or
  predecessor of another head – a head at the last element moving right having
  no successor, so the transition is disabled, as in
  `DescriptiveComplexity.TMData`. It is deliberately *not* a one-way `DFA`/`NFA` over
  an alphabet: the input is a structure and not a word, so such a machine would
  have to be given a serialization, and one-way single-head machines recognize
  only regular languages – the two-wayness and the `k` heads *are* the
  logarithmic-space bound. A configuration is a control state with a `k`-tuple,
  which is exactly a `DescriptiveComplexity.TCSpec.Node`, so an automaton compiles
  into a specification whose modes are its states
  (`DescriptiveComplexity.HeadAutomaton.toSpec`), whence
  `DescriptiveComplexity.mem_NL_of_automaton` and, for a deterministic control,
  `DescriptiveComplexity.mem_LOGSPACE_of_automaton`.
* `DescriptiveComplexity.HeadProgram` – **the assembly language of those
  machines**: the same model with its transitions presented one at a time, each
  with its own quantifier-free guard and with two *exits*, so that machines can
  be pasted together. A fragment's specification is
  `DescriptiveComplexity.HeadProgram.Runs` – which exits are reachable, with which
  head positions – split into an exact soundness half and a completeness half
  that is up to the *scratch* heads, the ones a fragment may leave dirty.
  Everything is built with one combinator,
  `DescriptiveComplexity.HeadProgram.wireP`: a finite family of fragments, one per
  node of a control graph. `DescriptiveComplexity.HeadProgram.runs_wireP` reduces the
  runs of the assembly to a *walk in the control graph* whose steps are the runs
  of the fragments, which is what every correctness proof downstream argues
  about; its engine is
  `DescriptiveComplexity.HeadProgram.Embeds.reach_cases`, that a run which starts
  inside a fragment either is still inside it or has left it by one of its
  exits. Two compilations back to `DescriptiveComplexity.HeadAutomaton` enable either
  every transition whose guard holds or only the first, the latter being
  syntactically deterministic whatever the guards.
* `DescriptiveComplexity.HeadEval` – **a machine can decide any fixed first-order
  formula of its head positions** (`DescriptiveComplexity.HeadProgram.decides_evalP`),
  by structural recursion on the formula: atoms are guards, implication is a
  branch, and a quantifier is a *sweep* of two fresh heads – one walking the
  order from the least element, one parked at the greatest so that “the sweep is
  over” is the atom “these two heads are equal”. Quantifiers are thus not read
  but walked, which is why quantifier-free guards cost nothing in expressive
  power, and the sweep is deterministic
  (`DescriptiveComplexity.HeadProgram.deterministic_evalP`).
* `DescriptiveComplexity.HeadCapture` – **the capture theorem for NL**
  (`DescriptiveComplexity.tcDefinable_iff_automaton`,
  `DescriptiveComplexity.mem_NL_iff_automaton`): every FO(TC) definable problem is
  recognized by a two-way multi-head automaton, so the machine model and the
  logic define the same class. The machine keeps the walk's current tuple on one
  block of heads and a candidate on another, holds the *mode* in its control –
  where it must be, a one-element universe having only one tuple – and loops:
  guess a source, evaluate the target formula, else guess a candidate, evaluate
  the transition formula, commit. Guessing (a head walked up the order for a
  nondeterministic number of steps) is the only nondeterminism. Soundness is an
  invariant carried along the control walk – the current tuple is a node
  reachable from a source – and completeness an induction along
  `DescriptiveComplexity.TCSpec.Reach`.
* `DescriptiveComplexity.HeadCaptureDet` – **the capture theorem for L**
  (`DescriptiveComplexity.dtcDefinable_iff_automaton`,
  `DescriptiveComplexity.mem_LOGSPACE_iff_automaton`): the same statement for FO(DTC)
  and *deterministic* machines. A deterministic machine may not guess, so it
  **searches** – the candidate tuple, the source tuple and the counter are each
  a block of heads walked by the odometer of `DescriptiveComplexity.HeadLex`
  (`lexNextP`, the lexicographic successor of a block, tested against a head
  parked at the greatest element, since maximality of one head is not a
  quantifier-free fact) – and it **counts**, so that a walk leading nowhere is
  abandoned rather than followed around its cycle for ever. The budget is
  `DescriptiveComplexity.WalkBudget`: a node reachable along a *functional* relation
  is reachable in fewer steps than the type has elements, and a counter in a
  finite linear order can tick as often as its rank leaves room. The two meet
  because the machine's counter – a mode in the control above a tuple on a block –
  *is* a finite linear order, whose covers are exactly its ticks and which has
  exactly as many values as the specification has nodes. Soundness is again an
  invariant along the control walk; completeness is the walk (an induction on the
  steps left, on the budget) inside the source enumeration (an induction
  downwards along the same order, the walk lemma supplying the return to the next
  source when one leads nowhere).
* `DescriptiveComplexity.Problems.ReachabilityDet.Complement` – **`L = coL`**
  (`DescriptiveComplexity.LOGSPACE_eq_coLOGSPACE`) and **UNREACHd is
  LOGSPACE-complete** (`DescriptiveComplexity.UNREACHd_LOGSPACE_complete`). Everything
  rests on one membership statement: the complement of REACHd is itself a
  deterministic walk, which *scans* – it tries each vertex as a source in the
  order of the structure, following forced arcs from it with a budget, and
  accepts once the candidates are exhausted. The budget is a third coordinate
  holding a vertex, read through `DescriptiveComplexity.orank`, and it replaces cycle
  detection: a walk that has not arrived after `|A| - 1` steps never will, since
  a minimal number of steps visits distinct vertices
  (`DescriptiveComplexity.exists_iterate_lt_card`). The scan quantifies the sources
  itself because acceptance quantifies the *start* node existentially while a
  complement needs them universally. Given that one problem, closure of the
  class under complement is free: a reduction complements along with its two
  problems, and REACHd is hard.
* `DescriptiveComplexity.Problems.TwoSat` – **2SAT is NL-complete**
  (`DescriptiveComplexity.TwoSAT_NL_complete`), the NL-level analogue of HORN-SAT for
  PTIME. A member by a Krom program that guesses the truth assignment and reads
  each clause through a covering pair of occurrences, enforcing the width
  promise and the absence of an empty clause by *guards* – first-order over the
  input, so a promise costs one goal clause; NL-hard by the Krom discharge,
  which emits one propositional 2-clause per clause of the program and per
  instantiation satisfying its guard, the output being width-two by
  construction. The scaffolding shared with the Horn discharge (dimension,
  tags, guard and atom-occurrence formulas over the canonical padding) is
  `DescriptiveComplexity.ClauseDischarge`. 2SAT is *also* in PTIME
  (`DescriptiveComplexity.twoSat_mem_PTIME`), by a Horn program guessing reachability
  in the implication graph of the 2-clauses and rejecting a variable that
  reaches its own negation and back – the classical criterion of [Aspvall,
  Plass & Tarjan 1979][aspvall1979linear], formalized in
  `DescriptiveComplexity.Problems.TwoSat.Implication`; this is what yields the two
  inclusions of NL.

## The numeric predicates, and AC⁰

The bottom of the ordered world, and the only vocabulary here that is a
*function of the order* rather than part of an instance.

* `DescriptiveComplexity.Arithmetic` – the arithmetic expansion
  `FirstOrder.Language.arith`: a binary `≤` and two ternary symbols read on a
  finite linear order through the rank of an element
  (`DescriptiveComplexity.orank`), as `orank x + orank y = orank z` and
  `orank x * orank y = orank z`. Relations, not functions, hence *truncated*: a
  sum that does not fit has no witness, and overflow is the first-order
  `¬∃z, plus x y z` (`DescriptiveComplexity.no_plus_iff_card_le`). Since the
  interpretation is canonical, an FO(≤) sentence is read arithmetically by a
  language map (`DescriptiveComplexity.sumOrderToArith`), and – the smallest
  thing the numeric predicates buy over a bare order – the *size* of the
  universe becomes visible: `DescriptiveComplexity.evenCardSentence` says that
  it is even, by the parity of the top rank.
* `DescriptiveComplexity.ArithmeticDefinable` – **AC⁰** as a logic:
  `DescriptiveComplexity.AC0Definable`, one sentence over the arithmetic
  expansion deciding the problem on every finite ordered instance. Classically
  this is `FO(≤, +, ×) = FO(≤, BIT)` and (DLOGTIME-)uniform AC⁰ ([Immerman
  1999][immerman1999descriptive], Thm 1.17; [Barrington, Immerman & Straubing
  1990][barrington1990uniformity]); the vocabulary identification
  `FO(≤, +, ×) = FO(≤, BIT)` – both halves of Thm 1.17 – **is a theorem here**
  (`DescriptiveComplexity.ac0Definable_iff_ltDecidable`, below), while the
  circuit reading stays classical, no circuit model being introduced. `+` and `×`
  are primitive rather than `BIT` because it is *they* whose interpreted-universe
  analogue is schoolbook arithmetic on base-`n` digits, where `BIT`'s is base
  conversion. Two features distinguish this notion from every other definability
  notion here: there is **no order-free variant**, the numeric predicates being
  meaningless without an order; and closure under complement is free
  (`DescriptiveComplexity.AC0Definable.compl`), the defining object being a
  sentence, where NL needed Immerman–Szelepcsényi. `FO(≤) ⊆ AC⁰` is transport
  (`DescriptiveComplexity.FODefinable.ac0Definable`) and is **strict**, by EVEN
  (`DescriptiveComplexity.exists_ac0Definable_not_foDefinable`, below).
* `DescriptiveComplexity.ArithmeticFixedPoint` – **`AC⁰ ⊆ PTIME`**
  (`DescriptiveComplexity.ac0Definable_mem_PTIME`), because the numeric
  predicates are themselves an induction: two relation variables of arity 3,
  `plus` walking `y` and `z` down the order in lockstep and `times` peeling one
  copy of `x` off `y` and adding it back with `plus`, in *one simultaneous*
  `DescriptiveComplexity.StepDef` – no stratification, the occurrences being
  positive. Soundness is an induction on the stages, completeness needs no stage
  count at all, only that the limit is closed under the clauses
  (`DescriptiveComplexity.inflLimit_arith_iff` is the resulting identification of
  the limit with the arithmetic). What makes the last step free is that the
  numeric predicates are *symbols*: the translation of an AC⁰ sentence is a
  language map (`DescriptiveComplexity.arithToBlock`), not a recursion, and
  `StepDef` accepts an unrestricted first-order output – which is exactly what an
  AC⁰ sentence needs, its numeric atoms sitting under any number of negations.
  The route through `FO(DTC)` does not work in the same way: a
  `DescriptiveComplexity.TCSpec` is one operator over first-order kernels with no
  relation variables, so the sharper `AC⁰ ⊆ LOGSPACE` wants the multi-head
  automaton instead. `DescriptiveComplexity.HeadArith` is the beginning of that
  route: `DescriptiveComplexity.HeadProgram.plusP` **decides the addition of two
  ranks** (`DescriptiveComplexity.HeadProgram.decides_plusP`), by walking one
  scratch head up from the first summand while a second counts to the second
  summand. The design decision that makes its specification clean is that the
  overflow marker – needed because “this head is at the greatest element” is not
  a quantifier-free fact of one head, while “these two heads are equal” is – is
  **parked by the fragment itself**, as a third scratch head, rather than being
  an input the caller must have prepared: a marker sitting anywhere else gives a
  walk with three regimes (exit `false` early, answer, or run off the end with no
  exit at all), and a specification stated by the marker's value, as
  `DescriptiveComplexity.HeadProgram.lexRel` must be.
  `DescriptiveComplexity.HeadProgram.timesP` then **decides the multiplication**
  (`DescriptiveComplexity.HeadProgram.decides_timesP`) with an addition *inside*
  it: an outer loop counts the rounds, and in each round a **scan** walks a
  candidate up the order asking `plusP` whether it carries the accumulator plus
  the first factor – which is how a decider is made to compute. Its three-level
  head layout is what makes the composition work: interface, then the four
  working heads, then the addition's own scratch heads, the middle level being
  where `DescriptiveComplexity.HeadProgram.runs_wireP`'s locality requirement
  lives.
* `DescriptiveComplexity.HeadEvalArith` – **`AC⁰ ⊆ LOGSPACE`**
  (`DescriptiveComplexity.ac0Definable_mem_LOGSPACE`), the sharp bound, by
  evaluating the sentence with a deterministic multi-head automaton of
  `qdepthA φ + 7` heads. It is `DescriptiveComplexity.HeadProgram.evalP` with one
  case split four ways: an atom of the input vocabulary and an atom of `≤` stay
  quantifier-free **guards**, while `plus` and `times` become the two *programs*
  above – they are not relations of the instance at all, but functions of the
  order, so they must be computed and not read. The sweep, the branch and the
  head accounting are reused unchanged, which is why the file is short; what it
  adds is `DescriptiveComplexity.relVar` and `DescriptiveComplexity.relTerm`
  (over a relational vocabulary a term *is* a variable, which is how an atom's
  arguments become head indices) and the head layout
  `DescriptiveComplexity.HeadProgram.ArithScratch`, seven heads above the
  quantifier region. With this the bottom of the ladder is pinned:
  `FO(≤) ⊊ AC⁰ ⊆ LOGSPACE ⊆ NL ⊆ PTIME`, the first inclusion strict and the
  strictness of the second exactly the switching lemma.
* `DescriptiveComplexity.LogTime` – **a machine model for the bottom of the
  ladder**, in the shape the logarithmic-time hierarchy prescribes
  ([Sipser 1983][sipser1983borel];
  [Barrington, Immerman & Straubing 1990][barrington1990uniformity]) rather than
  that of circuit families. A `DescriptiveComplexity.LTMachine` fills a list of
  registers, each by one of the two players – a register is an address of
  `DescriptiveComplexity.posCount A ≈ log n` bits, so filling one is the
  logarithmic block of guesses of the `Σₖ-TIME(log n)` normal form, and an
  alternation is a change of polarity along the list – and then runs a
  deterministic **bit-level** base: a Boolean combination of *queries* (an input
  relation at a tuple of registers, which is the random access to the instance:
  reading the input at an address *is* evaluating a relation at a tuple), of
  *reads* (`DescriptiveComplexity.BaseTest.bit`: the bit of one register at the
  position named by another, the random access to the machine's own addresses)
  and of *sweeps*, single passes over the bit positions by a finite automaton
  reading one bit of each register at each position. Nothing in the base
  evaluates a numeric predicate, and that is the point: the arithmetic must be
  built, which `DescriptiveComplexity.leSweep_accepts` and
  `DescriptiveComplexity.plusSweep_accepts` do for `≤` and `plus` – the
  bit-level analogues of `DescriptiveComplexity.HeadProgram.plusP`. The model is
  **exactly a logic** (`DescriptiveComplexity.ltDecidable_iff_bitDefinable`):
  logarithmic time with constantly many alternations decides exactly the
  problems defined by a *prenex* sentence over `≤`, `+` and the bit atom
  `DescriptiveComplexity.BitIx` – the classical `BIT(x, i)`, the position named
  by the element whose *rank* is the exponent – that is, exactly `FO(≤, BIT)`,
  since `+` is itself derived (`DescriptiveComplexity.bitDef_plus_free`, by
  carry-lookahead). The alternations are constant because a machine fixes its
  register list and their polarities, so the class is the logarithmic-time
  hierarchy `⋃ₖ Σₖ-TIME(log n)`, which is AC⁰, and not the strictly larger
  ALOGTIME, i.e., DLOGTIME-uniform NC¹ ([Ruzzo 1981][ruzzo1981uniform]).
  One direction (`DescriptiveComplexity.BitDefinable.ltDecidable`) compiles the
  logic atom by atom; the other
  (`DescriptiveComplexity.LTDecidable.bitDefinable`) is the
  interesting one: a sweep carries a constant number of state bits past each of
  the `log n` positions, so its whole history is a constant number of *bit
  vectors over the positions*, and such a vector **is** an element of the
  universe – the sentence guesses those elements and pins them with the
  transition, determinism making the guess unique. The identification of that
  logic with `FO(≤, +, ×)`, i.e., with `DescriptiveComplexity.AC0Definable`, is
  Immerman's Thm 1.17 and is an **equality here too**
  (`DescriptiveComplexity.ac0Definable_iff_ltDecidable`): **the machine model is
  exactly AC⁰**. One half is `DescriptiveComplexity.LTDecidable.ac0Definable`,
  through `DescriptiveComplexity.powArithDef` – the definability of `i ↦ 2 ^ i`
  (Thm 1.17(2)), proved by guessing two elements, the doubling chain of the
  exponent below its top and that chain's own exponents packed into the fields
  it delimits (`DescriptiveComplexity.powCert_iff`). The other is translated
  formula by formula in `DescriptiveComplexity.LogTime.Translate` and turns on a
  single atom, `DescriptiveComplexity.timesBitDef` – the bit-definability of
  `orank x * orank y = orank z`, which is Thm 1.17(1) whole, built in
  `DescriptiveComplexity.LogTime.BitSum` where the textbook says “exercise”.
  Its floor is the **Bit Sum Lemma** (`DescriptiveComplexity.BitSum.PopAll`):
  counting the ones of a word as long as the tape, by three nested packings
  where the textbook sketches two – running sums co-located in the blocks they
  count (`DescriptiveComplexity.BitSum.SumOk`, one construction instantiated at
  two sizes), based on a guessed **table indexed by the value** of a doubly
  logarithmic word, pinned by clearing one bit at a time
  (`DescriptiveComplexity.BitSum.TableOk`). On top of it, the schoolbook
  columns (`DescriptiveComplexity.BitSum.timesCert_iff`): each column counted
  by the Bit Sum Lemma on a sub-mask of a factor, the columns cut into blocks
  at a gap `g` with `2 ^ g > log n`, the weighted sum of one block certified by
  a **guessed carry chain** – the remainders of the column-by-column addition,
  one field per column, packed into a single element and walked with the
  boundary-set-and-counter device (`DescriptiveComplexity.BitSum.RangeSum`);
  the block sums of each parity then tile one element exactly, and two
  additions reassemble the product. Guessing a chain per block is what breaks
  the iterated-sum barrier: for the whole product the carries would be
  `log n · log log n` bits, one element too few, while a block's are
  `(log log n)²` – and soundness holds for *whatever* is guessed, all the size
  arithmetic being paid in the completeness half and the size threshold
  absorbed by `DescriptiveComplexity.BitDef.of_large`. Neither equality is
  what places the model:
  `DescriptiveComplexity.LTDecidable.mem_LOGSPACE` puts it inside LOGSPACE
  outright, by evaluating the bit logic with a deterministic multi-head automaton
  of `2 * vars + 8` heads whose bit atom is the halving loop
  `DescriptiveComplexity.HeadProgram.bitP`
  (`DescriptiveComplexity.HeadBit`, `DescriptiveComplexity.HeadEvalBit`). The
  naming of positions is what decides this: with the *place-value* naming
  (`DescriptiveComplexity.BitAt`, `DescriptiveComplexity.IsPos`, which is what
  makes a bit first-order in `FO(≤, +, ×)`) every atom would be a regular
  relation of the registers' bit tracks, alternation would be projection, and
  the model would collapse to what a finite automaton reading the size of the
  universe in binary can decide – too weak for AC⁰, which decides for instance
  whether that size is prime. Reading a bit at a *guessed index* is what escapes
  that, and it is what a random-access machine does.

## Polynomial space, by second-order transitive closure

* `DescriptiveComplexity.SecondOrderTransitiveClosure` – **SO(TC)**, the logic
  that captures polynomial space on ordered structures ([Immerman
  1999][immerman1999descriptive], ch. 10): a transitive closure taken not over
  tuples of *elements*, as in `DescriptiveComplexity.TransitiveClosure`, but over
  assignments of a block of *relation* variables. A
  `DescriptiveComplexity.SOTCSpec` bundles the block, a transition sentence over
  two copies of it – the current state and the next – and two endpoint
  sentences; reachability itself is `Relation.ReflTransGen`, so no fixpoint
  syntax, positivity condition or stage machinery is needed, exactly as for
  SO-Horn and SO-Krom. A state is `2^(n^a)` bits remembered along a walk of
  possibly exponentially many first-order steps, which is what PSPACE measures.
  No modes or element tuples ride alongside the state: a relation variable of
  arity `0` is a bit and one of arity `1` holding a singleton is an element
  register, so a block already carries whatever finite control a walk needs.
  Note that no fragment of *plain* second-order logic could play this role –
  SO is PH, so such a fragment would collapse the hierarchy; an iteration
  operator is unavoidable.
* `DescriptiveComplexity.SecondOrderTransitiveClosurePull` – **SO(TC)
  definability is closed under (ordered) FO reductions**
  (`DescriptiveComplexity.SOTCDefinable.of_orderedReduction`). Since a state is an
  assignment, the pullback is entirely the block pullback of
  `DescriptiveComplexity.SecondOrderPull`: the states of the pulled walk are the
  states of the original walk on the interpreted structure
  (`DescriptiveComplexity.SOBlock.pullAssignEquiv`), and each sentence is pulled
  back through the interpretation extended with the order and along the block –
  twice for the transition sentence.
* `DescriptiveComplexity.PSpace` – **the class PSPACE**
  (`DescriptiveComplexity.PSPACE`), a `DescriptiveComplexity.ComplexityClass` by that
  closure, with the complement operator `DescriptiveComplexity.coPSPACE` and the
  hardness discharge `DescriptiveComplexity.PSPACE_hard_of_sotcDefinable`. What is
  immediate is `DescriptiveComplexity.NP_subset_PSPACE`: an existential block is
  the walk that guesses its state and takes no step. Two things are *not* free –
  `PSPACE = coPSPACE`, since the complement of a walk is not a walk, and
  `PH ⊆ PSPACE`, since a `Σₖ` sentence is not a walk either – and both are proved
  downstream, in the two files below.
* `DescriptiveComplexity.SecondOrderTransitiveClosureFree` – **SO(TC) needs no
  order** (`DescriptiveComplexity.sotcDefinable_iff_free`,
  `DescriptiveComplexity.mem_PSPACE_iff_sotcDefinableFree`). Unlike the clausal
  fragments and the reachability logics, this one can *guess* its order, for the
  reason Fagin's theorem can: a state of the walk is an assignment of relation
  variables, so one more binary variable holds a candidate order, the source
  condition checks that it is linear (`DescriptiveComplexity.linearGuard`,
  shared with the order elimination of
  `DescriptiveComplexity.SecondOrderOrdered`), every step freezes it, and the
  three sentences read it in place of the order symbol. The order is then a
  component of the certificate and nothing outside the specification sees it, so
  `DescriptiveComplexity.SOTCDefinableFree` – definability by a
  `DescriptiveComplexity.SOTCSpecFree`, stated on structures carrying **no
  order at all** – defines the same class. A deterministic fragment cannot do
  this, which is why `DescriptiveComplexity.PTIME`,
  `DescriptiveComplexity.NL` and `DescriptiveComplexity.LOGSPACE` keep the
  hypothesis.
* `DescriptiveComplexity.FixedPointPartialSpace` – **FO(≤, PFP) ⊆ PSPACE**
  (`DescriptiveComplexity.PFPDefinable.sotcDefinable`): a partial fixed-point
  iteration *is* a deterministic walk on the assignments of its own block, so
  it translates into an `DescriptiveComplexity.SOTCSpec` verbatim – source the
  empty assignment, step «the next copy is one application of the step
  formulas», target «a stable stage satisfying the output». No divergence
  detection is needed: under the convergence-requiring semantics a diverging
  iteration simply reaches no target state.
* `DescriptiveComplexity.FixedPointParam` – **an element, quantified in front
  of a fixed point** (`DescriptiveComplexity.mem_PTIME_exElement`): if a problem
  over the vocabulary extended by a mark is FO(≤, IFP) definable, so is “some
  element, marked, makes it hold”. A fixed point cannot be restarted once per
  element, so the construction runs all of them at once – every relation
  variable gains the parameter as a further argument, and the atom `old t`
  becomes `t = parameter`. It is the deterministic counterpart of
  `DescriptiveComplexity.SOTCDefinable.exBlock`, which prefixes a *walk* with a
  guessed relation: a walk may guess, a fixed point may not, and one element is
  what it can afford instead.
* `DescriptiveComplexity.FixedPointStepRel` – **membership closure under
  relativized ordered reductions** `≤ʳᶠᵒ[≤]`, which no definability notion of
  the library had needed before
  (`DescriptiveComplexity.IFPDefinable.of_relOrderedReduction`,
  `DescriptiveComplexity.PFPDefinable.of_relOrderedReduction`): the block is
  pulled back onto the definable domain with the step formulas gated by the
  domain formulas of their arguments, and the assignment transfer is a
  *bijection* onto the in-domain assignments – which is what a deterministic
  iteration needs where an existential block would settle for less. Required
  because all the library's hardness travels along relativized reductions, and
  the PSPACE capture below crosses one in the membership direction.
* `DescriptiveComplexity.FixedPointPartialMachine` – **PSPACE ⊆ FO(≤, PFP)**,
  completing the capture theorem **FO(≤, PFP) = PSPACE**
  (`DescriptiveComplexity.pfpDefinable_iff_mem_PSPACE`,
  [Abiteboul–Vianu 1989][abiteboul1989fixpoint]): a partial fixed point
  iterates the PSPACE-complete deterministic machine problem – load the
  initial configuration from the empty assignment, take the unique machine
  step while one exists, stutter on accepting or stuck configurations so that
  a halting run is exactly a converging iteration – and every PSPACE problem
  pulls that definition back along its relativized reduction to the machine
  problem.
* `DescriptiveComplexity.AbiteboulVianuOrdered` – **Abiteboul–Vianu, the
  ordered case**
  (`DescriptiveComplexity.ifpDefinable_eq_pfpDefinable_iff_ptime_eq_pspace`):
  on ordered structures the inflationary and partial fixed-point logics agree
  exactly when `PTIME = PSPACE` – a corollary of the two capture theorems.
* `DescriptiveComplexity.AbiteboulVianu` – **the Abiteboul–Vianu theorem**
  ([Abiteboul–Vianu 1991][abiteboul1991generic]; along the machine-free route
  of [Dawar–Lindell–Weinstein 1995][dawar1995infinitary] and
  [Ebbinghaus–Flum 1995][ebbinghaus1995finite], ch. 7): the inflationary and
  partial fixed-point logics have the same expressive power **on unordered
  finite structures** exactly when `PTIME = PSPACE`
  (`DescriptiveComplexity.ifpDefinableFree_eq_pfpDefinableFree_iff_ptime_eq_pspace`).
  Right to left through the order-relativization transfer and the two
  captures; left to right through the invariant structure: an order-free
  FO(PFP) computation is `≡ᵏ`-invariant, so it runs on `Iᵏ A`, where
  `PTIME = PSPACE` turns it into an ordered inflationary induction, pulled
  back along the quotient map and stratified over the canonical order's own
  induction. Stated for IFP versus PFP, as in the original – Gurevich–Shelah
  is deliberately not involved.
* `DescriptiveComplexity.PSpaceCompl` – **`PSPACE = coPSPACE`**
  (`DescriptiveComplexity.PSPACE_eq_coPSPACE`), the first of those two, proved
  downstream once QSAT is available: every SO(TC) definable problem reduces to
  QSAT (through SUCCINCT-REACH and Savitch's recursive doubling), complementing
  an ordered reduction is free, and the walk that decides QSAT is
  *deterministic* – it computes the value of the formula rather than searching
  for a witness – so reading its answer the other way round decides the
  complement (`DescriptiveComplexity.qsatCompl_sotcDefinable`). That is the
  logical shadow of the machine-theoretic reason: space-bounded computation can
  be made deterministic, and a deterministic decider is complemented by flipping
  its answer.
* `DescriptiveComplexity.PSpaceHierarchy` – **`PH ⊆ PSPACE`**
  (`DescriptiveComplexity.PH_subset_PSPACE`), the other one, by alternating that
  complement with the second closure property of SO(TC): a walk can *guess a
  block into its own state and never touch it again*
  (`DescriptiveComplexity.SOTCDefinable.exBlock`), so `∃R̄` in front of an SO(TC)
  condition is again one. The state of the guessing walk is an assignment of the
  merged block, and its transition sentence adds one universally quantified
  equivalence per relation variable of the guessed block, saying that component
  is unchanged; a whole walk therefore keeps it fixed, which is what makes
  accepting mean “the inner walk accepts under some assignment of it”. Peeling
  the quantifier prefix one block at a time, existential blocks by that closure
  and universal ones by complementing twice around it, gives every `Σₖ` and every
  `Πₖ` level (`DescriptiveComplexity.sigmaP_subset_PSPACE`,
  `DescriptiveComplexity.piP_subset_PSPACE`).
* `DescriptiveComplexity.Problems.Machine.Space` – **the machines of the class,
  membership half**: the same Turing machines that give NP and PTIME their
  bridges, with the step bound simply dropped
  (`DescriptiveComplexity.NTMAcceptSpace`,
  `DescriptiveComplexity.DTMAcceptSpace`). A run may then be arbitrarily long,
  but it never leaves the positions of the instance, so a configuration is an
  assignment of a three-variable block – the tape a binary relation, the state
  and the head unary marks – one step is a first-order condition on two
  consecutive assignments, and acceptance is their transitive closure. That is
  an SO(TC) specification, so both problems are in PSPACE
  (`DescriptiveComplexity.ntmAcceptSpace_mem_PSPACE`,
  `DescriptiveComplexity.dtmAcceptSpace_mem_PSPACE`), hence both reduce to QSAT
  (`DescriptiveComplexity.ntmAcceptSpace_reduces_to_qsat`) – the machine-side
  reading of Savitch's theorem. Hardness is proved once, for the *deterministic*
  problem, by a machine that evaluates a quantified Boolean formula by the
  standard iterative algorithm – the recursion stack being one bit per variable,
  in the variable's own cell – and travels to the nondeterministic problem along
  a reduction that enforces determinism as a first-order promise. So both are
  PSPACE-complete (`DescriptiveComplexity.dtmAcceptSpace_PSPACE_complete`,
  `DescriptiveComplexity.ntmAcceptSpace_PSPACE_complete`), which is this
  framework's `PSPACE = NPSPACE`: nothing simulates a nondeterministic machine
  deterministically, Savitch having already been spent logically in
  `DescriptiveComplexity.Problems.Qsat`.

## The exponential classes, by expansion

* `DescriptiveComplexity.Exponential` – **EXPTIME, NEXPTIME and EXPSPACE**,
  obtained by reading the polynomial-level logics over a universe one
  exponential larger. An `DescriptiveComplexity.ExpExpansion` maps a finite
  ordered structure `A` to a structure whose universe is a *definable set of
  tagged assignments of a second-order block* – `2^(n^a)` points on a universe
  of size `n` – each relation being defined by a first-order sentence over the
  base vocabulary expanded by one copy of the block per argument. This is the
  same construction the library already carries for SUCCINCT-REACH, made into
  data and applied to an arbitrary vocabulary; it is also the standard
  type-lowering translation of higher-order logic into many-sorted first-order
  logic over the power type ([Henkin 1950][henkin1950completeness]), which is
  why a *second*-order fixed point over `A` is an ordinary first-order fixed
  point over the expansion, and why no third-order syntax is introduced.
* `DescriptiveComplexity.Exponential.Pull` – **an interpretation followed by an
  expansion is an expansion**
  (`DescriptiveComplexity.ExpExpansion.pullOrdered`), which is what makes the
  notion closed under (ordered) FO reductions. Everything it needs is already
  in the library: the order of an interpreted universe is definable
  (`DescriptiveComplexity.FOInterpretation.ordExtend`), a block pulls back
  through an interpretation (`DescriptiveComplexity.SOBlock.pull`), and
  replication commutes with that pullback definitionally
  (`DescriptiveComplexity.SOBlock.homAssign_replicatePullHom`) – so the
  defining sentences of the composite are the pulled ones read through a
  renaming of relation variables and nothing more.
* `DescriptiveComplexity.Exponential.Class` – the operator
  `DescriptiveComplexity.ComplexityClass.exp`, applied to an **abstract**
  class. That abstraction is the whole design: the succinctness upgrade
  ([Galperin–Wigderson 1983][galperin1983succinct];
  [Papadimitriou–Yannakakis 1986][papadimitriou1986note]; in general form
  [Veith 1998][veith1998succinct]) is proved once, as
  `DescriptiveComplexity.ComplexityClass.exp_compl` and
  `DescriptiveComplexity.ComplexityClass.exp_mono`, and every exponential-level
  statement is read off from its polynomial-level counterpart.
* `DescriptiveComplexity.Exponential.Classes` – the three classes.
  `EXPTIME` is *defined* as SO(≤, LFP) and `EXPSPACE` as SO(≤, PFP)
  (`DescriptiveComplexity.SOLFPDefinable`,
  `DescriptiveComplexity.SOPFPDefinable`), and each equals the exponential of
  its polynomial counterpart by theorem
  (`DescriptiveComplexity.EXPTIME_eq_PTIME_exp`,
  `DescriptiveComplexity.EXPSPACE_eq_PSPACE_exp`) – these are the library's own
  capture theorems FO(≤, LFP) = PTIME and FO(≤, PFP) = PSPACE, read on the
  expanded universe. Naming the classes after these logics follows
  [Abiteboul–Vardi–Vianu 1997][abiteboul1997fixpoint], cited for the *names*
  only: that work is stated in the relational, order-free setting, and here the
  logics are definitions, so no capture theorem is claimed. `NEXPTIME` is
  defined as `NP.exp`; its literature characterization is existential
  *third*-order logic ([Leivant 1989][leivant1989descriptive];
  [Hella–Turull-Torres 2006][hella2006higher]) and the library does not state
  that equivalence, having no third-order syntax – an honest and narrow gap,
  since NEXPTIME still gets its logical reading, guess a relation over the
  expanded universe and check a first-order condition there. It gets a second
  one, in a first-order syntax, from
  `DescriptiveComplexity.mem_NEXPTIME_iff_sigmaSONewExpDefinable`: `∃SO[new,
  exp]`, existential second-order logic that may invent exponentially many new
  values.
* `DescriptiveComplexity.Exponential.Inclusions` – **`EXPTIME = coEXPTIME`**
  and **`EXPSPACE = coEXPSPACE`**, inherited from
  `DescriptiveComplexity.piP_zero_eq` (Grädel's capture theorem at level 0) and
  `DescriptiveComplexity.PSPACE_eq_coPSPACE` (Savitch) through `exp_compl`.
  Read on the definitions they say that SO(LFP) and SO(PFP) are closed under
  complement. Nothing of those two developments is spent twice; no claim is
  made for NEXPTIME. The inclusions `PSPACE ⊆ EXPTIME ⊆ NEXPTIME ⊆ EXPSPACE`
  follow, all but the first by `exp_mono` on a polynomial-level inclusion.
* `DescriptiveComplexity.Exponential.Reach` – the one inclusion with content,
  `DescriptiveComplexity.PSPACE_subset_EXPTIME`: an
  `DescriptiveComplexity.SOTCSpec` *is* the graph REACH reads on the expansion
  whose points are its states, the two definitions being the same sentence up
  to the name of the universe. Since REACH is in every class from NL up, this
  gives `PSPACE ⊆ NL.exp` as well, and `NL.exp ⊆ EXPTIME` comes back by
  monotonicity. On the definitions the inclusion is **SO(TC) ⊆ SO(LFP)**, the
  second-order shadow of `NL ⊆ PTIME`.
* `DescriptiveComplexity.Exponential.Game` – the same construction one operator
  up, and the way into EXPTIME that needs no succinctness argument. A
  `DescriptiveComplexity.SOGameSpec` is four first-order sentences over a
  second-order block – which assignments the universal player owns, which win
  outright, which start the game, which moves are legal, the move sentence
  seeing two copies as an `DescriptiveComplexity.SOTCSpec`'s transition does –
  and it *is* the AND/OR graph `DescriptiveComplexity.GAME` reads on the
  expansion whose points are its states
  (`DescriptiveComplexity.SOGameSpec.gameWon_toExp_iff`). Since GAME is in
  PTIME, `DescriptiveComplexity.SOGameDefinable.mem_EXPTIME` follows: **SO-GAME
  ⊆ SO(LFP)**, the second-order shadow of `GAME ∈ PTIME`, exactly as the
  previous entry is the shadow of `REACH ∈ PTIME`. It is what an alternating
  space-bounded machine consumes, its configurations being the assignments of a
  block with one variable for the state, one for the head and one for the tape
  (`DescriptiveComplexity.atmAcceptSpace_soGameDefinable`).
* `DescriptiveComplexity.Exponential.GameExp` – the converse, and with it
  **`EXPTIME = SO-GAME`** (`DescriptiveComplexity.exptime_eq_soGame`): *the
  deterministic exponential class is second-order alternating reachability*.
  This is Chandra–Kozen–Stockmeyer ([Chandra–Kozen–Stockmeyer
  1981][chandra1981alternation]) with the machine removed. A problem of
  `SO(≤, LFP)` is a `PTIME` property of an expansion
  (`DescriptiveComplexity.solfpDefinable_iff_expDefinable`), hence `GameWon` of
  the AND/OR graph an interpretation draws *on the expanded universe*
  (`DescriptiveComplexity.game_hard_ordered`); its four defining relations are
  first-order there, so by the translation lemma they are alternating block
  prefixes over the base – and a prefix is a sequence of **moves**, which is
  precisely what the obstruction of `Exponential.Translate` does not forbid.
  `DescriptiveComplexity.ExpExpansion.graphGame` plays that graph, in six
  phases: the four node phases (`main`, `exStep`, `allCert`, `allStep`) and the
  prefix phases that decide the six questions
  (`DescriptiveComplexity.Sub`) about one or two nodes. Two conventions are what
  makes the game match the logic: a leaf whose kernel fails is existential and
  moveless, so an unprovable claim loses; and `allCert` certifies a successor
  *before* the universal player chooses one, since
  `DescriptiveComplexity.WinsOn.all` makes a stuck universal node lose.
* `DescriptiveComplexity.Exponential.Translate` – **the translation lemma**
  (`DescriptiveComplexity.ExpExpansion.exists_translate`): a first-order
  sentence *over an expansion* is a second-order sentence over the base, since
  a quantifier ranging over the points of the expanded universe ranges over
  block assignments. This is the type-lowering reading of [Henkin
  1950][henkin1950completeness] made into a theorem, and the honest statement
  of the obstruction that keeps an interpretation from being composed *after*
  an expansion. A quantified point is a block extended by tag bits, guarded to
  satisfy its tag's domain sentence; each quantifier peels into two blocks, one
  `∃` and one `∀`, of which one is real and the other vacuous, so that the
  prefix alternates strictly; and the induction runs on the
  `FirstOrder.Language.BoundedFormula.IsPrenex` proof, `∃` being encoded as
  `∼(∼φ).all` and so unreachable by a structural recursion.
* `DescriptiveComplexity.Exponential.Increment` – the **successor of an
  assignment**, as a first-order sentence over the base and two copies of the
  block: an assignment is a binary number, so the successor is the increment.
  The subtlety it settles is that `DescriptiveComplexity.SOBlock.atomSet` reads
  an assignment as a set of *padded* atoms, whose image is only the
  padding-invariant sets, so the increment has to be taken at the honest atoms
  `Σ i, Fin (B.arity i) → A` and matched to the padded order through least
  representatives. With
  `DescriptiveComplexity.ExpExpansion.trivialize` – which trades an expansion's
  domain sentence for a mark, carrying an FO(TC) walk along
  (`DescriptiveComplexity.ExpExpansion.accepts_relSpec`), so that a point is
  *every* tagged assignment – these are the order primitives a machine needs to
  walk an expanded universe.
* `DescriptiveComplexity.Exponential.PSpaceOn` – its payoff,
  `DescriptiveComplexity.ExpExpansion.mem_PSPACE_of_fo_on_expansion`: **every
  first-order property of an exponential expansion is in `PH`, hence in
  `PSPACE`**. This is one bound on the operator *from above*; most of what is
  proved about it validates it from below, `PSPACE ⊆ NL.exp ⊆ EXPTIME`.
* `DescriptiveComplexity.Exponential.Simulate` – **a machine that walks an
  expanded universe is a walk over the base**
  (`DescriptiveComplexity.ExpExpansion.autoSpec`,
  `DescriptiveComplexity.ExpExpansion.accepts_autoSpec`). A configuration of a
  two-way `k`-head automaton over an expansion is a control state and `k`
  points, i.e., one assignment of the block
  `(repMerged X.pointBlock k).withTag M.State` – a state of an
  `DescriptiveComplexity.SOTCSpec`. The automaton's tests are quantifier-free
  *by fiat* (`DescriptiveComplexity.HeadAutomaton.test_qf`), so
  `DescriptiveComplexity.ExpExpansion.translQF` translates them as they stand
  and no quantifier over the expanded universe is ever evaluated; its moves are
  the order primitives of `Exponential.Increment`, read at a
  `DescriptiveComplexity.ExpExpansion.PtSlot` – one interface for “a point sits
  here inside that block”, used both for one configuration and for the two a
  transition sentence compares. The correctness is a one-step bisimulation, the
  one hypothesis being that every tagged assignment is a point, which is what
  `DescriptiveComplexity.ExpExpansion.trivialize` arranges.
* `DescriptiveComplexity.Exponential.Gate` – **`PSPACE = NL.exp`**
  (`DescriptiveComplexity.PSPACE_eq_NL_exp`): polynomial space *is*
  nondeterministic logarithmic space read one exponential up. Both inclusions
  are theorems, so the exponential operator is pinned at the one level where
  this library independently knows the answer, and not merely bounded. The
  converse half chains three constructions – carry the walk to the trivialized
  expansion, compile it into an automaton
  (`DescriptiveComplexity.tcDefinable_iff_automaton`), simulate the automaton.
  `LOGSPACE.exp ⊆ PSPACE` follows by monotonicity; the reverse inclusion is not
  claimed, REACH not being known here to be in
  `DescriptiveComplexity.LOGSPACE`.
* `DescriptiveComplexity.Exponential.Free`, `.FreeCopy`, `.FreeSpace`,
  `.FreeTime` – **the exponential classes need no order**
  (`DescriptiveComplexity.mem_EXPTIME_iff_solfpDefinableFree`,
  `DescriptiveComplexity.mem_EXPSPACE_iff_sopfpDefinableFree`): the expansion's
  own sentences can be written over the bare vocabulary, so that the
  equivalence is asked of structures carrying no order at all, which is the
  setting of [Abiteboul–Vardi–Vianu 1997][abiteboul1997fixpoint]. The order is
  *guessed* into the block, exactly as
  `DescriptiveComplexity.sotcDefinable_iff_free` guesses it into the state of a
  walk – but the price is different: the expanded universe becomes the disjoint
  union, over the linear orders of the instance, of copies of the intended one,
  and the inner problem must be replaced by “**some copy answers yes**”, which
  is correct precisely because the problem is order-invariant. How that
  existential is paid for is what separates the two classes. `PSPACE` **guesses
  the copy** as a relation and freezes it in the state of a walk
  (`DescriptiveComplexity.ExpExpansion.someCls`, on
  `DescriptiveComplexity.SOTCDefinable.exBlock`, with the first-order guard that
  it *is* a copy conjoined by
  `DescriptiveComplexity.SOTCDefinable.and_sentence`). `PTIME` cannot guess, so
  it **names the copy by one of its points**
  (`DescriptiveComplexity.ExpExpansion.somePtCls`) and quantifies that point
  away by carrying it through every relation variable of the induction
  (`DescriptiveComplexity.mem_PTIME_exElement`). Both then read the problem
  inside the copy by a relativized ordered reduction. A nullary symbol has no
  copy of the block to read the guessed order from, so its content moves to a
  **unary shift** whose argument names the copy – which is what lets the
  construction carry no hypothesis on the arities.
* `DescriptiveComplexity.Problems.Wide` – the **wide machine**, the catalog
  side of the same construction and the complete problem NEXPTIME and EXPSPACE
  have. Its control – transitions, states, symbols – is an ordinary
  part of the instance, while its tape is addressed by the **subsets** of the
  instance, so an instance of size `n` describes a machine with `2^n` cells and
  `2^n` steps and the two resource variants land one exponential above
  `DescriptiveComplexity.NTMAccept` and
  `DescriptiveComplexity.NTMAcceptSpace`
  (`DescriptiveComplexity.wideAccept_mem_NEXPTIME`,
  `DescriptiveComplexity.wideAcceptSpace_mem_EXPSPACE`). Nothing is said about
  resources: the machine's universe *is* the universe of an exponential
  expansion whose expanded vocabulary is `FirstOrder.Language.truthTable` – two
  tags, one for the addresses and one, cut out by a singleton domain sentence,
  for the elements – so the memberships are `ExpDefinable` applied to the
  polynomial-level machine problems, an expansion *after* a problem and not the
  composition that does not exist. Why this and not more alternation:
  with polynomially many cells an ordinary machine problem tops out at PSPACE
  and an alternating one at EXPTIME whatever the play length, so the
  exponentially large index set has to appear in the target problem's own
  semantics. The order on addresses is the binary-number order induced by the
  instance's own order, since a decision problem may not read the ambient one,
  and the promises that order carries reduce to three first-order conditions
  about the instance (`DescriptiveComplexity.wideData_wellFormed_iff`).
  Hardness **is** proved for the space variant:
  `DescriptiveComplexity.dwideAcceptSpace_EXPSPACE_complete` and
  `DescriptiveComplexity.wideAcceptSpace_EXPSPACE_complete`. The program is a
  roaming machine with a register file, iterating a partial fixed point over the
  expansion until it stabilizes – no clock, and a diverging fixed point diverges,
  which is a correct *no*. Three things make it fit in a first-order
  interpretation. Every rule of the emitted machine is written down by **one
  formula for every instance**
  (`DescriptiveComplexity.Draw.Data.uRulesDefinable_progOf`), which is what an
  interpretation needs and what the guard interface
  (`DescriptiveComplexity.Draw.UGDefinable`) is shaped for. The eleven relations
  are read off those (`DescriptiveComplexity.Draw.Data.reads_progFrom`), the
  input channel's mark being a register file whose two extremes are tag decisions
  rather than quantifiers. And the base is not the instance but a **doubled**
  universe (`DescriptiveComplexity.Draw.dblInterp`), which is never a singleton –
  a track is an element, so the machine needs two of them, and a reduction must
  be correct at one-element structures too. The price of the doubling is paid on
  the expansion's side, by relativizing it to the marked half
  (`DescriptiveComplexity.Draw.relExp`,
  `DescriptiveComplexity.Draw.relExpMapEquiv`), and the doubling being a plain
  one-dimensional interpretation the composite keeps the dimension and only
  multiplies the tags by `Bool ^ dd`. Hardness for the nondeterministic variant
  is the deterministic one carried along
  `DescriptiveComplexity.dwideAcceptSpace_fo_reduction_wideAcceptSpace`, which is
  the library's standing rule that the deterministic side is the one to prove.

  **Hardness for NEXPTIME is proved too**
  (`DescriptiveComplexity.wideRegAccept_NEXPTIME_complete`), at the same drawing
  read one resource across: `DescriptiveComplexity.WideRegAccept` is acceptance
  by a wide machine **within its clock**, `2 ^ |Univ|` steps, its tape handed to
  it by the input channel rather than laid by a sweep of its own. That last
  point is what the time bound forces: a clocked machine cannot afford to write
  its own register file, and no wide machine can lay one anyway – laying it
  needs an injective map from the tuple coordinates into the control
  (`DescriptiveComplexity.Draw.not_injective_ctl_name`), which the control has
  no room for. So the file arrives as a *register channel*, one cell per element
  the program marks, and the program is the same clocked one with its
  file-laying sweep replaced by a sweep that lays nothing
  (`DescriptiveComplexity.Draw.Data.nexProgHanded`). Its run is proved both
  ways: a guess making the kernel true is run into the accepting phase on the
  clock, and an accepting run is *read backwards* – the tape of any reachable
  configuration is recognized as the machine's own tape state
  (`DescriptiveComplexity.Draw.Data.exists_entry_state`), the assignment the
  guess left is read off its stage tracks
  (`DescriptiveComplexity.Draw.assignOfTrack`), and the machine is deterministic
  after the guess, so a false verdict cannot stand beside an accepting run. The
  clock's arithmetic comes down to one inequality between the drawing's rule
  names and a constant of the kernel, and a reduction meets it by giving its
  program that many rules that never fire
  (`DescriptiveComplexity.Draw.Data.nexProgHandedPad`) – junk names change no
  run, no separation and no constant, and every layer of the proof is stated at
  whatever program provides the record
  `DescriptiveComplexity.Draw.Data.NexEmitted`. The kernel is padded too, each
  guessed variable gaining an argument
  (`DescriptiveComplexity.NexKernel.withArg`), because a variable of arity zero
  would have the empty address for its entry – the marker's own cell.

* `DescriptiveComplexity.Problems.Tiling` and
  `DescriptiveComplexity.Problems.Wide.Tiling` – the **tiling** ([Fürer
  1983][furer1983domino]), the same construction with the machine replaced by a
  drawing. A tile system is a set of
  tiles with a horizontal and a vertical compatibility, a description of the
  bottom row and an accepting mark, and the question is whether the square whose
  sides are the *positions* can be tiled. Read on the instance itself that is an
  `n × n` square and the problem is in NP
  (`DescriptiveComplexity.tiling_mem_NP`, a `Σ₁` definition guessing the tiling
  as one ternary relation); read over the address expansion the same definition
  asks about a `2ⁿ × 2ⁿ` square and is NEXPTIME-complete
  (`DescriptiveComplexity.wideTiling_NEXPTIME_complete`). The point of the
  problem is that its conditions are *local* in two dimensions – no head, no
  clock, no mirror – so it is a cheap complete problem of a class whose
  other one is a machine. Its bottom row is described at the **cells of a
  file**, with a base tile where the description is silent and a start tile at
  the corner, which is the same device as the register channel's input and for
  the same reason: the hardness is the clocked machine drawn as a table
  (`DescriptiveComplexity.Problems.Wide.TilingHard`), a row per configuration
  and a column per address, so the two tapes have to be described the same way.
  A tile carries the transition its head fires and an **arrival** is a tile of
  its own – the handshake that keeps a row to one head with rules seeing two
  cells at most – and the two **edge columns** carry marks of their own
  (`ledge`, `redge`, the classical border colors): an arrival at the leftmost
  column is sent by no neighbor, so without them a head would appear there out
  of nowhere and a no-instance would be tileable.

* `DescriptiveComplexity.CORRIDOR` and `DescriptiveComplexity.WideCorridor` –
  the same tile system asked the **other** question: tiling the corridor of that
  width and unbounded height. A corridor *is* a walk whose states are its rows,
  so its membership is a transcription into
  `DescriptiveComplexity.SOTCSpec` (`DescriptiveComplexity.corridor_mem_PSPACE`)
  and, read over the address expansion, it is EXPSPACE-complete
  (`DescriptiveComplexity.wideCorridor_EXPSPACE_complete`). Its hardness is the
  square's drawing with the clock taken out – the rows are the configurations of
  a machine bounded in *space* – and the only thing that changes is the bottom
  row, the two machines describing their tapes differently: that row is
  therefore a parameter of both the drawing
  (`DescriptiveComplexity.TilingHard.tileStrOf`) and the interpretation that
  writes it down.
* `DescriptiveComplexity.EPR` – **satisfiability of an `∃*∀*` sentence**, the
  Bernays–Schönfinkel–Ramsey class ([Lewis 1980][lewis1980complexity]). The
  instance is the sentence itself, flat: the existential variables are marked,
  the matrix is a set of clauses of literals over relation symbols of the
  instance's own making, and there is no parse tree and no order – a prenex form
  with a quantifier-free matrix needs neither. Satisfiability is defined on the
  encoding, as for `DescriptiveComplexity.FINSAT`, a model being a universe with
  a *local* interpretation of the symbols and a witness for the existential
  variables. It is in NEXPTIME (`DescriptiveComplexity.epr_mem_NEXPTIME`) by the
  two halves of the classical argument: the **small-model property**
  (`DescriptiveComplexity.Epr.selfModel_of_eprSatOn` – collapse the model onto
  the instance by sending each existential variable to its witness), and one
  `Σ₁` sentence read over an expansion whose points are the *relations* on the
  instance (`DescriptiveComplexity.Epr.eprExp`), an assignment of the universal
  variables being one of those points. Its hardness is not formalized.

* `DescriptiveComplexity.Exponential.AddrExp` – the **address expansion**, written once for
  an arbitrary relational vocabulary with a designated order symbol: the block is
  one unary relation variable, so an assignment *is* a subset of the instance and
  the expanded universe is its power set; two tags keep the base universe visible
  inside it; and five sentences – a mark, a binary attribute, being a singleton,
  the binary-number order on addresses, and a relation read at the cells of a
  file – are everything a problem drawn on it has to say. Both the wide machine
  and the wide tiling are `DescriptiveComplexity.AddrExp.addrExp` at their own
  vocabulary, and the embedding of the problem's universe into the expansion is
  proved there once.

## Value invention, towards the recursively enumerable

* `DescriptiveComplexity.SecondOrderNew` – `∃SO[new]`, existential second-order
  logic whose relation variables range over the universe *extended by finitely
  many invented values*, in the style of the object-creating query languages of
  ([Abiteboul–Hull–Vianu 1995][abiteboul1995foundations], ch. 18). Every other
  logic here bounds its certificate by the instance – a `Σ₁` sentence guesses
  relations over `A`, so the search space is exponential in `|A|` and the class
  sits inside NP. Value invention removes that bound and nothing else: the
  certificate is a finite extension `A ⊕ Fin m` with `m` unbounded, together
  with relations over it, checked by a fixed first-order kernel over the base
  vocabulary plus one predicate `old` marking the original elements. A witness
  is still finite and the kernel still decidable on it, so definability in this
  logic is a machine-model-free reading of *recursive enumerability*.
  `DescriptiveComplexity.SigmaSODefinable.toNew` is `Σ₁ ⊆ ∃SO[new]`, by
  inventing nothing.
* `DescriptiveComplexity.SecondOrderNewBdd` – **value invention, bounded**:
  `DescriptiveComplexity.SigmaSONewBddDefinable` is the same logic with the
  number of invented values held to `Nat.card (Fin d → A)`, as many as the
  instance has `d`-tuples. The point of the parameter is that the bound hands
  the search space back to the instance, so the family reads *invent nothing*
  (`Σ₁`), *invent polynomially many*, *invent exponentially many* and *invent
  unboundedly many* (RE) as one definition. Note that the notions are not
  weakenings of one another – a definability statement is an equivalence, so
  moving the bound costs the sentence a re-guarding, not merely a relaxation;
  `DescriptiveComplexity.SigmaSODefinable.toNewBdd` is the inclusion `Σ₁ ⊆
  ∃SO[new, d]`, again by inventing nothing.
* `DescriptiveComplexity.SecondOrderNewBddPull` – the converse, and with it
  **`∃SO[new, d] = NP`**
  (`DescriptiveComplexity.sigmaSONewBddDefinable_iff_sigmaSODefinable`). A
  bounded extension is the universe of a *relativized* interpretation of the
  instance: two tags and dimension `d`, an original element on the diagonal and
  an invented value wherever a **guessed** `d`-ary relation puts it. Their number
  is then at most the number of `d`-tuples whatever the guess, and reaches every
  value the bound allows for a suitable one, so the `∃ m` of the definition
  becomes the block's `∃ N`. This is what the bound is for: an interpretation
  cannot invent, so the values have to come from the instance.
* `DescriptiveComplexity.SecondOrderNewExp` – the expansion a bounded invention
  lives in, and a concrete
  `DescriptiveComplexity.ExpExpansion`: two tags over a block of one `d`-ary and
  one unary variable, an *original* point naming one element and inventing
  nothing, a *new* point naming none. Its universe is the instance's elements
  together with its `d`-ary relations
  (`DescriptiveComplexity.powPointEquiv`), so it holds `n + 2 ^ nᵈ` points –
  enough for any extension `DescriptiveComplexity.SigmaSONewExpDefinable`
  allows – its block is `c` variables of arity `d`, so its new points number
  `2 ^ (c · nᵈ)`, two constants and not one because at a one-element instance
  `nᵈ` is `1` whatever `d` is. Its vocabulary is
  `DescriptiveComplexity.newLang L`, so what the
  expanded structure is, is the extended structure with every invented value
  present: `DescriptiveComplexity.powExtEquiv` is that isomorphism, carried by
  `DescriptiveComplexity.extOn`, the extended structure over an arbitrary set of
  invented values (`DescriptiveComplexity.extStructure` being its `Fin m` case).
  A sentence that wants fewer values marks the ones it uses, which is a guess
  and so stays inside `Σ₁`, and `DescriptiveComplexity.usedSubEquiv` says what
  the marking buys: the substructure on the original elements together with the
  marked values *is* the extension by those values alone. What comes out is
  `DescriptiveComplexity.SigmaSONewExpDefinable.toExpDefinable`, **`∃SO[new,
  exp c d] ⊆ NEXPTIME`**: a definition that invents at most as many values as
  the instance has tuples of `c` relations of arity `d` is a `Σ₁` definition
  over the expansion, the `∃ m` of the bound becoming the guess of a unary
  marker.
* `DescriptiveComplexity.SecondOrderNewCount` – **surjectivity from a flip**.
  A sentence can say that a guessed family of sets contains the empty one, is
  closed under flipping a single element, and is injectively indexed; it cannot
  say that the family is *onto*, quantifying over all sets being second order.
  `DescriptiveComplexity.eq_of_flipClosed` buys that anyway, in Lean rather than
  in the logic: a flip-closed family containing the empty set is everything, so
  an injective guess into it is a bijection
  (`DescriptiveComplexity.bijective_of_flipClosedP`). This is where the bound of
  an exponentially-bounded invention is spent.
* `DescriptiveComplexity.SecondOrderNewMeans` – **what the invented values
  mean**. To read a problem over an exponential expansion as one with value
  invention, the invented values have to *be* the expansion's points, and a
  point is a relation over the instance; so the sentence guesses a *meaning
  relation* with one more argument, `M v x⃗` saying that `v` names a relation
  holding of `x⃗`. Three of its four guards are ordinary first-order statements –
  the relation is shaped (invented value to original elements), injective, and
  the empty relation is named – and the fourth,
  `DescriptiveComplexity.meanFlip`, is what makes the guess *onto*: every named
  relation with one tuple flipped is named too.
  `DescriptiveComplexity.bijective_meanAt_of_guard` cashes them, through the
  counting of `DescriptiveComplexity.SecondOrderNewCount`, into a bijection
  between the invented values and the relations of the instance.
* `DescriptiveComplexity.SecondOrderNewMeansB` – the same for a whole **block**,
  which is what a point of an expansion actually is: one meaning relation per
  variable, of that variable's arity plus one, with the four guards taken
  variable by variable and the flip leaving the other variables alone. An
  assignment of a block is a set of `Σ i, Fin (B.arity i) → A` – a tuple tagged
  by the variable it belongs to – so flips of that one sigma type are exactly
  flips of one tuple of one variable, and
  `DescriptiveComplexity.bijective_meanAtB_of_guard` reads the guards as a
  bijection between the invented values and *all* assignments of the block. A
  value carries its **tag** the same way, with no machinery of its own: add one
  nullary variable per tag to the block, and the meaning relation of a nullary
  variable is unary, `M v`, read as “the value `v` carries this tag”
  (`DescriptiveComplexity.consTagAssignEquiv`).
* `DescriptiveComplexity.ParamFormula` – **vocabulary maps with parameters**.
  An `FirstOrder.Language.LHom` keeps a symbol's arity, so it cannot say “read
  this symbol at a value the formula holds in a variable” – which is what a
  translation through the meaning relations has to do, a meaning being one
  relation of arity one more indexed by the value it belongs to. A
  `DescriptiveComplexity.ParamHom` gives each source symbol a number of
  parameter variables and a target symbol of that much larger arity, and
  `DescriptiveComplexity.ParamHom.realize_onSentenceF` reads the image in the
  target structure as the source read in the structure the parameters' values
  induce. Symbols with no parameter are the ordinary renaming, so one map can
  carry the base vocabulary through untouched while the block symbols pick up
  an index. The parameters are values the *marked part* of the target need not
  contain, so `DescriptiveComplexity.relativizeTo` cannot be applied on its own
  – its correctness moves the whole formula into a substructure, where an atom
  holding a parameter has no reading at all;
  `DescriptiveComplexity.ParamHom.realize_relOnSentenceF` is the two steps
  taken together, the quantifiers guarded by the marker and the symbols still
  mentioning the parameters.
* `DescriptiveComplexity.SubstFormula` – **interpreting a vocabulary by
  formulas on a definable part**. An `DescriptiveComplexity.FOInterpretation`
  builds its universe out of tagged `d`-tuples, which a translation reading one
  element per point pays for without using;
  `DescriptiveComplexity.FormulaSubst` gives one formula per relation symbol
  instead, and `DescriptiveComplexity.FormulaSubst.substTo` substitutes them
  while guarding every quantifier by a domain formula
  (`DescriptiveComplexity.FormulaSubst.realize_substTo`). The definable part is
  an arbitrary type with an injection into the target whose range the domain
  formula defines, not a subtype, so a caller can take it to be the object it
  already has – the universe of an expansion, say.
* `DescriptiveComplexity.SecondOrderNewRead` – **reading an expansion's
  defining sentences through the meanings**. A sentence defining a relation of
  an expanded vocabulary is written over the ordered base vocabulary expanded by
  one copy of the block per argument; value invention holds those arguments as
  invented values of one extended universe. So the sentence is read with its
  base symbols passing through but among the original elements only, its order
  symbol at a *guessed* order, and the block symbol of copy `i` at the meaning
  relation of its variable, applied to the value copy `i` holds
  (`DescriptiveComplexity.readHom`, a `DescriptiveComplexity.ParamHom`).
  `DescriptiveComplexity.realize_readHom` is what that is worth: the structure
  the map induces on the original elements *is* the base structure expanded by
  the copies of the block, interpreted by the assignments the values mean. The
  target vocabulary stays abstract – a `DescriptiveComplexity.ReadSyms` names
  only the symbols used – so the assembly is free to place them.
* `DescriptiveComplexity.SecondOrderNewPoint` – **which invented values are
  points**, and what the expanded relations say of them. An invented value
  carries an assignment (through the meanings) and a tag (through the nullary
  variables); it is a *point* when it carries exactly one tag and its assignment
  satisfies that tag's domain sentence, which is
  `DescriptiveComplexity.isPointF`. `DescriptiveComplexity.pointRelF` is the
  atom of the expanded vocabulary: one disjunct per tuple of tags, guarded by
  the tag symbols of the values, whose body is the defining sentence at that
  tuple read through the meanings. Everywhere else in the library a tag is
  chosen when the formula is built; here they are guessed, so the formula
  carries a disjunct for each of the finitely many tuples.
* `DescriptiveComplexity.SecondOrderNewExpPull` – **the block a problem over an
  expansion is guessed in**. Everything the rewritten sentence guesses goes into
  one second-order block: the order on the original elements (so the block is a
  `DescriptiveComplexity.SOBlock.withOrder`, guarded by
  `DescriptiveComplexity.extLinearGuard`), the meanings of the expansion's block
  and of the tags, and the source problem's own `Σ₁` block, whose variables
  range over the points and so are guessed over the extended universe.
  `DescriptiveComplexity.pullPointOn` reads an assignment of that block as the
  data the translations ask for, and `DescriptiveComplexity.realize_pullKernel`
  is the kernel: the source problem's first-order kernel, with
  `DescriptiveComplexity.pointRelF` for the atoms of the expanded vocabulary and
  “is a point” as the domain formula, holds in the extended universe exactly
  when it holds over the expansion.
* `DescriptiveComplexity.SecondOrderNewExpBuild` – **the guess the forward
  direction makes**: one invented value per assignment of the tagged block, the
  meaning variables saying which tuples belong to it, the order variable the
  instance's order, and the source problem's variables the certificate read at
  the values naming the points. Every guard is checked against it, and
  `DescriptiveComplexity.card_taggedAssign_le` counts what it invents.
* `DescriptiveComplexity.SecondOrderNewExpConv` – **`∃SO[new, exp] = NEXPTIME`**
  (`DescriptiveComplexity.mem_NEXPTIME_iff_sigmaSONewExpDefinable`). The two
  constants are the expansion's – how many variables its block has once one
  nullary variable per tag is added, and how wide they are – so no single pair
  serves every problem and they are quantified.
* `DescriptiveComplexity.SecondOrderNewExpInvent` – **value invention absorbs
  an exponential expansion** (`DescriptiveComplexity.RE_exp_subset_RE`): a
  problem recursively enumerable over an expansion is recursively enumerable.
  The invented values are of two kinds, told apart by a guessed unary relation:
  the names of the points, constrained by the guards of the bounded translation
  read among the original elements and the names, and the values the source
  definition invents over the expansion. A class contained in RE therefore
  stays in RE one exponential up.
* `DescriptiveComplexity.Relativize` – relativization of a formula to a unary
  predicate (`DescriptiveComplexity.relativizeTo`), with its correctness against
  the substructure the predicate defines. Its instance here is
  `DescriptiveComplexity.relOld`: a formula about the instance, read in the
  extended universe with its quantifiers restricted to the original elements,
  says what it says in the instance.
* `DescriptiveComplexity.SecondOrderNewPull` – **`∃SO[new]` definability is
  closed under FO reductions** (`DescriptiveComplexity.SigmaSONewDefinable.of_foReduction`).
  The construction is the one value invention makes cheap: with the *same*
  number of invented values, the target's extended universe `I.Map A ⊕ Fin m` is
  **definable inside** the source's `A ⊕ Fin m` – an interpreted point is a tag
  with `dim` original coordinates, an invented value is itself – so it is the
  universe of a relativized interpretation with tags `Tag ⊕ Unit` and dimension
  `dim + 1`, and the kernel is pulled back through it by the guarded pullback of
  `DescriptiveComplexity.RelComposition`. The spare coordinate is pinned to a
  guessed canonical element, which is what makes the construction survive
  `dim = 0`.
* `DescriptiveComplexity.SecondOrderNewOrdered` – the same closure under
  *ordered* FO reductions: the order is re-quantified inside the block, guarded
  by `DescriptiveComplexity.extLinearGuard`, which must be **relativized** –
  the order symbol of an extended structure relates original elements only, so
  an unrelativized linear-order guard would be unsatisfiable as soon as
  something is invented.
* `DescriptiveComplexity.RecursivelyEnumerable` – **the class RE**
  (`DescriptiveComplexity.RE`), a `DescriptiveComplexity.ComplexityClass` by
  those two closures, with `NP ⊆ RE` (`DescriptiveComplexity.NP_subset_RE`) and
  the complement operator `DescriptiveComplexity.coRE`. `∃SO[new]` has no dual
  reading, so nothing in that file relates RE and co-RE; the separation
  `DescriptiveComplexity.RE_ne_coRE` is proved where the class meets Mathlib's
  computability layer, in
  `DescriptiveComplexity.Computability.CodeHaltComplete`. Finite
  satisfiability is complete for it, by Trakhtenbrot's theorem
  (`DescriptiveComplexity.Problems.FinSat`), as are Post's correspondence
  problem (`DescriptiveComplexity.pcp_RE_complete`) and Hilbert's tenth problem
  (`DescriptiveComplexity.hilbert10_RE_complete`).
* `DescriptiveComplexity.Decidable` – **the decidable problems**
  (`DescriptiveComplexity.R`), the intersection of RE and co-RE: a problem and
  its complement both definable in `∃SO[new]`. It is closed under complement
  (`DescriptiveComplexity.R_eq_coR`), and **it contains the classes of the
  hierarchy**: polynomial space is nondeterministic logarithmic space over an
  expansion and exponential space is polynomial space over one, so
  `DescriptiveComplexity.RE_exp_subset_RE` gives
  `DescriptiveComplexity.EXPSPACE_subset_RE`, closure of EXPSPACE under
  complement gives `DescriptiveComplexity.EXPSPACE_subset_R`, and the
  inclusions already proved give the rest, from
  `DescriptiveComplexity.NEXPTIME_subset_R` and
  `DescriptiveComplexity.PSPACE_subset_R` down to
  `DescriptiveComplexity.LOGSPACE_subset_R`, and the classes defined by
  counting with them (`DescriptiveComplexity.PP_subset_R`). That R is decidability in
  Mathlib's sense is `DescriptiveComplexity.mem_R_iff_computablePred`.

## Counting problems, and the class `#P`

Everything above measures *decision* problems. A **counting problem**
(`DescriptiveComplexity.CountingProblem`, in `DescriptiveComplexity.Counting`) attaches an
isomorphism-invariant natural number to every structure, and its reductions are
the **parsimonious** ones, `C ≤ᵖ D` and `C ≤ᵖ[≤] D`: a first-order
interpretation under which the two counts are equal. They compose like the
decision reductions, for the same reason. As on the decision side there is a
relativized form `C ≤ʳᵖ[≤] D`, with a definable target universe
(`DescriptiveComplexity.Counting.Relativized`), for the problems whose solutions span
the universe; parsimonious hardness for a counting class is hardness under
those (`DescriptiveComplexity.parsimoniousHard_sharpP_iff`), every ordinary reduction
being one. Membership in `#P` travels backward along them too
(`DescriptiveComplexity.SharpPDefinable.of_relOrderedParsimonious`, in
`DescriptiveComplexity.Counting.RelClosure`). Pulling a kernel back through a
definable domain is only a retraction on assignments, a pulled relation being
free to hold of tuples that are not points of the target, which would count
every witness several times; one more conjunct in the kernel, saying that the
pulled relations hold only of points of the domain
(`DescriptiveComplexity.supportSentence`), makes it a bijection
(`DescriptiveComplexity.witnessCount_mapRel`).

* **The class** `DescriptiveComplexity.SharpP` is *defined* by witness counting
  ([Saluja, Subrahmanyam, Thakur 1995][saluja1995descriptive]): a counting
  problem is `#P`-definable (`DescriptiveComplexity.SharpPDefinable`) when it is the
  number of assignments of a second-order block satisfying a first-order kernel
  over the ordered expansion, whatever the linear order. This is the prenex
  form of the logic ΣQSO(FO) of
  [Arenas, Muñoz, Riveros 2020][arenas2020descriptive], and the two readings
  coincide (`DescriptiveComplexity.mem_sharpP_iff_sqDefinable`): every term of
  the logic (`DescriptiveComplexity.SQTerm`) – sums, products, first-order sums
  and products, second-order sums – is a witness count, each construction
  being a closure property of witness counts with free variables
  (`DescriptiveComplexity.WCount`); the first-order product is the one that
  rewrites the kernel, every relation variable taking the tuple as more
  arguments (`DescriptiveComplexity.extendRel`). The order is a
  parameter and not a guessed relation: guessing it, as the definition of NP
  may, would multiply every count by the number of linear orders. Closure under
  parsimonious reductions (`DescriptiveComplexity.SharpPDefinable.of_orderedParsimonious`)
  rests on the pullback of a block being a *bijection* on assignments
  (`DescriptiveComplexity.witnessCount_map`).
* **#SAT is parsimoniously `#P`-complete**
  (`DescriptiveComplexity.sharpSat_sharpP_parsimoniousComplete`,
  [Valiant 1979][valiant1979complexity]): it is in `#P`, and every problem of
  `#P` reduces to it by an ordered parsimonious reduction. A model is a set of
  *variables of the formula*, i.e., of elements
  occurring in a clause (`DescriptiveComplexity.SatModel`). Hardness is the Tseitin
  reduction of the Cook–Levin theorem, which preserves the number of solutions
  because gates determine the position variables
  (`DescriptiveComplexity.Tseitin.gates_unique`) and every variable of the encoding
  sits at a canonically padded tuple
  (`DescriptiveComplexity.Tseitin.litSem_varCanon`); one tautological clause per block
  variable is added so that each of them is a variable of the formula.
* **A parsimonious catalog.** #3SAT
  (`DescriptiveComplexity.sharpThreeSat_sharpP_parsimoniousComplete`), #1-in-SAT
  (`DescriptiveComplexity.sharpOneInSat_sharpP_parsimoniousComplete`) and #Exact Cover
  (`DescriptiveComplexity.sharpExactCover_sharpP_parsimoniousComplete`). The decision
  reductions into the first two thread fresh variables along the occurrences of
  a clause and leave them free once the clause is satisfied; the counting ones
  force them, each being the truth of a prefix disjunction
  (`DescriptiveComplexity.OccurrencePrefix`), in clauses of width three for #3SAT and
  in exactly-one clauses for #1-in-SAT. The reduction of 1-in-SAT to Exact Cover
  is parsimonious as it stands, its ground elements being the *variables* of
  the formula and not every element of the instance.
* **#Knapsack** (`DescriptiveComplexity.sharpKnapsack_sharpP_parsimoniousComplete`),
  with binary weights. Karp's reduction from Exact Cover has one item per set of
  the family and is parsimonious as it stands
  (`DescriptiveComplexity.KnapRed.solEquiv`). Membership is where counting asks for
  more than a `Σ₁` definition: the certificate carries the running totals and
  the carries of an addition walk, and a count of certificates is a count of
  solutions only if a solution has one. Totals and carries are forced where
  the walk reads them (`DescriptiveComplexity.isChain_agree`), and the counting kernel
  forbids them elsewhere (`DescriptiveComplexity.sharpKnapsackKernel`).
* **#0-1 integer programming**
  (`DescriptiveComplexity.sharpZeroOneIP_sharpP_parsimoniousComplete`), from #Knapsack
  by the one-equation reading, whose interpreted universe is a copy of the
  input; its membership is Knapsack's argument once per row.
* **#Clique** (`DescriptiveComplexity.sharpClique_sharpP_parsimoniousComplete`), counting
  the cliques with *exactly* as many vertices as the marked set. Its kernel
  reads the order: a size is certified by a
  bijection with the marked set, one among many, and the kernel asks for the
  monotone one, unique on a linear order (`DescriptiveComplexity.MonoBij.ext`). That
  argument is made once, for any solution of the threshold size with a
  first-order property (`DescriptiveComplexity.sharpPDefinable_of_sized_set`, in
  `DescriptiveComplexity.Counting.Sized`). The
  reduction is from #1-in-SAT and is not that of
  `DescriptiveComplexity.sat_ordered_fo_reduction_clique`, in which a clique picks one
  true literal per clause among several: an occurrence vertex here stands for
  “this literal is the true one of its clause and the others are false”,
  adjacency is agreement of the values so forced
  (`DescriptiveComplexity.OneInToClique.Clash`), and one clause vertex per clause keeps
  the threshold away from `1`, where every vertex is a clique
  (`DescriptiveComplexity.OneInToClique.solEquiv`).
* **#Independent Set and #Vertex Cover**
  (`DescriptiveComplexity.sharpIndependentSet_sharpP_parsimoniousComplete`,
  `DescriptiveComplexity.sharpVertexCover_sharpP_parsimoniousComplete`), again at exactly
  the threshold size, by the two complementing interpretations of the decision
  problems unchanged: the covers of a size are the complements of the
  independent sets of the complementary size
  (`DescriptiveComplexity.coverComplEquiv`).
* **#Set Packing** (`DescriptiveComplexity.sharpSetPacking_sharpP_parsimoniousComplete`),
  from #Independent Set by the edge-incidence interpretation unchanged, whose
  sets are the vertices, one each (`DescriptiveComplexity.packEquiv`).
* **#Set Cover and #Hitting Set**
  (`DescriptiveComplexity.sharpSetCover_sharpP_parsimoniousComplete`,
  `DescriptiveComplexity.sharpHittingSet_sharpP_parsimoniousComplete`), the first from
  #Vertex Cover by the same interpretation (`DescriptiveComplexity.coverEquiv`), the
  second its transpose. Here the support of the exact-size count is *not* the
  decision problem: a cover smaller than the threshold extends to one of
  exactly that size only while unused sets remain, so the support is “some
  cover has exactly the threshold size”
  (`DescriptiveComplexity.sharpSetCover_support_iff`), which implies Set Cover and is
  not implied by it.
* **#Dominating Set**
  (`DescriptiveComplexity.sharpDominatingSet_sharpP_parsimoniousComplete`), from #SAT and
  order-free. The reduction from Set Cover is not parsimonious – a dominating
  set may hold element vertices, and a smaller cover can be padded with one –
  so the graph is built to leave the threshold no slack: two adjacent literal
  vertices per variable and two private vertices seen only from them force a
  dominating set of as many vertices as there are variables to hold exactly
  one literal vertex per variable and nothing else
  (`DescriptiveComplexity.SatToDom.dom_structure`), and dominating the clause vertices
  is satisfying the clauses.
* **#Feedback Vertex Set**
  (`DescriptiveComplexity.sharpFeedbackVertexSet_sharpP_parsimoniousComplete`), at exactly
  the threshold size, from #Vertex Cover by the symmetrizing interpretation of
  the decision problem unchanged: the feedback vertex sets of the output are
  the vertex covers of the input, the same sets
  (`DescriptiveComplexity.cover_iff_acyclic_symmetrized`). Membership is where the work
  is. The `Σ₁` definition certifies acyclicity by *a* strict order containing
  the surviving arcs, and there are many; the counting kernel asks for the
  least one, the transitive closure, which is not first-order definable but is
  first-order *checkable*: a transitive irreflexive relation containing the
  arcs, each pair of which starts with an arc
  (`DescriptiveComplexity.IsAcyclicClosure.eq_transGen`).
* **#Feedback Arc Set**
  (`DescriptiveComplexity.sharpFeedbackArcSet_sharpP_parsimoniousComplete`), counting the
  sets of *arcs* of exactly the threshold size – the size of a marked binary
  relation, certified by the monotone bijection between two sets of pairs
  (`DescriptiveComplexity.sharpPDefinable_of_sizedPairs`). The vertex-splitting
  reduction from Feedback Vertex Set is not parsimonious and cannot be made
  so: a superset of a solution is a solution on both sides, and the paddings
  do not correspond. The reduction is from #1-in-SAT, through instances with
  no slack: the clique instance of the formula has no clique above its
  threshold (`DescriptiveComplexity.OneInToClique.ncard_clique_le`), and on such a
  graph the feedback arc sets of the threshold size of its *conflict split
  graph* – two parallel paths per conflict, so that a crossing arc alone cuts
  nothing – are the complements of the cliques, by a count
  (`DescriptiveComplexity.SplitBundle.internal_of_fas`). The second interpretation is
  wrong on other graphs, so the two are composed under a promise
  (`DescriptiveComplexity.OrderedParsimoniousReduction.transPromise`). As for Set
  Cover, the support is “some feedback arc set has exactly the threshold
  size” (`DescriptiveComplexity.sharpFeedbackArcSet_support_iff`), not the decision
  problem.
* **#Steiner Tree**
  (`DescriptiveComplexity.sharpSteinerTree_sharpP_parsimoniousComplete`), the
  node-weighted problem: the connected sets containing every terminal and
  using exactly the threshold number of non-terminals. The reduction from
  Vertex Cover of the decision problem is parsimonious as it stands – a
  Steiner set of the incidence structure is the terminals and a vertex cover,
  and the two paddings are the same vertices
  (`DescriptiveComplexity.sharpSteinerTree_map`). Membership needs a unique certificate
  of connectivity, which the root-and-order of the `Σ₁` definition is not. The
  kernel uses the order of the instance as a clock: “reached from the least
  chosen vertex within as many steps as the tick has predecessors”, determined
  tick by tick (`DescriptiveComplexity.IsReachClock.eq_clockOf`), the set being
  connected iff the last tick reaches all of it
  (`DescriptiveComplexity.clockOf_top_iff_connectedOn`). Here the *property*
  itself reads the order, not only its size certificate
  (`DescriptiveComplexity.sharpPDefinable_of_sized_ordered`).
* **#Directed Hamilton Circuit**
  (`DescriptiveComplexity.sharpDirHamCircuit_sharpP_parsimoniousComplete`). What is
  counted is the circuit, as its “comes next” relation
  (`DescriptiveComplexity.IsCircuit`), not the linear orders the decision problem
  guesses, of which a circuit through `n` vertices has `n`; the counting kernel
  guesses the one that starts at the least element of the instance
  (`DescriptiveComplexity.card_rootedTour_eq`). Hardness is a *relativized* reduction
  from #1-in-SAT
  (`DescriptiveComplexity.sharpOneInSat_rel_ordered_parsimonious_sharpDirHamCircuit`),
  a circuit spanning the universe, and not the one of the decision problem,
  which goes through Vertex Cover and is not parsimonious. Each variable has a
  two-way row through its occurrences, traversed from the left when it is true
  and from the right when it is false; inside an occurrence the row is one-way
  in the direction that makes the literal true, *through the clause vertex*, so
  a clause is visited once per true literal
  (`DescriptiveComplexity.Problems.Hamilton.CountingGadget`). A circuit is read
  locally – every vertex is left once and reached once
  (`DescriptiveComplexity.IsCircuit.local`) – which forces each row to be swept in one
  direction (`DescriptiveComplexity.HamGadget.Circ.rowT`); and the relation of a model
  is a circuit because a potential increases along it
  (`DescriptiveComplexity.isCircuit_of_potential`), no enumeration being written.
  The circuits are the models, bijectively
  (`DescriptiveComplexity.HamGadget.modelEquiv`).
* **#Hamilton Circuit**
  (`DescriptiveComplexity.sharpHamCircuit_sharpP_parsimoniousComplete`), for undirected
  graphs, a circuit being its **set of edges**
  (`DescriptiveComplexity.IsUCircuit`) and not one of its two orientations. The
  counting kernel fixes the orientation as well as the cut: from the least
  element the guessed order goes first to the smaller of its two neighbors
  (`DescriptiveComplexity.Oriented`, `DescriptiveComplexity.card_orientedTour_eq`). Hardness is
  from the directed problem, order-free: each vertex is split into a path of
  three, an arc joining the exit of one to the entry of the next, and the
  middle vertex forces an undirected circuit to traverse every path the same
  way round (`DescriptiveComplexity.Split.forward_all`), by induction along the
  circuit (`DescriptiveComplexity.IsCircuit.induction`). So a directed circuit becomes
  one edge set (`DescriptiveComplexity.Split.splitEquiv`); doubling each edge, the
  reduction of the library in the other direction, would give two.
* **The machine bridge**: counting accepting runs
  (`DescriptiveComplexity.SharpNTMAccept`, in
  `DescriptiveComplexity.Problems.Machine.Counting`) is the number of runs of the
  machine of `DescriptiveComplexity.NTMAccept` reaching an accepting state within the
  budget, each counted up to its first accepting configuration. It is
  parsimoniously `#P`-complete
  (`DescriptiveComplexity.sharpNtmAccept_sharpP_parsimoniousComplete`), and a counting
  problem is in `#P` exactly when it reduces parsimoniously to it
  (`DescriptiveComplexity.mem_sharpP_iff_le_sharpNtmAccept`) – the definition of `#P`
  by accepting paths. Membership is the tableau of a run, which the run
  determines; hardness is the machine `M_φ` of the Cook–Levin bridge, which
  guesses only at the variables of the formula, so that its accepting runs are
  the models (`DescriptiveComplexity.card_haltWalk_satMachine`).
* **Relation to NP**, through the *support* of a counting problem, “is the count
  positive?”: NP is exactly the class of supports of `#P`
  (`DescriptiveComplexity.mem_NP_iff_exists_sharpP_support`), the support of a
  parsimoniously `#P`-hard problem is NP-hard
  (`DescriptiveComplexity.NP_hard_support_of_sharpP_parsimoniousHard`), and a
  parsimoniously `#P`-hard problem whose support is in PTIME gives `NP ⊆ PTIME`
  (`DescriptiveComplexity.NP_subset_PTIME_of_sharpP_parsimoniousHard`).
* **Parsimonious hardness is not the hardness of the literature.** “`#P`-hard”
  usually means hard under polynomial-time Turing reductions, and counting the
  models of a DNF formula is `#P`-complete in that sense while its decision
  version is trivial. By the last statement above it is *not* parsimoniously
  `#P`-hard unless `NP ⊆ PTIME`. This is why the library says
  `ParsimoniousHard` and `ParsimoniousComplete`; the bare words are kept for
  the subtractive reductions below, and the one-call notion is qualified too.
* **One-call reductions**, `C ≤ᶜ[≤] D` (`DescriptiveComplexity.OneCallReduction`,
  in `DescriptiveComplexity.Counting.Reduction`): a relativized ordered
  interpretation and a *post-processing term*, the count of the source being
  the value of the term at the count of the interpreted instance. The terms
  (`DescriptiveComplexity.PostTerm`, in `DescriptiveComplexity.Counting.Post`)
  are built from the oracle's answer, first-order definable cardinalities of
  the instance and powers of two of those, by `+`, `*`, truncated `-`, `/` and
  `%`: arithmetic on numbers of polynomially many bits, with no counting of its
  own. A definable cardinality is stored as the universe of a relativized
  interpretation, so terms pull back along interpretations by the existing
  composition, and one-call reductions compose
  (`DescriptiveComplexity.OneCallReduction.trans`) – still with one call. A
  parsimonious reduction is the case where the term is the oracle's answer.
  `#P` is not expected to be closed under these reductions, so the plain words
  are not used for them. What they are the reductions of is the
  **one-call closure** of a class, `DescriptiveComplexity.CountingClass.OneCallMem`:
  the problems reducing with one call to a problem of the class. It is closed
  under one-call reductions, `DescriptiveComplexity.CountingClass.OneCallHard` is
  hardness for it (`DescriptiveComplexity.CountingClass.oneCallHard_iff`), and
  `DescriptiveComplexity.CountingClass.OneCallComplete` conjoins the two;
  parsimonious hardness implies one-call hardness
  (`DescriptiveComplexity.oneCallHard_sharpP_of_parsimoniousHard`). The one-call
  closure of `#P` is included in its closure under the truth-table reductions
  below
  (`DescriptiveComplexity.CountingClass.truthTableMem_of_oneCallMem`); the
  converse is not proved. A one-call reduction is a restricted
  polynomial-time 1-Turing reduction, so one-call hardness is at least the
  `#P`-hardness of the literature; a problem `#P`-hard under 1-Turing
  reductions is hard for the higher counting classes too
  ([Toda and Watanabe 1992][toda1992polynomial]).
* **Truth-table reductions**, `C ≤ᵗᵗ D`
  (`DescriptiveComplexity.TruthTableReducible`, in
  `DescriptiveComplexity.Counting.TruthTable`): reductions that call their target
  several times, without a machine. A **round of queries**
  (`DescriptiveComplexity.TruthTableStep`) is a finite family of relativized
  ordered interpretations with first-order *parameters*, hence polynomially
  many instances of the target, all drawn from the instance; the answers are
  added to the vocabulary as relations holding their binary digits
  (`DescriptiveComplexity.ansStructure`), and the count of the source is the
  value, over that expansion, of a definition in QFO(LFP)
  (`DescriptiveComplexity.QLFPDef`), the logic of FP. A round is not adaptive,
  and neither is a chain of rounds and of (relativized) parsimonious
  reductions, each round reading the instances the previous ones drew and no
  answer: this is polynomial-time truth-table reducibility
  ([Ladner, Lynch, and Selman 1975][ladner1975comparison]), not Turing
  reducibility.
  `DescriptiveComplexity.CountingClass.TruthTableMem` is the closure of a class,
  `TruthTableHard` and `TruthTableComplete` hardness and completeness for it, and
  `DescriptiveComplexity.CountingClass.truthTableClosure` is that closure as a
  class: it contains the class
  (`DescriptiveComplexity.CountingClass.subset_truthTableClosure`), is closed
  under truth-table reductions
  (`DescriptiveComplexity.CountingClass.truthTableClosure_mem_of_truthTable`), and a
  problem is hard or complete for it exactly when it is so for the class
  (`DescriptiveComplexity.CountingClass.truthTableHard_truthTableClosure_iff`,
  `DescriptiveComplexity.CountingClass.truthTableComplete_truthTableClosure_iff`). The
  post-processing is a definition and not a problem of FP because the digits
  of an answer are addressed through the order, which an isomorphism-invariant
  function of the expansion could not use. What makes a post-processing
  writable without a fixed point is the **arithmetic terms**
  (`DescriptiveComplexity.ATerm`, in
  `DescriptiveComplexity.Counting.Digits.Arith`): sums and products over
  tuples with truncated difference, quotient and remainder, every closed one
  being the value of a QFO(LFP) definition
  (`DescriptiveComplexity.ATerm.exists_qlfpDef`); difference, comparison and
  long division are computed on the digits
  (`DescriptiveComplexity.Digits.Dig.tsub`, `DescriptiveComplexity.Digits.Dig.div`,
  `DescriptiveComplexity.Digits.Dig.mod`). The answer to a query is itself a
  term of the parameters of the query (`DescriptiveComplexity.oracleAt`), so a
  closed term over the vocabulary of the answers is the post-processing of a
  round (`DescriptiveComplexity.TruthTableStep.nonempty_of_aterm`), e.g., the
  sum of the answers over the parameters
  (`DescriptiveComplexity.truthTableReducible_of_sum`). For the
  post-processings that compute modulo several primes, numbers are coded by
  tuples (`DescriptiveComplexity.ATerm.codeVal`, in
  `DescriptiveComplexity.Counting.Digits.NumTerm`), primality is a term
  (`DescriptiveComplexity.ATerm.primeT`), and so is Chinese remaindering over
  a definable set of primes (`DescriptiveComplexity.ATerm.crtT`,
  `DescriptiveComplexity.ATerm.eval_crtT`), whose product is bounded below
  by `DescriptiveComplexity.two_pow_lt_prod_primes`
  (`DescriptiveComplexity.ATerm.eval_crtT_primeInT`). A first reduction built
  this way, with one query for each prime of an interval, takes the number of
  linear extensions of a relation
  (`DescriptiveComplexity.SharpLinearExtensions`) to that of a relation of
  height two (`DescriptiveComplexity.SharpHeightTwoLinearExtensions`):
  `DescriptiveComplexity.sharpLinearExtensions_truthTable_heightTwo`, in
  `DescriptiveComplexity.Problems.LinearExtensions.HeightTwo`, after
  [Dittmer and Pak 2020][dittmer2020counting]. Both problems are
  **truth-table complete for `#P`**
  (`DescriptiveComplexity.sharpLinearExtensions_sharpP_truthTableComplete`,
  `DescriptiveComplexity.sharpHeightTwoLinearExtensions_sharpP_truthTableComplete`,
  in `DescriptiveComplexity.Problems.LinearExtensions`), the theorem
  of [Brightwell and Winkler 1991][brightwell1991counting], for which no
  parsimonious reduction is expected: the permanent reduces to them
  (`DescriptiveComplexity.sharpCycleCover_truthTable_of_countsLinExt`), the
  queries being two-level relations with the arcs on top and blocks of
  interchangeable points below, whose linear extensions number the cycle
  covers times a unit modulo a prime
  (`DescriptiveComplexity.leCount_coverRel_modEq`). A round may also end by
  **solving a linear system**, which is interpolation
  (`DescriptiveComplexity.TruthTableStep.nonempty_of_solve`, in
  `DescriptiveComplexity.Counting.Solve.TruthTable`): when the answers give
  the right-hand side of a nonsingular system `a · X = y` indexed by tuples,
  its matrix given by a term, the post-processing may read a weighted sum of
  the solution. Gauss–Jordan elimination modulo a prime coded by a tuple is
  two inflationary sweeps over the indices
  (`DescriptiveComplexity.Solve.exists_solver`); every pivot is found exactly
  at the primes not dividing the determinant, and Chinese remaindering over
  those of an interval recovers the sum
  (`DescriptiveComplexity.Solve.eval_solveT`). Counting the **matchings** of
  a bipartite graph (`DescriptiveComplexity.SharpBipMatchings`) is
  truth-table complete for `#P` this way
  (`DescriptiveComplexity.sharpBipMatchings_sharpP_truthTableComplete`, in
  `DescriptiveComplexity.Problems.Matchings`), the theorem
  of [Valiant 1979][valiant1979enumeration]: attaching `r + 1` pendant
  vertices to every vertex of the double cover of a digraph gives a number of
  matchings that is a polynomial at `(r + 2) ^ 2`, whose constant coefficient
  is the number of cycle covers
  (`DescriptiveComplexity.sharpCycleCover_truthTable_sharpBipMatchings`). So is
  the **Shapley–Shubik index** of a player in a weighted voting game
  (`DescriptiveComplexity.SharpShapleyShubik`, the number of orderings in
  which the player is pivotal, its Shapley value times the factorial of the
  number of players by `DescriptiveComplexity.sharpShapleyShubik_eq_shapleyValue`):
  `DescriptiveComplexity.sharpShapleyShubik_sharpP_truthTableComplete`, in
  `DescriptiveComplexity.Problems.Shapley`, the theorem of
  [Deng and Papadimitriou 1994][deng1994complexity], by interpolation from
  #Knapsack with `r + 1` heavy players, through a matrix of rising factorials
  with a Vandermonde determinant. A one-call reduction is
  a round with one query when the answers have polynomially many digits
  (`DescriptiveComplexity.OneCallReduction.truthTableReducible`), which holds of
  `#P` (`DescriptiveComplexity.SharpPDefinable.polyDigits`) and is kept by
  post-processing (`DescriptiveComplexity.OneCallReduction.polyDigits`). Hence
  **a problem one-call complete for `#P` is truth-table complete for it**
  (`DescriptiveComplexity.CountingClass.OneCallComplete.truthTableComplete`),
  and `DescriptiveComplexity.Counting.TruthTableCatalog` states it of each problem
  below. **FP is closed under truth-table reductions**
  (`DescriptiveComplexity.mem_FP_of_truthTable`, in
  `DescriptiveComplexity.Counting.TruthTableFP`), which is what makes them
  polynomial-time reductions: each query to a problem of FP has its digits in
  a least fixed point (`DescriptiveComplexity.exists_digitDef_of_mem_FP`),
  the parameters of the query become arguments of its relations
  (`DescriptiveComplexity.lfpAssign_param`), the digits are moved to the
  positions the round reads them at by a division
  (`DescriptiveComplexity.addable_ansBit`), and the least fixed point of the
  post-processing is one more stratum above them
  (`DescriptiveComplexity.Digits.exists_ext_of_rules`,
  `DescriptiveComplexity.exists_qlfpDef_of_ans`). Every such reduction is a
  polynomial-time truth-table reduction, hence a Turing reduction, so the
  hardness proved here implies the `#P`-hardness under Turing reductions of
  the literature. The closure of `#P` corresponds to the functions computed
  from parallel queries to `#P`, classically those computed with one query;
  it is contained in the `FP^#P` of machines, whose queries may depend on
  earlier answers, and is not claimed to equal it.
* **Subtractive reductions**, `C ≤ˢ D` (`DescriptiveComplexity.SubtractiveReducible`,
  in `DescriptiveComplexity.Counting.Subtractive`), are the notion of
  [Durand, Hermann, Kolaitis 2005][durand2005subtractive] under which `#P` *is*
  closed (`DescriptiveComplexity.SharpPDefinable.of_subtractive`, their
  Theorem 3.3). A strong subtractive reduction
  (`DescriptiveComplexity.StrongSubtractiveReduction`) draws two instances of the
  target, with the same tags and dimension and hence the same universe, such
  that every solution of the first is a solution of the second and the count
  of the source is the difference of the two counts. Since the condition is
  about solutions, the target comes presented as the witness count of a
  kernel. The closure is then one line of logic: the solutions of the second
  instance that are not solutions of the first are the witnesses of the
  conjunction of one pulled kernel with the negation of the other. Strong
  reductions do not compose, so a subtractive reduction is a chain of steps,
  each a strong subtractive or a (relativized) parsimonious reduction.
  This is the widest notion of the library under which `#P` is closed, so the
  plain words go to it, as on the decision side:
  `DescriptiveComplexity.CountingClass.Hard` and
  `DescriptiveComplexity.CountingClass.Complete` are hardness and completeness
  under subtractive reductions. Parsimonious completeness implies it
  (`DescriptiveComplexity.complete_sharpP_of_parsimoniousComplete`), so every
  problem of the parsimonious catalog above is `#P`-complete in the plain
  sense, each with its theorem (`DescriptiveComplexity.sharpSat_sharpP_complete`,
  `DescriptiveComplexity.sharpHamCircuit_sharpP_complete`…), and
  **#DNF is `#P`-complete**
  (`DescriptiveComplexity.sharpDnf_sharpP_complete`, in
  `DescriptiveComplexity.Problems.Sat.CountingDnfSubtractive`; their
  Proposition 3.4), the two instances being the negated formula and a
  tautology over the same variables. Whether the two digit-reading reductions
  below can be replaced by subtractive ones is not known here.
* **#DNF is one-call `#P`-complete** (`DescriptiveComplexity.sharpDnf_sharpP_oneCallComplete`, in
  `DescriptiveComplexity.Problems.Sat.CountingDnf`), and is complete
  under one-call reductions only. By De Morgan's law the sets of variables that
  are not models of a CNF formula are the models of its sign swap read
  disjunctively (`DescriptiveComplexity.dnfModel_swap_iff`), so
  `#SAT(φ) = 2 ^ n - #DNF(¬φ)` for `n` the number of variables of `φ`
  (`DescriptiveComplexity.sharpSat_oneCall_sharpDnf`); this is the one-call form
  of the subtractive reduction above, the count at the tautology being known.
* **Counting all the independent sets of a graph is one-call `#P`-complete**
  (`DescriptiveComplexity.sharpAllIndependentSets_sharpP_oneCallComplete`, in
  `DescriptiveComplexity.Problems.CliqueFamily.CountingAll`), from the count of the
  independent sets of exactly the threshold size, which is parsimoniously
  complete. The reduction attaches `n` pendant leaves to each of the `n`
  vertices: an independent set of the result is an independent set `S` of the
  graph with any leaves of the vertices outside it, so the oracle answers
  `∑ S, (2 ^ n) ^ (n - |S|)`, a number whose digit of rank `n - k` in base
  `2 ^ n` counts the independent sets of size `k`
  (`DescriptiveComplexity.card_indepSet_pend_digit`). The post-processing term is
  that digit, a quotient and a remainder; the arithmetic behind it is
  `DescriptiveComplexity.sum_pow_div_mod`, in
  `DescriptiveComplexity.Numbers.DigitExtract`.
* **#BIS is one-call `#P`-complete** (`DescriptiveComplexity.sharpBIS_sharpP_oneCallComplete`, in
  `DescriptiveComplexity.Problems.CliqueFamily.CountingBipartite`): counting the
  independent sets of a bipartite graph given with its bipartition
  (`FirstOrder.Language.bipGraph`). The reduction, from the previous problem,
  stretches every edge into `2n` paths of length two, whose middle vertices
  form one side: an independent set of the result is any set `S` of vertices
  with any middles of the edges having no endpoint in `S`, so the oracle
  answers `∑ S, (2 ^ (2n)) ^ e(S)`, and its remainder modulo `2 ^ (2n)` counts
  the sets with `e(S) = 0`, the complements of the independent sets
  (`DescriptiveComplexity.card_stretchIndep_mod`). The two gadgets compose into
  one call (`DescriptiveComplexity.OneCallReduction.trans`), so every problem of
  `#P` is one question about the independent sets of a bipartite graph. This
  is the problem #PP2CNF of [Provan and Ball 1983][provan1983complexity], an
  independent set being the complement of a vertex cover; its dual **#PP2DNF**
  (`DescriptiveComplexity.SharpPP2DNF`), the models of `⋁ (x ∧ y)` over the
  edges, is one-call `#P`-complete too
  (`DescriptiveComplexity.sharpPP2DNF_sharpP_oneCallComplete`), by
  `#BIS + #PP2DNF = 2 ^ n`. It is the source of the `#P`-hardness of the query
  `R(x), S(x, y), T(y)` over probabilistic databases
  ([Dalvi and Suciu 2012][dalvi2012dichotomy]).
* **The rest of the one-call catalog.** #2SAT, #HORN-SAT and #Monotone-2SAT
  (`DescriptiveComplexity.sharpTwoSat_sharpP_oneCallComplete`,
  `DescriptiveComplexity.sharpHornSat_sharpP_oneCallComplete`,
  `DescriptiveComplexity.sharpMonotoneTwoSat_sharpP_oneCallComplete`), the
  model counts of formulas of a definable shape, i.e., #SAT restricted to a
  sentence (`DescriptiveComplexity.CountingProblem.restrict`), all reached
  from counting all the independent sets by one clause per edge, of either
  sign, each isolated vertex doubling the count
  (`DescriptiveComplexity.sharpAllIndependentSets_oneCall_sharpSat`); counting
  all the vertex covers (`DescriptiveComplexity.sharpAllVertexCovers_sharpP_oneCallComplete`),
  the complements of the independent sets. #NAE-SAT
  (`DescriptiveComplexity.sharpNaeSat_sharpP_oneCallComplete`) and #Set
  Splitting (`DescriptiveComplexity.sharpSetSplitting_sharpP_oneCallComplete`),
  whose solutions come in complementary pairs, by the reductions of the
  decision problems unchanged, halving the count or dividing it by `2` to the
  number of elements that are no variables. #3-Colorability
  (`DescriptiveComplexity.sharpThreeCol_sharpP_oneCallComplete`) needs a new
  reduction: the OR gate of the decision reduction leaves its output free when
  one input is true, while three triangles attached to `z`, `¬p`, `¬ℓ` and
  `F` force `z = p ∨ ℓ` with exactly `8` colorings
  (`DescriptiveComplexity.SatToColCount.gate_iff`), so that the count is
  `6 · 8 ^ g` times the number of models
  (`DescriptiveComplexity.SatToColCount.card_proper`).
* **The permanent is one-call `#P`-complete**
  (`DescriptiveComplexity.sharpCycleCover_sharpP_oneCallComplete`, in
  `DescriptiveComplexity.Problems.CycleCover.Completeness`): Valiant's theorem
  ([Valiant 1979][valiant1979complexity]), for the number of cycle covers of a
  digraph (`DescriptiveComplexity.SharpCycleCover`), which is the permanent of
  its 0-1 adjacency matrix (`DescriptiveComplexity.sharpCycleCover_eq_bperm`)
  and the number of perfect matchings of its bipartite double cover. The
  permanent of a rectangular matrix and its Laplace expansion along a set of
  rows (`DescriptiveComplexity.bperm_laplace`), stated on minors indexed by
  sets of deleted rows and columns (`DescriptiveComplexity.pdel`), are what a
  gadget argument computes with (`DescriptiveComplexity.Permanent`). Valiant's
  XOR gadget (`DescriptiveComplexity.xorGadget`, six local values by `decide`)
  is attached at every **site**, a pair of edges of which a cover uses exactly
  one, and the expansion along the gadget rows leaves `4` per site times the
  **XOR sum** over the choices of one edge per site of the corresponding
  minor of the base graph (`DescriptiveComplexity.Site.pdel_attachAll`). The
  base graph of a #1-in-SAT instance pairs, at each occurrence of a literal,
  the self-loop of a track node with that of a spoke: the tracks of a literal
  form a cycle through its occurrences in the order of the clauses, used
  entirely or not at all (`DescriptiveComplexity.eq_empty_or_eq_of_cycNext_closed`),
  and a hub per clause closes a cycle with exactly one free spoke; a minor is
  `1` when the choice is consistent and `0` otherwise
  (`DescriptiveComplexity.SatCover.pdel_base`), and the consistent choices are
  the exactly-one models (`DescriptiveComplexity.SatCover.consistentEquiv`).
  The gadget has entries `-1`, `2` and `3`; the **ladder expansion**
  (`DescriptiveComplexity.ladder`, `DescriptiveComplexity.bperm_ladder`) turns
  a matrix of natural numbers into a 0-1 matrix of the same permanent, an
  edge of weight `k` becoming a level of `k` rungs and `2 ^ L` a ladder of `L`
  levels of two rungs, so that `-1` is `2 ^ L` modulo `2 ^ L + 1`
  (`DescriptiveComplexity.bperm_ladder_widths_modEq`). The one call asks for
  the permanent of the drawn digraph; the count is its remainder modulo
  `2 ^ L + 1` divided by `4` to the number of occurrences, both definable
  cardinalities (`DescriptiveComplexity.sharpOneInSat_oneCall_sharpCycleCover`).
* **FP, by quantitative logic** (`DescriptiveComplexity.Counting.Quantitative`,
  `DescriptiveComplexity.Counting.QuantitativePull`,
  `DescriptiveComplexity.Counting.FP`). The logic is that of
  [Arenas, Muñoz, Riveros 2020][arenas2020descriptive], whose idea it is to
  put a *quantitative* level above a Boolean one: a formula counts `1` or `0`,
  and above formulas come constants, `+`, `·`, and the sum `Σx` and the product
  `Πx` over the elements (`DescriptiveComplexity.QTerm`, their grammar (3.1)
  restricted to first-order quantifiers; `DescriptiveComplexity.QTerm.eval`,
  their Table 1). Their Theorem 4.4 is that this logic over least fixed
  points, QFO(LFP), captures FP over ordered structures, and the library
  *defines* `DescriptiveComplexity.FP` that way
  (`DescriptiveComplexity.FPDefinable`), the theorem being cited as the capture
  theorems behind the other logically defined classes are. A term with no
  fixed point is enough for most concrete functions
  (`DescriptiveComplexity.fpDefinable_of_qfo`). The class is closed under
  parsimonious reductions
  (`DescriptiveComplexity.FPDefinable.of_orderedParsimonious`): the fixed point
  pulls back as for PTIME, and a term through an interpretation by
  `DescriptiveComplexity.QTerm.pull`, a sum over the interpreted universe
  becoming a finite sum over tags of a sum over tuples. Positivity of a term
  is a first-order formula (`DescriptiveComplexity.QTerm.pos`), so the support
  of a problem of FP is in PTIME
  (`DescriptiveComplexity.support_mem_PTIME_of_mem_FP`) and no problem of FP is
  parsimoniously `#P`-hard unless `NP ⊆ PTIME`
  (`DescriptiveComplexity.NP_subset_PTIME_of_mem_FP_of_parsimoniousHard`).
  Not formalized: the second-order sums and products of their full logic QSO,
  the capture theorem itself, and a machine characterization.
* **The number written by a circuit, complete for FP**
  (`DescriptiveComplexity.Problems.CircuitNumber`,
  `DescriptiveComplexity.Counting.DigitDefinable`): the function counterpart of
  the circuit value problem. An instance is a circuit with several output
  gates and a comparison of them, and `DescriptiveComplexity.CircuitNumber` is
  the number whose binary digits are the values of the outputs. It is complete
  for FP under parsimonious reductions
  (`DescriptiveComplexity.circuitNumber_FP_parsimoniousComplete`). Membership
  is the gate rules of CVP and one term writing the number digit by digit.
  Hardness has two halves. A function whose binary digits are relations of a
  least fixed point (`DescriptiveComplexity.DigitDefinable`) reduces to the
  problem by drawing the rules as a monotone circuit, one disjunction gate per
  atom and one conjunction chain per rule instance, with no stratification by
  stages (`DescriptiveComplexity.DigitDefinable.nonempty_orderedParsimonious`).
  And every problem of FP is digit-definable, the next item. The problem
  ignores isolated elements
  (`DescriptiveComplexity.circuitNumber_of_embedding`), which closes FP under
  relativized parsimonious reductions too
  (`DescriptiveComplexity.mem_FP_of_relOrderedParsimonious`). The statement was
  not found in the literature; under polynomial-time reductions it would be
  empty, every function of FP being complete.
* **FPSPACE** (`DescriptiveComplexity.FPSPACE`,
  `DescriptiveComplexity.Counting.FPSPACE`): the counting counterpart of
  PSPACE, defined by QSO(PFP), the logic that captures it
  ([Arenas, Muñoz, Riveros 2020][arenas2020descriptive], Section 4): a term
  with second-order sums and products (`DescriptiveComplexity.QSOTerm`), read
  at the value of a partial fixed point (`DescriptiveComplexity.QPFPDef`). The
  class is closed under parsimonious reductions, the term being pulled back
  through an interpretation with its second-order binders
  (`DescriptiveComplexity.QSOTerm.eval_pull`), and it contains `#P`, a
  witness count being one second-order sum
  (`DescriptiveComplexity.sharpP_subset_FPSPACE`), hence FP
  (`DescriptiveComplexity.FP_subset_FPSPACE`). **PSPACE is the nonzero
  problems of FPSPACE**
  (`DescriptiveComplexity.mem_PSPACE_iff_exists_FPSPACE_support`,
  `DescriptiveComplexity.Counting.FPSPACESupport`), as PTIME is those of FP
  and NP those of `#P`: whether a term is nonzero turns its second-order sums
  into existential blocks and its products into universal ones, and the value
  of the fixed point is guessed as a block and checked. This rests on PSPACE
  being closed under intersection and union
  (`DescriptiveComplexity.mem_PSPACE_of_and`,
  `DescriptiveComplexity.mem_PSPACE_of_or`, `DescriptiveComplexity.PSpaceBoolean`),
  two partial fixed points being run side by side. Not formalized: the capture
  theorem.
* **`FP ⊆ #P`** (`DescriptiveComplexity.FP_subset_sharpP`,
  `DescriptiveComplexity.Problems.CircuitNumber.SharpP`). The number written
  by a circuit is the number of witnesses of an existential second-order
  sentence (`DescriptiveComplexity.circuitNumber_mem_sharpP`), and
  completeness carries that one membership to the whole class. The values of
  the gates being a least fixed point, of a circuit that may have cycles, a
  guessed valuation would not be unique; the sentence guesses the stage
  comparison of the gate rules instead
  (`DescriptiveComplexity.StageComparison`,
  `DescriptiveComplexity.Cvp.gateVal_iff_mem_lfpSet`), which is.
* **The normal form of FP** (`DescriptiveComplexity.Counting.Digits.NormalForm`
  and the files beside it): every problem defined in QFO(LFP) has its binary
  digits defined by a least fixed point
  (`DescriptiveComplexity.FPDefinable.digitDefinable`), so that the
  digit-definable problems are exactly those of FP
  (`DescriptiveComplexity.digitDefinable_iff_mem_FP`). This is the normal form
  in the proof of the capture theorem of
  [Arenas, Muñoz, Riveros 2020][arenas2020descriptive], obtained there through
  machines and here inside the logic. The digits are computed by a tower of
  inflationary inductions, one induction by stratification
  (`DescriptiveComplexity.StepDef.stratify`), each stratum free to negate the
  ones below: a sum of two numbers is first-order, by carry lookahead
  (`DescriptiveComplexity.Digits.addF`); a sum over the tuples is a sweep
  along the lexicographic order
  (`DescriptiveComplexity.Digits.Dig.sum`), a row being written once, in full,
  when the row before it is marked done
  (`DescriptiveComplexity.Digits.sweep_stage`); a product is one sweep running
  Horner's scheme (`DescriptiveComplexity.Digits.Dig.prod`). Arithmetic is
  exact modulo `2 ^ (n ^ ℓ)`, so no intermediate value has to be bounded, and
  the one-element structures, which have too few tuples, are treated apart
  (`DescriptiveComplexity.QTerm.exists_formulas`). The limit of the tower is a
  least fixed point of rules by the translation of FO(≤, IFP) into FO(LFP)
  (`DescriptiveComplexity.IFPLfp.homAssign_lfpAssign_trRules`).
* **The machine bridge for FP** (`DescriptiveComplexity.Problems.MachineNumber`,
  `DescriptiveComplexity.Problems.HornSat.Number`): the function counterparts
  of deterministic machine acceptance and of HORN-SAT.
  `DescriptiveComplexity.DTMNumber` is the number a deterministic machine,
  carried by the instance, leaves on its marked output cells, read in tape
  order, when it halts and accepts within its clock;
  `DescriptiveComplexity.HornNumber` is the number whose digits say which
  marked variables of a Horn formula unit propagation forces, the variables
  compared by a relation of the instance. Both are complete for FP under
  parsimonious reductions
  (`DescriptiveComplexity.dtmNumber_FP_parsimoniousComplete`,
  `DescriptiveComplexity.hornNumber_FP_parsimoniousComplete`), and a function is
  in FP exactly when it reduces to the first
  (`DescriptiveComplexity.mem_FP_iff_le_dtmNumber`): the library's FP, defined
  by a logic, is the machine one. Membership reads the number off the least
  fixed point of the run, the halting time being a first-order condition on it
  (`DescriptiveComplexity.MachNum.halted_iff`). Hardness chains the normal
  form of the previous item, the Horn discharge – the least fixed point of
  rules is the least model of a Horn formula
  (`DescriptiveComplexity.HornNum.forced_var_iff`) – and the unit-propagation
  machine of the PTIME bridge, which accepts with that model on its tape
  (`DescriptiveComplexity.hornMachine_final`). The last step reads the digits
  in tape order while the Horn formula compares its output variables by a
  relation: the reduction first reorders its input so that the output
  variables come first, in that order
  (`DescriptiveComplexity.FOInterpretation.reorder`), and the machine lays its
  cells out accordingly.
* **Decision classes defined by counting**
  (`DescriptiveComplexity.Counting.DecisionClasses`): `⊕P`, `Mod_k P`, `PP`,
  `C₌P` and `UP`, each the class `DescriptiveComplexity.countClass S R` of the
  problems whose answer is the relation `R` between two witness counts of
  `∃SO` sentences, under the side condition `S` – the characterization of
  these classes by differences of two `#P` functions
  ([Fenner, Fortnow, Kurtz 1994][fenner1994gap]), which needs no
  integer-valued problem. Closure under reductions is the pullback of the two
  kernels (`DescriptiveComplexity.CountDefinable.of_orderedReduction`), a
  member is given by two problems of `#P`
  (`DescriptiveComplexity.mem_countClass_of_sharpP`), and the arithmetic on
  kernels the inclusions need is the **pair kernel** of
  `DescriptiveComplexity.Counting.KernelPair`: a selector variable of arity
  zero choosing between two kernels, whose witness count is the sum of the two
  (`DescriptiveComplexity.witnessCount_pairKernel`) and whose selector reads
  the summands back (`DescriptiveComplexity.card_pairWitness_sel`). Hence
  `UP ⊆ NP`, `UP ⊆ ⊕P`, `NP ⊆ PP`, `coNP ⊆ PP`, and the closure of `⊕P` and
  `PP` under complement (`DescriptiveComplexity.compl_mem_parityP`,
  `DescriptiveComplexity.compl_mem_PP`). Around UP and `C₌P`:
  `UP ⊆ Mod_k P` for `k ≠ 1` (`DescriptiveComplexity.UP_subset_modP`), with
  `Mod_2 P` being `⊕P` (`DescriptiveComplexity.mem_modP_two_iff`);
  `UP ⊆ C₌P` and `coNP ⊆ C₌P` (`DescriptiveComplexity.UP_subset_CeqP`,
  `DescriptiveComplexity.coNP_subset_CeqP`); and `C₌P ⊆ PP`
  (`DescriptiveComplexity.CeqP_subset_PP`), two numbers `c` and `d` being
  equal exactly when `c² + d² < 2cd + 1`, with the **product kernel**
  (`DescriptiveComplexity.witnessCount_prodKernel`) supplying the squares.
  `DP ⊆ PP` (`DescriptiveComplexity.DP_subset_PP`) is the same kernel once
  more: “some witness of one sentence and none of another” is `b * N < a`,
  with `N` the number of assignments of the first block.
  The inclusions that change the counts are instances of
  `DescriptiveComplexity.countClass_subset_of_poly`: a relation between two
  counts that is another relation between two polynomials in them
  (`DescriptiveComplexity.CountPoly`) gives an inclusion of classes; so does
  `Mod_p P ⊆ Mod_k P` for `p` dividing `k ≠ 0`
  (`DescriptiveComplexity.modP_subset_modP_of_dvd`). **NP and coNP are count
  classes** as well, of the properties “nonzero” and “zero”
  (`DescriptiveComplexity.mem_NP_iff_mem_countClass₁`,
  `DescriptiveComplexity.mem_coNP_iff_mem_countClass₁`), so that satisfiability
  is the decision version of `#SAT` by “nonzero” as `⊕SAT` is by “odd”; and
  **PTIME is the class of the supports of FP**
  (`DescriptiveComplexity.mem_PTIME_iff_exists_FP_support`), as NP is that of
  the supports of `#P`.
  **`PTIME ⊆ UP`** (`DescriptiveComplexity.PTIME_subset_UP`,
  `DescriptiveComplexity.Counting.Indicator`): the indicator of a problem of
  PTIME is in FP, hence in `#P`, so it is a number of witnesses that is at
  most one. For machines this is the remark that a deterministic machine has
  one run; for the logic it rests on the unique certificate of a least fixed
  point (`DescriptiveComplexity.StageComparison`). **All four are inside PSPACE**
  (`DescriptiveComplexity.Counting.UpperBounds`:
  `DescriptiveComplexity.PP_subset_PSPACE`,
  `DescriptiveComplexity.CeqP_subset_PSPACE`,
  `DescriptiveComplexity.parityP_subset_PSPACE`,
  `DescriptiveComplexity.modP_subset_PSPACE`), by one argument: the witnesses
  of the two kernels are the marked points of an exponential expansion
  (`DescriptiveComplexity.countExp`), so the problem is a comparison of two
  marked subsets read over it
  (`DescriptiveComplexity.countClass_subset_exp`), that comparison is in
  LOGSPACE, and `NL.exp ⊆ PSPACE`. The complete problems
  (`DescriptiveComplexity.Problems.Sat.CountingDecision`,
  `DescriptiveComplexity.Problems.Sat.CountingCompare`): the decision version
  of `#SAT` by any property of one count is complete for the class of that
  property (`DescriptiveComplexity.decide_sharpSat_countClass₁_complete`), by
  the parsimonious Tseitin interpretation, so `⊕SAT` is `⊕P`-complete and
  `Mod_k-SAT` is `Mod_k P`-complete; completeness transfers to the decision
  version of every parsimoniously `#P`-complete problem
  (`DescriptiveComplexity.countClass₁_complete_of_sharpP_parsimoniousComplete`),
  in particular to the parity of the number of accepting runs of a machine,
  which gives the machine characterization of `⊕P`
  (`DescriptiveComplexity.mem_parityP_iff_le_parity_sharpNtmAccept`). For the
  two-count classes, a CNF formula with a *selected variable*
  (`FirstOrder.Language.satSel`) carries two counts, the models in which the
  variable is true and those in which it is false
  (`DescriptiveComplexity.SharpSelSAT`); `SelMajSAT` compares them and is
  `PP`-complete (`DescriptiveComplexity.selMajSat_PP_complete`), `SelEqSAT`
  equates them and is `C₌P`-complete
  (`DescriptiveComplexity.selEqSat_CeqP_complete`), the hardness being the
  Tseitin formula of a pair kernel with the selector's variable selected
  (`DescriptiveComplexity.PairSel.pairTseitinInterp`). `UP` has no known
  complete problem, and the question does not relativize
  ([Hartmanis, Hemachandra 1988][hartmanis1988complexity]); it is here for its
  inclusions.
* **Randomized classes** (`DescriptiveComplexity.Randomized`): RP, coRP, ZPP
  and BPP, as operators on a deterministic class (Schöning's form of Gill's
  classes, [Gill 1977][gill1977computational]). The random string is an
  assignment of a second-order block, the machine a problem of the class over
  the ordered expansion by it, and the class asks a relation between the
  **acceptance count** (`DescriptiveComplexity.acceptCount`) and the number of
  all assignments (`DescriptiveComplexity.probClass`): `R·𝒞`
  (`DescriptiveComplexity.ComplexityClass.oneSided`) with one-sided error,
  `BP·𝒞` (`DescriptiveComplexity.ComplexityClass.boundedError`) with bounded
  error, `RP = R·PTIME`, `BPP = BP·PTIME`, `ZPP = RP ∩ coRP`. Closure under
  reductions pulls the block back through the interpretation
  (`DescriptiveComplexity.acceptCount_map`). Inclusions:
  `PTIME ⊆ ZPP ⊆ RP ⊆ NP` and `coRP ⊆ coNP`, an accepted assignment being an NP
  certificate (`DescriptiveComplexity.ComplexityClass.oneSided_subset_NP`);
  BPP closed under complement (`DescriptiveComplexity.compl_mem_BPP`);
  `RP ⊆ BPP` and `coRP ⊆ BPP`, by two independent runs, which square the
  number of rejecting assignments
  (`DescriptiveComplexity.ComplexityClass.oneSided_subset_boundedError`); and
  `BPP ⊆ PP` (`DescriptiveComplexity.BPP_subset_PP`), the acceptance count of a
  problem of PTIME being a witness count, by the unique certificate of a least
  fixed point (`DescriptiveComplexity.exists_witnessCount_eq_acceptCount`). No
  complete problem is known for these classes. Arithmetic circuit identity
  testing (`DescriptiveComplexity.ACIT`) is in coRP
  (`DescriptiveComplexity.ACIT_mem_coRP`): the circuit is evaluated at a random
  point modulo random numbers, the Schwartz–Zippel lemma and a count of primes
  bounding the error, and the verifier is an inflationary induction computing
  each residue digit by digit.
* **Possible worlds** (`DescriptiveComplexity.Counting.PossibleWorlds`): for a
  finite relational schema, an instance holds certain facts and uncertain ones,
  a possible world keeps the first and some of the second, and
  `DescriptiveComplexity.PossibleWorlds φ` counts the worlds in which the
  sentence `φ` holds. It is in `#P` for every first-order `φ`
  (`DescriptiveComplexity.possibleWorlds_mem_sharpP`), and an instance with `k`
  open facts has `2 ^ k` worlds (`DescriptiveComplexity.card_isWorld`), so the
  count is the probability of `φ` over a tuple-independent database with
  probabilities `1` and `1/2`, up to the factor `2 ^ k`. For the query above
  it is one-call `#P`-complete
  (`DescriptiveComplexity.possibleWorlds_h0_sharpP_oneCallComplete`, in the
  tutorial `DescriptiveComplexity.Examples.ProbabilisticQueries`).
* **A safe query** (`DescriptiveComplexity.Examples.ProbabilisticQueries`,
  steps 10 to 15): on the same
  weighted instances, the count of the weighted worlds of `R(x), S(x, y)` is in
  FP (`DescriptiveComplexity.weightedWorlds_rs_mem_FP`), by a term of
  quantitative first-order logic with no fixed point. The library helpers
  behind it are generic: every fact as a Boolean variable with two weights
  (`DescriptiveComplexity.weightedWorlds_eq_weightedCount_facts`), weighted
  counts of independent events and the first-success identity that removes a
  subtraction (`DescriptiveComplexity.weightedCount_forall`,
  `DescriptiveComplexity.prod_add_eq_prod_add_sum`), named binders for terms
  (`DescriptiveComplexity.QTerm.sumOver`), and the weights of an instance as
  terms (`DescriptiveComplexity.fullPresT`).
* **Probabilities as weighted counts**
  (`DescriptiveComplexity.Counting.Probability`): finitely many independent
  Boolean variables with rational probabilities, the distribution on
  valuations and the probability of an event, taken from the
  provenance-lean library; and, with a probability `a / (a + c)` given by two
  natural weights, the fact that the probability of an event is the ratio of
  its weighted count to that of the sure event
  (`DescriptiveComplexity.ProbAssignment.funcProb_ofWeights`). This is the
  concrete side of query evaluation over a tuple-independent database.
* **Weighted worlds** (`DescriptiveComplexity.Counting.WeightedWorlds`): the
  same with a probability per uncertain fact, given by two weights written in
  binary in the instance (`DescriptiveComplexity.weightedLang`).
  `DescriptiveComplexity.WeightedWorlds φ` is in `#P` for every first-order
  `φ` (`DescriptiveComplexity.weightedWorlds_mem_sharpP`), and on a linearly
  ordered instance it is the sum, over the worlds satisfying `φ`, of the
  product of the weights of the facts
  (`DescriptiveComplexity.weightedWorlds_eq_weightSum`); on an instance whose
  position order is not linear it is zero
  (`DescriptiveComplexity.weightedWorlds_of_not_isLinOrd`). A weight cannot
  multiply a count directly, so the witness carries one number per open fact
  below the weight that fact takes: “below” is first-order
  (`DescriptiveComplexity.numLtFormula`), and the numbers below a weight are
  as many as the weight (`DescriptiveComplexity.card_binNum_lt`). The worlds
  being the valuations of the open facts, the probability of `φ` is
  `WeightedWorlds φ / WeightedWorlds ⊤`
  (`DescriptiveComplexity.funcProb_holdsEvent_eq_ratio`): **the probability of
  any first-order query over a tuple-independent database is a ratio of two
  `#P` numbers**. The uniform problem is the case of weight one
  (`DescriptiveComplexity.possibleWorlds_ordered_parsimonious_weightedWorlds`,
  in `DescriptiveComplexity.Counting.UnitWeights`), so for the query
  `R(x), S(x, y), T(y)` the numerator is one-call `#P`-complete
  (`DescriptiveComplexity.weightedWorlds_h0_sharpP_oneCallComplete`). The
  tutorial ends with a concrete database type, its faithful encoding
  (`DescriptiveComplexity.probDbEncoding_countFaithful`) and a computable
  decoder (`DescriptiveComplexity.probDbDecoding`), on two pieces of
  shared machinery: `DescriptiveComplexity.Numbers.BinEnum`, the decoding of
  the binary digits an encoder writes, which
  `DescriptiveComplexity.Encoding.BinarySubsetSum` uses too, and
  `DescriptiveComplexity.Encoding.CountFaithful` and
  `DescriptiveComplexity.CountDecoding`
  (`DescriptiveComplexity.Counting.Encoding`), the counting forms of a faithful
  encoding and of a computable decoding.

## Shared encodings

* `DescriptiveComplexity.SecondOrderMerge` – merging a second-order quantifier
  prefix into a single block (and back), so that constructions stated for one
  block can read the kernel of a `k`-block sentence.
* `DescriptiveComplexity.Padding` – canonically padded tuples: the convention
  by which a single interpretation dimension can carry tuples of different
  lengths (pad with a minimum of the input order), together with the FO(≤)
  formulas expressing it. This is the one place where the SAT-family
  reductions need their input to be ordered.
* `DescriptiveComplexity.EqPattern` – data read only through its **equality
  pattern** (which coordinates hold the least element, which the greatest,
  which two are equal) is first-order definable, by one formula for every
  structure. The pattern type is finite, so the formula is the disjunction of
  the patterns admitted. This is what lets a machine assembled rule by rule be
  written down as an interpretation without threading syntax through every
  abstraction it is built from: a rule owes a `Prop` about its guard where the
  guard is defined, not a formula. The write side is the same idea one step on:
  `DescriptiveComplexity.SlotVal` names each output coordinate as a copy of an
  input one, one of the two designated elements, or the **next** element after
  an input one (`DescriptiveComplexity.ordSucc`, the cover in a finite linear
  order), and `DescriptiveComplexity.writeTupF` is the formula that says a
  tuple was written that way.
* `DescriptiveComplexity.OccurrenceOrder` and
  `DescriptiveComplexity.OccurrenceFormulas` – machinery for encoding
  occurrences of literals in clauses, shared across the SAT-family reductions.
* `DescriptiveComplexity.OrderWalk` – walking a finite linear order (or the
  lexicographic order on tuples) first-order: min/max/successor guards and
  their tuple analogues, induction along covers, and the rank of an element.
  Shared between the HORN-SAT program, the FO(LFP) → SO-Horn translation and
  the counting machine, whose registers are exactly ranks and tuple walks.
* `DescriptiveComplexity.Numbers` – unary and binary encodings of numbers as
  finite structures, for threshold and weight parameters of problems; its
  module docstring argues the per-problem choice between the two.
* `DescriptiveComplexity.Machines` – Turing machines as relations on a
  universe, with no vocabulary: configurations, steps, and acceptance within a
  budget counted in universe elements. The semantics the machine bridge reads
  off an instance.

## The bridge to Mathlib's computability layer

Every class of this development is defined by a *logic*, and every problem is
an isomorphism-closed property of finite structures. `ComputablePred` and
`REPred`, on the other hand, are predicates on a `Primcodable` type, so
relating the two needs a passage from isomorphism classes to data. It is built
once for the catalog rather than once per problem.

* `DescriptiveComplexity.Computability` – the umbrella. A finite structure over
  a finitely presented relational vocabulary becomes a universe `Fin (n + 1)`
  and a list of Boolean tables (`FirstOrder.Language.FinStruct`, a
  `Primcodable` type, nonempty and linearly ordered by construction); a fixed
  first-order formula is evaluated on it *primitive recursively*
  (`FirstOrder.Language.FinStruct.primrec_evalBF`), and hence decidably on any
  finite structure at all (`FirstOrder.Language.BoundedFormula.decidableRealize`
  – a formal justification of the claim, usually made by inspection, that
  first-order interpretations are effective).
* `DescriptiveComplexity.RE_subset_rePred` – **RE really is recursively
  enumerable**: the `∃SO[new]` certificate, a number of invented values and an
  assignment of the relation variables, is a finite object, so it is *searched
  for*, and the first-order kernel is checked on it by the evaluator. This makes
  the name of the class a theorem rather than a convention, and it needs no
  machine model. Read at the two problems of the machine bridge, it gives
  `DescriptiveComplexity.halt_rePred` and
  `DescriptiveComplexity.finsat_rePred`.

* `DescriptiveComplexity.not_computablePred_of_relOrderedReduction` – **first-order
  reductions are computable**: an interpretation induces a computable many-one
  reduction of the induced sets, so undecidability transfers backwards along
  `≤ᶠᵒ`, `≤ᶠᵒ[≤]` and `≤ʳᶠᵒ[≤]`. The order costs nothing (the universe of a
  concrete instance is already `Fin (n + 1)`); the work is the *renumbering* a
  definable target domain forces, and the run-time choice among the `|Tag|ⁿ`
  instances of a defining formula.

* `DescriptiveComplexity.not_computablePred_codehalt` – **a problem of
  the catalog proved undecidable outright**. Mathlib's halting problem is
  carried in by making the *code the instance*: a `Nat.Partrec.Code` is drawn
  as its syntax tree (`DescriptiveComplexity.CODEHALT`,
  `DescriptiveComplexity.codeStruct`), so the map from codes to instances is a
  plain tree flattening and hence primitive recursive – which the simulation of
  a machine could not be, Mathlib's universal machine not being finite-state.

* `DescriptiveComplexity.not_computablePred_of_RE_hard` – **an RE-hard problem
  is undecidable**, once and for all. Hardness here is cofinal, so an RE-hard
  problem is in particular a target of CODEHALT, which is undecidable, and the
  reduction is computable. This is the leverage the layer exists for: a
  completeness theorem for RE yields undecidability with no computability
  work of its own. Two instances are
  `DescriptiveComplexity.finsat_not_computable`, **Trakhtenbrot's theorem**:
  whether a first-order sentence has a *finite* model is undecidable; and
  `DescriptiveComplexity.hilbert10_not_computable`, the undecidability of
  **Hilbert's tenth problem**.

* `DescriptiveComplexity.mem_RE_iff_rePred` – **RE is exactly recursive
  enumerability**, the converse inclusion and with it the identity of the
  logically defined class with the machine one. A semi-decidable problem
  reduces to CODEHALT by drawing the instance as the *program* that runs a
  semi-decision procedure on it: the procedure is
  *obtained* from Mathlib (`Nat.Partrec.Code.exists_code`) rather than built,
  which is exactly what spares the layer the evaluator with addressed storage
  a machine target would need. Whence
  `DescriptiveComplexity.codehalt_RE_complete` and, by Post's theorem applied
  to the undecidability above, `DescriptiveComplexity.RE_ne_coRE`.
* `DescriptiveComplexity.mem_R_iff_computablePred` – **R is decidability**. The
  class `DescriptiveComplexity.R` of `DescriptiveComplexity.Decidable` is the
  intersection of RE and co-RE; by the equivalence above on each side and
  Post's theorem, a problem is in it exactly when its concrete instances are
  decidable (`DescriptiveComplexity.Computability.Decidable`). The class
  differs from both RE and co-RE (`DescriptiveComplexity.R_ne_RE`,
  `DescriptiveComplexity.R_ne_coRE`), and a problem hard for either is outside
  it (`DescriptiveComplexity.not_mem_R_of_RE_hard`,
  `DescriptiveComplexity.not_mem_R_of_coRE_hard`), so undecidability is
  stated inside the library: `DescriptiveComplexity.hilbert10_not_mem_R`.

## The bridge to machine classes on bit strings

`DescriptiveComplexity.Strings` compares `NP` and `PTIME` with the textbook classes over
binary encodings of structures, for a vocabulary whose symbols have been numbered
(`DescriptiveComplexity.Strings.FinVocab`). The target definitions are those of Szymon
Toruńczyk's entries of the Lax archive, for Fagin's theorem and for the Immerman–Vardi
theorem, mirrored in `DescriptiveComplexity/Strings/Lax/`.

* `DescriptiveComplexity.Strings.mem_NP_iff_definable` and
  `DescriptiveComplexity.Strings.mem_PTIME_iff_definable` – **the logical side, proved
  outright**: `NP` is what the entry's existential second-order sentences define, and
  `PTIME` what the entry's FO(LFP) formulas define. That formula language has nested,
  negated, and parameterized fixed points, while the library's definitions have one
  simultaneous fixed point: one direction is Bekić's principle ([Bekić 1984][bekic1984definable])
  (`DescriptiveComplexity.Strings.Bekic.solve_spec`), and the other compiles a formula into
  one inflationary induction (`DescriptiveComplexity.Strings.compile`), whose essential
  operation iterates a program in a relation it reads, the rounds being tuples of the
  universe (`DescriptiveComplexity.Strings.Prog.iter`).
* `DescriptiveComplexity.Strings.mem_NP_iff_languageInNP`,
  `DescriptiveComplexity.Strings.mem_coNP_iff_inNP_compl`, and
  `DescriptiveComplexity.Strings.mem_PTIME_iff_inP` – **the machine side**: certificates
  checked, or a language decided, by a polynomial-time Mathlib `Turing.FinTM2`. These take
  the two capture theorems as hypotheses
  (`DescriptiveComplexity.Strings.Lax.FaginCaptures`,
  `DescriptiveComplexity.Strings.Lax.ImmermanVardiCaptures`); the library builds no machine
  and declares no axiom.
* `DescriptiveComplexity.Strings.SAT_languageInNP`,
  `DescriptiveComplexity.Strings.threeCol_languageInNP`,
  `DescriptiveComplexity.Strings.clique_languageInNP`, and
  `DescriptiveComplexity.Strings.HORNSAT_inP` – some problems of the catalog, on bit strings.

## The problem catalog

`DescriptiveComplexity.Problems` holds one decision problem per file, each with
its vocabulary, FO reductions and a completeness theorem. Every class in the
table below is *defined* logically; each problem listed is proved **complete**
for it – both a member and hard under FO reductions. The catalog covers all of
Karp's 21 NP-complete problems. Each problem's own module page documents its
reduction and certificate in full.

| Complexity class | Logical characterization | Machine model | Problems proved complete |
| --- | --- | --- | --- |
| `LOGSPACE` (`L`) | FO(≤, DTC): first-order logic with a deterministic transitive closure, over a linearly ordered universe | deterministic two-way `k`-head automaton † | REACHd · UNREACHd |
| `NL` | SO-Krom(≤): ∃SO with a Krom kernel, at most two second-order literals per clause; equivalently FO(≤, TC), first-order logic with a transitive closure – both over a linearly ordered universe | two-way `k`-head automaton † | REACH · UNREACH · 2SAT |
| `PTIME` = `Σ₀ᵖ` = `Π₀ᵖ` | SO-Horn(≤): ∃SO with a Horn kernel; equivalently FO(≤, LFP), first-order logic with a least fixed point – both over a linearly ordered universe | deterministic polynomial-time Turing machine | HORN-SAT · CVP · the query of a fixed Datalog program |
| `NP` = `Σ₁ᵖ` | ∃SO: existential second-order logic | nondeterministic polynomial-time Turing machine | **SAT-family:** SAT · 3SAT · NAE-SAT · NAE-3SAT · 1-in-SAT<br>**Coloring:** 3-Colorability · `k`-Colorability (`k ≥ 3`) · Chromatic Number · Clique Cover<br>**Cliques & subgraphs:** Clique · Independent Set · Vertex Cover · Subgraph Isomorphism<br>**Sets & hypergraphs:** Set Cover · Hitting Set · Set Packing · Exact Cover · Set Splitting · Dominating Set · 3-Dimensional Matching<br>**Graphs:** Feedback Vertex Set · Feedback Arc Set · Steiner Tree (node- & edge-weighted) · Max Cut · Hamilton Circuit (directed & undirected)<br>**Numbers (in binary):** Knapsack · Partition · 0-1 Integer Programming · Job Sequencing<br>**Machines:** acceptance by a nondeterministic polynomial-time Turing machine |
| `coNP` = `Π₁ᵖ` | ∀SO: universal second-order logic | the same machine, accepting when *every* run does | TAUT · 3-DNF-TAUT · 3-UNSAT (and QBF∀ at one block) · `ATMAccept 1 false` |
| `DP` | a `Σ₁` and a `Π₁` sentence conjoined | — | SAT-UNSAT · 3SAT-3UNSAT |
| `Σₖᵖ` (`k ≥ 1`) | `Σₖ¹`: `k` alternating second-order quantifier blocks, existential first | alternating polynomial-time Turing machine, `k` blocks, existential first | `QBF k` – at `k = 1`, NP · `ATMAccept k true` |
| `Πₖᵖ` (`k ≥ 1`) | `Πₖ¹`: `k` alternating second-order quantifier blocks, universal first | the same machine, universal first | `QBF∀ k` – at `k = 1`, coNP · `ATMAccept k false` |
| `PH` | full second-order logic | — | — |
| `⊕P` | the number of witnesses of an ∃SO sentence is odd (`DescriptiveComplexity.ParityP`) | nondeterministic polynomial-time Turing machine, the parity of its accepting runs | ⊕SAT · the parity of every parsimoniously `#P`-complete problem (`DescriptiveComplexity.parityP_complete_of_sharpP_parsimoniousComplete`) |
| `Mod_k P` | the number of witnesses is not a multiple of `k` (`DescriptiveComplexity.ModP`) | the same machine, the residue of its accepting runs | Mod_k-SAT · likewise for every parsimoniously `#P`-complete problem |
| `PP` | one witness count exceeds another (`DescriptiveComplexity.PP`) | — | SelMajSAT: the selected variable is true in more models than it is false |
| `C₌P` | two witness counts are equal (`DescriptiveComplexity.CeqP`) | — | SelEqSAT: in exactly as many |
| `UP` | at most one witness, and the answer is whether there is one (`DescriptiveComplexity.UP`) | — | — (none is known) |
| `PSPACE` | SO(TC): second-order logic with a transitive closure over assignments of a block of relation variables | polynomial-space Turing machine, deterministic or not | SUCCINCT-REACH · QSAT · space-bounded machine acceptance (deterministic & not) |
| `EXPTIME` | SO(LFP): PTIME read over an exponential expansion; equivalently SO-GAME, a second-order alternating game | alternating polynomial-space Turing machine | acceptance by such a machine (`APSPACE = EXPTIME`) |
| `NEXPTIME` | ∃SO over an exponential expansion, i.e., NP read there; equivalently ∃SO[new, exp], value invention bounded exponentially | wide machine, clocked | acceptance by such a machine within its clock · tiling a wide square (the `2ⁿ × 2ⁿ` tiling) |
| `EXPSPACE` | SO(PFP): PSPACE read over an exponential expansion | wide machine, space-bounded | acceptance by such a machine in bounded space (deterministic & not) · tiling a wide corridor (width `2ⁿ`, unbounded height) |
| `RE` | ∃SO[new]: ∃SO with value invention, the relation variables ranging over the universe extended by finitely many invented values | Turing machine, no step or space bound | FINSAT (Trakhtenbrot's theorem) · CODEHALT · HALT · PCP (Post's correspondence problem) · HILBERT10 (Hilbert's tenth problem) |
| `FP` (polynomial-time functions with natural-number values, `DescriptiveComplexity.FP`) | QFO(LFP), the quantitative first-order logic of [Arenas, Muñoz, Riveros 2020][arenas2020descriptive] over least fixed points: sums and products, over the elements, of polynomial-time conditions | – | – |
| `#P` (a counting class, `DescriptiveComplexity.SharpP`) | the number of witnesses of an ∃SO sentence, over a linearly ordered universe: #FO, equivalently ΣQSO(FO) | nondeterministic polynomial-time Turing machine, counting its accepting runs | #SAT · #3SAT · #1-in-SAT · #Exact Cover · #Knapsack · #0-1 Integer Programming (both with binary numbers) · #Clique · #Independent Set · #Vertex Cover · #Set Packing · #Set Cover · #Hitting Set · #Dominating Set · #Feedback Vertex Set · #Feedback Arc Set · #Steiner Tree (all ten counting the solutions of exactly the threshold size) · #Directed Hamilton Circuit · #Hamilton Circuit (circuits as sets of edges) · counting the accepting runs of such a machine – all *parsimoniously* complete, a stronger notion than the `#P`-completeness of the literature · #DNF, complete under subtractive reductions (plain `#P`-complete here) · #2SAT · #HORN-SAT · #Monotone-2SAT · #NAE-SAT · #Set Splitting · #3-Colorability · counting all the independent sets or all the vertex covers of a graph · #BIS (the independent sets of a bipartite graph) · #PP2DNF · the permanent (#Cycle Cover), complete under one-call reductions only |
| the degree of a problem: `DescriptiveComplexity.ComplexityClass.below Q₀`, e.g., `GI` | none – a downward closure under `≤ᶠᵒ[≤]` rather than a logic, which is the point of the construction | — | for `GI`: Graph Isomorphism · Digraph Isomorphism · DAG Isomorphism |

Two of the models are named rather than described: both head automata walk a
linear order of the universe, and a *wide* machine carries its control in the
instance while its tape is addressed by an exponential expansion of it
(`DescriptiveComplexity.Problems.Wide`).

Each entry of the **machine model** column is an equivalence *proved here*
between the logical definition of the class and acceptance by that model:
`DescriptiveComplexity.mem_LOGSPACE_iff_automaton` and
`DescriptiveComplexity.mem_NL_iff_automaton` (†), and, through the completeness
of an acceptance problem, `DescriptiveComplexity.mem_PTIME_iff_le_dtmAccept`,
`DescriptiveComplexity.mem_NP_iff_le_ntmAccept`,
`DescriptiveComplexity.mem_PSPACE_iff_le_dtmAcceptSpace`,
`DescriptiveComplexity.mem_PSPACE_iff_le_ntmAcceptSpace`,
`DescriptiveComplexity.atmAcceptSpace_EXPTIME_complete`,
`DescriptiveComplexity.wideRegAccept_NEXPTIME_complete`,
`DescriptiveComplexity.wideAcceptSpace_EXPSPACE_complete` and
`DescriptiveComplexity.mem_RE_iff_rePred`. A dash marks a class for which no
such equivalence is proved here.

† Capture theorems, both directions: `DescriptiveComplexity.mem_NL_iff_automaton`
for `NL`, and `DescriptiveComplexity.mem_LOGSPACE_iff_automaton` for `LOGSPACE`,
where the machine is required to be deterministic.

Headline results and cross-references:

* **Cook–Levin, machine-free** (`DescriptiveComplexity.SAT_NP_complete`;
  [Cook 1971][cook1971complexity]; [Levin 1973][levin1973universal]): SAT is
  NP-complete by a Tseitin discharge, no machine model. 3-colorability is
  FO-interreducible with SAT in both directions.
* **The machine bridge**: machine acceptance
  (`DescriptiveComplexity.NTMAccept`) – does this nondeterministic Turing
  machine, carried as data by the instance, accept its input within a
  polynomial step budget (as many steps as there are tape positions)? – is
  NP-complete
  (`DescriptiveComplexity.ntmAccept_NP_complete`), so a problem is in the
  library's NP exactly when it ordered-FO-reduces to it
  (`DescriptiveComplexity.mem_NP_iff_le_ntmAccept`): the logically defined
  class *is* the machine one. The textbook Cook–Levin – machine acceptance
  reduces to SAT – is `DescriptiveComplexity.ntmAccept_reduces_to_sat`. One
  level down, the *deterministic* restriction
  (`DescriptiveComplexity.DTMAccept`, a functional transition table folded into
  the yes-instances) is PTIME-complete
  (`DescriptiveComplexity.dtmAccept_PTIME_complete`): membership because a
  deterministic run is a least fixed point, read through the formalized
  FO(LFP) → SO-Horn translation, and hardness by a unit-propagation machine
  built inside the HORN-SAT instance – so PTIME, too, is the machine class
  (`DescriptiveComplexity.mem_PTIME_iff_le_dtmAccept`), with the Grädel-side
  textbook discharge `DescriptiveComplexity.dtmAccept_reduces_to_hornSat`.
* **The machine bridge for the hierarchy**: the same identification one level
  of alternation at a time. `DescriptiveComplexity.ATMAccept k start` – does
  this *alternating* machine, whose states carry `k` block marks entered in
  order, accept its input within the same unary budget? – is `Σₖᵖ`-complete for
  an existential first block
  (`DescriptiveComplexity.atmAccept_sigmaP_complete`) and `Πₖᵖ`-complete for a
  universal one (`DescriptiveComplexity.atmAccept_piP_complete`), so each level
  of the logically defined hierarchy is the corresponding level of the
  alternating-machine hierarchy of [Chandra–Kozen–Stockmeyer
  1981][chandra1981alternation]. At one block the two are the nondeterministic
  model and its dual, which is where coNP gets its machine
  (`DescriptiveComplexity.atmAccept_one_complete`,
  `DescriptiveComplexity.atmAccept_one_coNP_complete`,
  `DescriptiveComplexity.mem_sigmaP_iff_le_atmAccept`,
  `DescriptiveComplexity.mem_piP_iff_le_atmAccept`). Membership reads a run as
  a `k`-round game, each round guessing one walk; hardness builds the machine
  `M_φ` of a quantified Boolean formula inside the instance – one sweep of the
  tape per quantifier block, whose only choice is which of its block's
  variables to set, so that the moves of a round *are* the truth assignments of
  its block, followed by a deterministic check phase walking the clauses.
* **All of Karp's 21** ([Karp 1972][karp1972reducibility]): the SAT, clique,
  set, coloring, graph and number families above, closed by the two Hamilton
  circuit problems – a circuit read as a linear order of the universe, hard
  from Vertex Cover by Karp's twelve-vertex cover-testing gadget.
* **CVP, the textbook `PTIME`-complete problem**
  (`DescriptiveComplexity.CVP_PTIME_complete`; [Ladner
  1975][ladner1975circuit]): membership is an FO(LFP) definition – the problem's
  semantics *is* a least fixed point, so the rule system is the gate rules
  transcribed and the output sentence is the one a Horn program cannot write,
  “the output gate is in the true rail”. Hardness draws the unit-propagation
  circuit inside a HORN-SAT instance and reports the *failure* of Horn
  satisfiability, which keeps the circuit monotone and costs nothing, polynomial
  time being closed under complement. The stages of the fixed point are unrolled
  along the order and the two unbounded quantifiers of a round become chains of
  fan-in-two gates; what makes it work is that the *wiring*, being defined by a
  formula, may test where a literal occurs, where a fixed circuit may not.
* **PTIME by the Horn fragment**: HORN-SAT is PTIME-complete
  (`DescriptiveComplexity.HORNSAT_PTIME_complete`) by the Horn discharge and a
  Horn program for unit propagation – the P-level analogue of Cook–Levin,
  equally machine-free. REACH/UNREACH is a second worked instance of the
  fragment, and a third one of the Krom fragment:
  `DescriptiveComplexity.unreach_mem_NL` defines UNREACH by a two-literal
  program guessing the vertices from which a marked target is reachable. In
  both fragments it is the *complement* that is definable head-on, clauses
  being able to close and to reject but not to force minimality; REACH escapes
  at the Horn level through FO(LFP), and at the Krom level through `NL = coNL`
  (`DescriptiveComplexity.reach_mem_NL`).
* **Immerman–Vardi, `PTIME = FO(≤, LFP)`**
  (`DescriptiveComplexity.lfpDefinable_iff_mem_PTIME`; [Vardi
  1982][vardi1982complexity]; [Immerman 1986][immerman1986relational]): a problem is
  in polynomial time exactly when a least-fixed-point definition computes it over a
  linearly ordered universe – order-*invariantly*, since
  `DescriptiveComplexity.LFPDefinable` asks for the equivalence at every linear order.
  The class being *defined* by the Horn fragment, the content is the pair of
  translations of `DescriptiveComplexity.FixedPointHorn`, so the theorem is
  machine-free like everything else here; the machine reading is the bridge
  `DescriptiveComplexity.mem_PTIME_iff_le_dtmAccept`. The inflationary variant
  `DescriptiveComplexity.ifpDefinable_iff_mem_PTIME` is the same statement for
  FO(≤, IFP), and `DescriptiveComplexity.hornSat_hard_of_lfpDefinable` is the
  hardness discharge from the logic – a hardness proof may start from a fixed-point
  definition, where negation is free, rather than from a Horn program.
* **L by deterministic transitive closure**: REACHd – reachability along
  *forced* arcs – is complete for `DescriptiveComplexity.LOGSPACE`
  (`DescriptiveComplexity.REACHd_LOGSPACE_complete`), the class defined by FO(DTC).
  Determinism is carried by a formula rather than by a hypothesis, which is what
  lets the class be closed under reductions syntactically; and both halves of
  the completeness proof are the same observation read in opposite directions,
  the graph of a deterministic walk being a deterministic-reachability instance
  and conversely.
* **`L = coL`, cheaply** (`DescriptiveComplexity.LOGSPACE_eq_coLOGSPACE`):
  deterministic logarithmic space is closed under complement, and UNREACHd is
  complete for it. Where `NL = coNL` needs Immerman–Szelepcsényi's inductive
  counting, a *deterministic* walk has only one thing to do at each node, so
  failing to arrive is witnessed by walking until a budget runs out – and the
  budget is just a vertex, counted by its rank in the order.
* **NL by the Krom fragment and FO(TC)**: 2SAT is NL-complete
  (`DescriptiveComplexity.TwoSAT_NL_complete`) by the Krom discharge, and so is
  REACH (`DescriptiveComplexity.REACH_NL_complete`), the canonical NL-complete
  problem ([Jones 1975][jones1975space]), whose hardness is the FO(TC)
  discharge – the interpretation *is* the graph of the walk of a
  `DescriptiveComplexity.TCSpec`. Both halves of REACH's completeness pass
  through Immerman–Szelepcsényi: membership because a clausal fragment defines
  only non-reachability, hardness because SO-Krom definability has to be turned
  into an FO(TC) definition of the problem itself. UNREACH is then complete as
  well (`DescriptiveComplexity.UNREACH_NL_complete`), the two problems trading
  which half is the easy one.
* **The logarithmic-space machine model, captured**
  (`DescriptiveComplexity.mem_NL_iff_automaton`,
  `DescriptiveComplexity.mem_LOGSPACE_iff_automaton`): a problem is in `NL` exactly
  when a two-way `k`-head automaton over the structure recognizes it, and in
  `LOGSPACE` exactly when a *deterministic* one does. There is no string
  encoding anywhere: the machine reads the structure through quantifier-free
  tests of its heads, and `k` head positions are the `k · log n` bits of
  storage. The logic-to-machine half is a compiler – quantifiers are *walked*
  by a two-head sweep rather than read – and its deterministic version is the
  same machine with search in place of guessing and a step budget in place of
  an oracle: the counter is a mode above a tuple, one finite linear order with
  exactly as many values as the specification has nodes.
* **Above NP**: TAUT (DNF tautology) is coNP-complete by complementing the
  Cook–Levin discharge, and its width-three restriction 3-DNF-TAUT
  (`DescriptiveComplexity.ThreeDnfTAUT_coNP_complete`) follows the same route
  through the CNF-side reading 3-UNSAT, which is where the width promise of the
  clause-splitting reduction is still in hand (`3SATᶜ` would not do: it is a
  disjunction, since 3SAT folds the width bound into its yes-instances);
  `QBF k`, quantified Boolean formulas with `k`
  alternating blocks, is complete for the `k`-th level of the hierarchy
  ([Stockmeyer 1976][stockmeyer1976polynomial]; [Wrathall
  1976][wrathall1976complete]) by the same Tseitin discharge carrying block
  marks.
* **At PSPACE**: SUCCINCT-REACH (`DescriptiveComplexity.Problems.SuccinctReach`)
  – reachability in a transition system whose states are the truth assignments
  to marked *state variables* and whose transitions, sources and targets are
  described by three CNF formulas rather than listed – is PSPACE-complete
  (`DescriptiveComplexity.SUCCINCTREACH_PSPACE_complete`). The two halves are the
  two readings of one identification, and they mirror the Cook–Levin pair
  exactly. Membership is cheap for the structural reason that makes every
  reachability logic's image cheap: the problem *is* the syntactic image of
  SO(TC), so the specification is a transcription. Its four monadic relation
  variables are the state being walked plus the three existential witnesses –
  one per clause group – that a transitive closure cannot quantify on its own;
  two endpoint witnesses rather than one, because a walk of length zero must
  meet both endpoint conditions at the same state. Hardness Tseitin-encodes the
  three sentences of a `DescriptiveComplexity.SOTCSpec` into the three clause
  groups, reusing the semantic core of the SAT discharge unchanged
  (`DescriptiveComplexity.Tseitin.satCond_iff_gates`); what is new is that the three
  encodings are taken over the *doubled* block
  (`DescriptiveComplexity.SOBlock.double`), so that the propositional variables for
  the atoms of the block are the same elements in all three – they are exactly
  the state variables, their second copies the next-state copies. A state of
  the interpreted system is therefore an assignment of the block and nothing
  else, and the two walks correspond step by step, with no initialization or
  finalization steps to peel off.
* **At PSPACE, again**: QSAT (`DescriptiveComplexity.Problems.Qsat`) – is a fully
  quantified Boolean formula true, when the quantifier prefix is *part of the
  instance* rather than fixed by the problem? – is PSPACE-complete
  (`DescriptiveComplexity.QSAT_PSPACE_complete`; [Stockmeyer–Meyer
  1973][stockmeyer1973word]). That an instance carries its own prefix is exactly
  the step from the polynomial hierarchy to PSPACE, and it is what the semantics
  has to pay for: a position is a set of already-quantified variables together
  with a valuation, the next variable to play is the least unplayed one, and the
  game value is an inductive predicate rather than a recursion, so that it is
  defined on infinite structures too. Membership walks that game tree
  depth-first, short-circuiting so that no accumulator is needed – four relation
  variables and four transitions. Hardness is Savitch's recursive doubling
  ([Savitch 1970][savitch1970relationships]) written as an interpretation:
  reachability in at most `2 ^ m` steps, `m` the number of state variables of a
  SUCCINCT-REACH instance, unfolds into a prefix of `m` blocks `∃Z_ℓ ∀b_ℓ
  ∃(U_ℓ, V_ℓ)`, the universal bit choosing which half of the level is checked and
  a *fresh copy* of the pair receiving it – which is what keeps the matrix
  clausal, so that no Tseitin encoding is needed anywhere. Two things make the
  proof go through: the vertices of the walk are states only up to their
  restriction to the state variables, which is why `DescriptiveComplexity.Savitch`
  is stated for a relation classified into a finite type; and the prefix is a
  lexicographic comparison of static keys, so that its blocks are the sets of
  variables sharing the first three components of a key and the peeling lemmas of
  `DescriptiveComplexity.Problems.Qsat.Blocks` apply level by level.
* **Between NP and the second level**: SAT-UNSAT – is the first of two CNF
  formulas satisfiable and the second not? – is DP-complete
  (`DescriptiveComplexity.SATUNSAT_DP_complete`; [Papadimitriou & Yannakakis
  1984][papadimitriou1984complexity]). Membership is the shape of the problem
  itself; hardness runs *two* Cook–Levin discharges, one for the `Σ₁` half and
  one for the complement of the `Π₁` half, side by side into a single paired
  instance. Pairing forces a common universe, so each side's tuples are pinned
  to canonically padded ones: with the spare coordinates left free, every clause
  and variable would acquire copies and an unsatisfiable formula could blow up
  into a satisfiable one. Its restriction to clauses with at most three literals,
  3SAT-3UNSAT (`DescriptiveComplexity.Problems.SatUnsat.ThreeSat`), is DP-complete
  too (`DescriptiveComplexity.threeSatUnsat_DP_complete`): the two formulas live on
  the same universe, so the reduction from SAT to 3SAT applies to both at once.

* **Complete, but not for a class**: Digraph Isomorphism
  (`DescriptiveComplexity.Problems.DigraphIso`) – are the two marked directed
  graphs of the instance isomorphic? – is in NP by a textbook `Σ₁` guessing the bijection
  (`DescriptiveComplexity.digraphIso_mem_NP`), with no order, no counting and no
  threshold, and is conjecturally neither in P nor
  NP-complete ([Babai 2016][babai2016graph]; [Köbler, Schöning and Torán
  1993][kobler1993graph]). What it *is* complete for is its own degree
  (`DescriptiveComplexity.digraphIso_GI_complete`), which is the whole point of
  `DescriptiveComplexity.ComplexityClass.below`, and that degree lies inside NP
  (`DescriptiveComplexity.GI_subset_NP`). It is also the problem of deciding the
  very equivalence a `DescriptiveComplexity.DecisionProblem` is required to be
  invariant under: `DescriptiveComplexity.relIsoOn_iff_equiv` states the
  semantics as the existence of an equivalence between the two marked sets
  carrying one adjacency relation to the other. **DAG Isomorphism**
  (`DescriptiveComplexity.Problems.DagIso`) is a companion in that
  degree, GI-complete (`DescriptiveComplexity.dagIso_GI_complete`): hardness
  subdivides every arc *twice*, so that its direction survives as the
  difference between the two subdivision levels, and membership forgets the
  topological order the instances carry. They carry one because acyclicity is
  not first-order definable, so a reduction could not otherwise test it – the
  place where the first-order setting genuinely constrains what a problem may
  be, and where a polynomial-time reduction would simply run a cycle check.
  **Graph Isomorphism** proper – the simple-graph problem the literature names
  GI (`DescriptiveComplexity.GraphIso`) – is **GI-complete**
  (`DescriptiveComplexity.graphIso_GI_complete`): simplicity is first-order, so
  one direction only tests it, and the other is the classical digraph-to-graph
  gadget – every arc subdivided three times, each vertex carrying a lollipop
  and each tail a pendant, so that the levels are recovered from adjacency
  alone and the pendant carries the arc's direction. The degree is *defined* on
  this problem – the literature's GI is the undirected one – and the directed
  problem is complete for it too
  (`DescriptiveComplexity.digraphIso_GI_complete`,
  `DescriptiveComplexity.GI_eq_below_digraphIso`). The shared layer for
  reductions between isomorphism problems is `DescriptiveComplexity.IsoGadget`:
  it reads a marked binary relation as a
  `FirstOrder.Language.graph`-structure in its own right, so that the semantic
  condition of every problem in the degree becomes an isomorphism of the two
  sides (`DescriptiveComplexity.relIsoOn_iff_nonempty_sideEquiv`) and a gadget's
  correctness can be stated on *single* graphs instead of twice over, once per
  side. `DescriptiveComplexity.TwoCopies` is the other half of that layer: the
  vocabulary `FirstOrder.Language.twoCopies L₁` – two marks and two copies of
  every symbol of `L₁` – together with the problem
  `DescriptiveComplexity.TwoCopiesIso` asking whether the two marked
  `L₁`-structures of an instance are isomorphic. A gadget can be *doubled* – run
  relativized to each mark – only against a target of that shape, the defining
  formulas having to be given symbol by symbol; problems joining the degree from
  here on are meant to be stated over it.
  `DescriptiveComplexity.GadgetDouble` closes the layer: it doubles a gadget –
  a construction on *single* structures – by renaming its atoms to each side's
  copy and relativizing its quantifiers to that side's mark, and identifies the
  sides of the result (`DescriptiveComplexity.patSideDoubleEquiv`: the pattern
  side of the doubled gadget is the gadget on the pattern side). What a client
  then owes is `DescriptiveComplexity.IsoReflecting`, “isomorphic values come
  from isomorphic arguments”, a statement about single structures with no
  pattern/host distinction in it; the converse is free by functoriality, and
  `DescriptiveComplexity.isoReflecting_fo_reduction` turns the pair into an
  order-free reduction.

* **At RE**: FINSAT (`DescriptiveComplexity.Problems.FinSat`) – does a
  first-order sentence, encoded as a finite structure, have a *finite* model? –
  is RE-complete (`DescriptiveComplexity.FINSAT_RE_complete`), which is
  Trakhtenbrot's theorem in the logical form. FINSAT is the syntactic image of
  `∃SO[new]` exactly as SAT is that of `Σ₁`: a certificate is “a finite
  extension of the universe plus relations on it satisfying a fixed first-order
  kernel”, a finite model is “a finite universe plus relations on it satisfying
  a given first-order sentence”, and the reduction translates the first into the
  second. Two decisions carry the encoding: the instance is a parse DAG **in
  negation normal form**, so that the value of a node is monotone in its
  children and satisfaction is a least fixed point rather than a well-founded
  recursion on a decoded parse tree – there is no decoding, the symbols of the
  encoded sentence being elements of the instance – and its ∧/∨ nodes are
  **n-ary**, so that the unbounded conjunctions of the reduction are single
  nodes. The encoded sentence carries its own quantifiers, so the reduction
  needs no context tuples, and its vocabulary is *only* the relation variables of
  the block: `old` and the symbols of the source are translated away into
  disjunctions indexed by the tuples the interpretation's own formulas select.
  The source vocabulary is relational, as every vocabulary of a
  `DescriptiveComplexity.DecisionProblem` is.

  The **halting problem** (`DescriptiveComplexity.HALT`) is the same machine data
  as the NP and PSPACE bridges with *both* bounds dropped: the tape is an
  unbounded strip of pages, each a copy of the instance's positions, so no
  arithmetic enters the model and the input needs no placement. It is in RE
  (`DescriptiveComplexity.halt_mem_RE`) because a run – finite, but bounded by no
  function of the instance – is exactly what value invention guesses; and since
  FINSAT is already RE-hard, that yields
  `DescriptiveComplexity.halt_le_finsat` at once: the halting problem
  first-order-reduces to finite satisfiability, which is Trakhtenbrot's theorem in
  the form it is usually stated. RE-*hardness* of `HALT`
  (`DescriptiveComplexity.halt_RE_hard`, whence
  `DescriptiveComplexity.halt_RE_complete`) is the machine bridge: the
  reduction draws a **fixed** simulating machine – its states, symbols and
  transitions are tags, free at every instance size – and spells the
  instance's own relation tables as a chain of one-bit `comp` frames on the
  initial tape, folded at run time into the one number that a semi-decision
  code – named by `Turing.ToPartrec.Code.exists_code`, never built – decodes
  back into the instance. The simulation of the code model on one unbounded
  tape is a string-rewriting argument against the same configuration-word
  layer the PCP reduction uses, so the tape-function bookkeeping is paid for
  once (`DescriptiveComplexity.Problems.Machine.HaltHard`).

  **Post's correspondence problem** (`DescriptiveComplexity.PCP`,
  [Post 1946][post1946variant]) has the same membership half
  (`DescriptiveComplexity.pcp_mem_RE`, whence
  `DescriptiveComplexity.pcp_le_finsat`): a match is a nonempty sequence of
  marked dominoes whose top words and bottom words have the same concatenation,
  the words of a domino being its letters read in the order the instance
  carries on their positions. Its certificate
  is a *sequence* rather than a structure, and the common word it spells is
  **never invented**: its letters are indexed by the pairs (slot, position of
  the word sitting there) in lexicographic order, once for each of the two
  parses, and what the certificate carries is a **matching** between the two
  index lists. A first-order kernel can ask of a relation variable only that it
  land in the two parses, be defined everywhere on both, reflect the two orders
  and preserve letters, and that is already enough
  (`DescriptiveComplexity.Pcp.forall₂_of_matching`): such a relation pairs the
  entries of two strictly sorted lists index by index, so the two
  concatenations agree letter by letter.

  Being a sequence is also why `PCP` is not a second syntactic image:
  RE-*hardness* is the classical computation-history construction
  (`DescriptiveComplexity.halt_ordered_fo_reduction_pcp`). A `HALT` instance
  carries its transitions as elements, so the interpretation emits one
  decorated domino per transition-attribute tuple – the words are data, read
  off one shared table – plus a start domino spelling the initial
  configuration, and a match is exactly a halting derivation of the machine's
  rewriting system. With `HALT` RE-hard this makes PCP **RE-complete**
  (`DescriptiveComplexity.pcp_RE_complete`) and Post's problem undecidable
  (`DescriptiveComplexity.pcp_not_computable`).

  **CODEHALT** (`DescriptiveComplexity.Problems.CodeHalt`) – does the
  `Nat.Partrec.Code` drawn as the syntax tree of the instance halt on `0`? – is
  **RE-complete** (`DescriptiveComplexity.codehalt_RE_complete`), and its
  hardness proof is general enough to give the identity of the class with its
  machine reading: `DescriptiveComplexity.mem_RE_iff_rePred`, a problem is in
  RE exactly when its concrete instances are semi-decidable. The reduction
  writes the instance *as a program*: the root of the drawn code is
  `comp cP (pair numeral nest)`, where `cP` is a code semi-deciding the source
  problem – supplied by `Nat.Partrec.Code.exists_code`, never built – and the
  rest is a constant that first-order formulas can draw. Since every branch is
  evaluated at input `0`, a constant is a tree of `pair`, `succ` and `zero`
  nodes, so a bit of the input instance is *one node*, and the table is nested
  by coordinate rather than numbered in a mixed radix: each level of the nest
  is then a plain walk of the input order, which is what a first-order guard
  can describe, and no arithmetic on positions appears anywhere. The two
  shared leaves `succ` and `zero` let a bit be read as an *edge* of the
  drawing rather than as a mark, so every element has exactly one constructor
  and the drawing is well formed by inspection. Three headlines come out of
  the one construction: RE-completeness of `CODEHALT`, `RE = REPred`, and –
  with Post's theorem and the undecidability of `CODEHALT` –
  `DescriptiveComplexity.RE_ne_coRE`.

  **Hilbert's tenth problem** (`DescriptiveComplexity.HILBERT10`,
  `DescriptiveComplexity.Problems.Hilbert10`) – does a system of Diophantine
  equations have a solution in the natural numbers? – is **RE-complete**
  (`DescriptiveComplexity.hilbert10_RE_complete`) and therefore undecidable
  (`DescriptiveComplexity.hilbert10_not_computable`), the negative answer of
  [Matiyasevich 1970][matiyasevich1970enumerable]. An instance lists equations
  `x = 1`, `x + y = z`, and `x * y = z` between its elements, the unknowns.
  Membership (`DescriptiveComplexity.hilbert10_mem_RE`) invents a numeral
  segment holding the values of a solution, with an addition and a
  multiplication table that a recurrence along the successor keeps inside
  the true operations. The hardness
  reduction is first-order, order-free, and of dimension one, from the
  variant of CODEHALT whose instances are well-formed trees
  (`DescriptiveComplexity.WFCODEHALT`, RE-hard by the construction above): it
  gives every node an unknown for the number of the code the node draws, and
  writes at each node a fixed system saying that this number has the
  constructor of the node's mark and the numbers of its children as
  arguments, and at the root one more saying that the number is that of a
  code halting on `0`. The last system is the only place a computation is
  turned into equations, and it is the same at every instance: the halting
  codes are recursively enumerable, hence Diophantine
  (`DescriptiveComplexity.rePred_dioph`, in
  `DescriptiveComplexity.Diophantine`). That theorem is proved here on top of
  Mathlib's `Dioph.pow_dioph`, with the bounded universal quantifier of
  [Davis, Putnam, and Robinson 1961][davis1961decision] eliminated by the
  Chinese remainder theorem as in [Davis 1973][davis1973hilbert]
  (`DescriptiveComplexity.forall_lt_dioph`).

## Worked examples

* `DescriptiveComplexity.Examples` – tutorial-style, domain-specific
  walkthroughs of the full recipe (vocabulary → semantics → invariance →
  membership → hardness → completeness): Boolean conjunctive queries –
  evaluation and containment, both NP-complete via Chandra–Merlin
  ([Chandra & Merlin 1977][chandra1977optimal]) – and crawling a graph under a
  budget.
-/

@[expose] public section
