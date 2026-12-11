/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Computability.PcpComplete
public import DescriptiveComplexity.Computability.Hilbert10Hard
public import DescriptiveComplexity.Decidable
import DescriptiveComplexity.Computability.Reduction

/-!
# R is decidability

The class `DescriptiveComplexity.R` of `DescriptiveComplexity.Decidable` is
defined with no machine, as the intersection of RE and co-RE. This file reads
it through Mathlib's computability layer.

## Main results

* `DescriptiveComplexity.mem_R_iff_computablePred` – a problem over a presented
  vocabulary is in R exactly when the set of its concrete instances has a
  computable characteristic function: `DescriptiveComplexity.mem_RE_iff_rePred`
  on each side, and Post's theorem.
* `DescriptiveComplexity.R_ne_RE` and `DescriptiveComplexity.R_ne_coRE` – the
  inclusions are strict, witnessed by `DescriptiveComplexity.CODEHALT` and its
  complement.
* `DescriptiveComplexity.not_mem_R_of_RE_hard` and
  `DescriptiveComplexity.not_mem_R_of_coRE_hard` – a problem hard for RE, or for
  co-RE, is not decidable. Undecidability is thus a statement about a class of
  the library, the same for both sides, and the catalog's RE-complete problems
  are instances (`DescriptiveComplexity.finsat_not_mem_R`,
  `DescriptiveComplexity.halt_not_mem_R`, `DescriptiveComplexity.pcp_not_mem_R`,
  `DescriptiveComplexity.hilbert10_not_mem_R`).

The two hardness statements take a presentation of the vocabulary
(`FirstOrder.Language.FinVocab`), as
`DescriptiveComplexity.not_computablePred_of_RE_hard` does: they are proved
through the computable reading, a first-order reduction with a definable domain
being a computable many-one reduction of the concrete instances.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language

variable {L : Language.{0, 0}}

/-! ### R is decidability -/

/-- **R is exactly the decidable properties of finite structures.** A problem
and its complement are both `∃SO[new]`-definable exactly when the set of the
problem's concrete instances has a computable characteristic function: this is
`DescriptiveComplexity.mem_RE_iff_rePred` on each side, and Post's theorem. -/
theorem mem_R_iff_computablePred [L.IsRelational] (V : FinVocab L) (P : DecisionProblem L) :
    P ∈ R ↔ ComputablePred (P.toPred V) := by
  rw [ComputablePred.computable_iff_re_compl_re']
  exact and_congr (mem_RE_iff_rePred V P) (mem_RE_iff_rePred V Pᶜ)

/-- **CODEHALT is not decidable.** -/
theorem codehalt_not_mem_R : ¬(CODEHALT ∈ R) :=
  fun h => not_computablePred_codehalt ((mem_R_iff_computablePred codeVocab CODEHALT).mp h)

/-- **`R ≠ RE`**: the halting problem `DescriptiveComplexity.CODEHALT` is
recursively enumerable and not decidable. -/
theorem R_ne_RE : R ≠ RE :=
  fun h => codehalt_not_mem_R (h ▸ codehalt_mem_RE)

/-- **`R ≠ co-RE`**: the complement of the halting problem is in co-RE and not
decidable. -/
theorem R_ne_coRE : R ≠ coRE := by
  intro h
  have h1 : CODEHALTᶜ ∈ coRE := by
    change CODEHALTᶜᶜ ∈ RE
    rw [DecisionProblem.compl_compl]
    exact codehalt_mem_RE
  exact codehalt_not_mem_R ((compl_mem_R_iff CODEHALT).mp (h ▸ h1))

/-! ### Hard problems are not decidable -/

/-- **An RE-hard problem is not decidable**: it is not in R.
`DescriptiveComplexity.not_computablePred_of_RE_hard`, read through
`DescriptiveComplexity.mem_R_iff_computablePred`. -/
theorem not_mem_R_of_RE_hard [L.IsRelational] {P : DecisionProblem L} (hP : RE.Hard P)
    (V : FinVocab L) : ¬(P ∈ R) :=
  fun h => not_computablePred_of_RE_hard hP V ((mem_R_iff_computablePred V P).mp h)

/-- **A co-RE-hard problem is not decidable**: the complement of the halting
problem reduces to it, and is no more decidable than the halting problem. -/
theorem not_mem_R_of_coRE_hard [L.IsRelational] {P : DecisionProblem L} (hP : coRE.Hard P)
    (V : FinVocab L) : ¬(P ∈ R) := by
  intro h
  have hc : CODEHALTᶜ ∈ coRE := by
    change CODEHALTᶜᶜ ∈ RE
    rw [DecisionProblem.compl_compl]
    exact codehalt_mem_RE
  obtain ⟨f⟩ := (cofinalHard_iff _ P).mp hP CODEHALTᶜ hc
  refine not_computablePred_of_relOrderedReduction f codeVocab V ?_
    ((mem_R_iff_computablePred V P).mp h)
  intro hcomp
  exact codehalt_not_mem_R ((compl_mem_R_iff CODEHALT).mp
    ((mem_R_iff_computablePred codeVocab CODEHALTᶜ).mpr hcomp))

/-- A problem whose complement is RE-hard is not decidable. -/
theorem not_mem_R_of_compl_RE_hard [L.IsRelational] {P : DecisionProblem L} (hP : RE.Hard Pᶜ)
    (V : FinVocab L) : ¬(P ∈ R) :=
  fun h => not_mem_R_of_RE_hard hP V ((compl_mem_R_iff P).mpr h)

/-! ### The catalog -/

/-- **Finite satisfiability is not decidable** (Trakhtenbrot's theorem, as a
statement about R). -/
theorem finsat_not_mem_R : ¬(FINSAT ∈ R) :=
  not_mem_R_of_RE_hard finsat_RE_hard finsatVocab

/-- **The halting problem of Turing machines is not decidable.** -/
theorem halt_not_mem_R : ¬(HALT ∈ R) :=
  not_mem_R_of_RE_hard halt_RE_hard turingVocab

/-- **Post's correspondence problem is not decidable.** -/
theorem pcp_not_mem_R (V : FinVocab Language.pcp) : ¬(PCP ∈ R) :=
  not_mem_R_of_RE_hard pcp_RE_hard V

/-- **Hilbert's tenth problem is not decidable.** -/
theorem hilbert10_not_mem_R : ¬(HILBERT10 ∈ R) :=
  not_mem_R_of_RE_hard hilbert10_RE_hard diophVocab

end DescriptiveComplexity
