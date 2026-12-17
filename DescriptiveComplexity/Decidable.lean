/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.RecursivelyEnumerable
public import DescriptiveComplexity.Exponential.Iterated
public import DescriptiveComplexity.Difference
public import DescriptiveComplexity.Counting.DecisionClasses
public import DescriptiveComplexity.Problems.GraphIso.Defs
public import DescriptiveComplexity.DetLogSpace
import DescriptiveComplexity.SecondOrderNewExpInvent
import DescriptiveComplexity.Counting.UpperBounds
import DescriptiveComplexity.PSpaceHierarchy
import DescriptiveComplexity.Problems.TwoSat

/-!
# The decidable problems: R = RE ∩ co-RE

The class `DescriptiveComplexity.R` of the *decidable* (recursive) problems,
defined with no machine: a problem is in it when both the problem and its
complement are definable in `∃SO[new]`, i.e., when it is in
`DescriptiveComplexity.RE` and in `DescriptiveComplexity.coRE`. That this is
decidability in Mathlib's sense is Post's theorem, proved where the class meets
the computability layer (`DescriptiveComplexity.mem_R_iff_computablePred`, in
`DescriptiveComplexity.Computability.Decidable`).

## The classes of the library are decidable

Value invention reaches the exponential classes with no machine either: a
problem that is recursively enumerable over an exponential expansion is
recursively enumerable, the points of the expansion being invented values
(`DescriptiveComplexity.RE_exp_subset_RE`). Polynomial space is
nondeterministic logarithmic space over an expansion
(`DescriptiveComplexity.PSPACE_subset_NL_exp`), so
`DescriptiveComplexity.PSPACE_subset_RE`; exponential space is polynomial space
over an expansion, so `DescriptiveComplexity.EXPSPACE_subset_RE`; and EXPSPACE
is closed under complement, so `DescriptiveComplexity.EXPSPACE_subset_R`. The
same argument, repeated, gives the `k`-fold exponential classes
(`DescriptiveComplexity.KEXPSPACE_subset_R`), and so their union
(`DescriptiveComplexity.ELEMENTARY_subset_R`). Every other class of the
hierarchy follows by the inclusions already proved, from
`DescriptiveComplexity.NEXPTIME_subset_R` down to
`DescriptiveComplexity.LOGSPACE_subset_R`, the decision classes defined by
counting included (`DescriptiveComplexity.PP_subset_R`), since they are inside
PSPACE.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language

variable {L : Language.{0, 0}}

/-! ### The class -/

/-- **The class R** of the decidable problems: the problems that are
recursively enumerable together with their complement, i.e., the intersection
of `DescriptiveComplexity.RE` and `DescriptiveComplexity.coRE`. Closure under
first-order reductions is inherited from RE, since a reduction complements
(`DescriptiveComplexity.FOReduction.compl`); hardness is cofinal, as for every
class defined by its members. -/
noncomputable def R : ComplexityClass :=
  .ofMem (fun P => P ∈ RE ∧ P ∈ coRE)
    (fun f h => ⟨RE.mem_of_foReduction f h.1, coRE.mem_of_foReduction f h.2⟩)
    (fun f h => ⟨RE.mem_of_orderedReduction f h.1, coRE.mem_of_orderedReduction f h.2⟩)
    (fun h => and_congr (RE.mem_congr_finite h) (coRE.mem_congr_finite h))

@[simp]
theorem mem_R_iff [L.IsRelational] (P : DecisionProblem L) : P ∈ R ↔ P ∈ RE ∧ P ∈ coRE :=
  Iff.rfl

/-- `R ⊆ RE`: a decidable problem is recursively enumerable. -/
theorem R_subset_RE : R ⊆ RE :=
  fun _ _ _ h => h.1

/-- `R ⊆ coRE`: the complement of a decidable problem is recursively
enumerable. -/
theorem R_subset_coRE : R ⊆ coRE :=
  fun _ _ _ h => h.2

/-- **R is closed under complement.** -/
@[simp]
theorem compl_mem_R_iff [L.IsRelational] (P : DecisionProblem L) : Pᶜ ∈ R ↔ P ∈ R := by
  refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
  · have h2 : Pᶜᶜ ∈ RE := h.2
    rwa [DecisionProblem.compl_compl] at h2
  · change Pᶜᶜ ∈ RE
    rw [DecisionProblem.compl_compl]
    exact h.1

/-- **`R = co-R`**: the class of the decidable problems is its own
complement. -/
theorem R_eq_coR : R = R.compl := by
  refine ComplexityClass.ext (fun P => (compl_mem_R_iff P).symm) fun P => ?_
  constructor
  · intro h L' _ S hS L'' _ Q hQ
    exact h S hS Q ((compl_mem_R_iff Q).mp hQ)
  · intro h L' _ S hS L'' _ Q hQ
    exact h S hS Q ((compl_mem_R_iff Q).mpr hQ)

/-! ### The exponential classes -/

/-- **`PSPACE ⊆ RE`**: polynomial space is nondeterministic logarithmic space
over an exponential expansion, and value invention absorbs the expansion. -/
theorem PSPACE_subset_RE : PSPACE ⊆ RE :=
  fun _ _ _ h => RE_exp_subset_RE
    (ComplexityClass.exp_mono (fun _ _ _ h' => NP_subset_RE (NL_subset_NP h'))
      (PSPACE_subset_NL_exp h))

/-- **`EXPSPACE ⊆ RE`**: exponential space is polynomial space over an
exponential expansion. -/
theorem EXPSPACE_subset_RE : EXPSPACE ⊆ RE := by
  rw [EXPSPACE_eq_PSPACE_exp]
  exact fun _ _ _ h => RE_exp_subset_RE (ComplexityClass.exp_mono PSPACE_subset_RE h)

/-- **`EXPSPACE ⊆ R`**: EXPSPACE is recursively enumerable and closed under
complement. -/
theorem EXPSPACE_subset_R : EXPSPACE ⊆ R :=
  fun _ _ P h => ⟨EXPSPACE_subset_RE h, EXPSPACE_subset_RE ((mem_EXPSPACE_compl_iff P).mpr h)⟩

/-! ### The `k`-fold exponential classes -/

/-- **`k`-EXPSPACE ⊆ RE**: one more expansion stays recursively enumerable. -/
theorem KEXPSPACE_subset_RE : ∀ k : ℕ, KEXPSPACE k ⊆ RE
  | 0 => PSPACE_subset_RE
  | k + 1 => fun _ _ _ h => RE_exp_subset_RE (ComplexityClass.exp_mono (KEXPSPACE_subset_RE k) h)

/-- **`k`-EXPSPACE ⊆ R**, for every `k`: it is recursively enumerable and closed under
complement. -/
theorem KEXPSPACE_subset_R (k : ℕ) : KEXPSPACE k ⊆ R :=
  fun _ _ P h => ⟨KEXPSPACE_subset_RE k h,
    KEXPSPACE_subset_RE k ((mem_KEXPSPACE_compl_iff k P).mpr h)⟩

/-- **`k`-NEXPTIME ⊆ R**, for every `k`. -/
theorem KNEXPTIME_subset_R (k : ℕ) : KNEXPTIME k ⊆ R :=
  fun _ _ _ h => KEXPSPACE_subset_R k (KNEXPTIME_subset_KEXPSPACE k h)

/-- **`k`-EXPTIME ⊆ R**, for every `k`. -/
theorem KEXPTIME_subset_R (k : ℕ) : KEXPTIME k ⊆ R :=
  fun _ _ _ h => KEXPSPACE_subset_R k (KEXPTIME_subset_KEXPSPACE k h)

/-- **ELEMENTARY ⊆ R**. -/
theorem ELEMENTARY_subset_R : ELEMENTARY ⊆ R :=
  fun _ _ _ ⟨k, h⟩ => KEXPTIME_subset_R k h

/-! ### The single exponential classes -/

/-- **`NEXPTIME ⊆ R`**. -/
theorem NEXPTIME_subset_R : NEXPTIME ⊆ R :=
  fun _ _ _ h => EXPSPACE_subset_R (NEXPTIME_subset_EXPSPACE h)

/-- **`coNEXPTIME ⊆ R`**, since R is closed under complement. -/
theorem coNEXPTIME_subset_R : coNEXPTIME ⊆ R :=
  fun _ _ P h => (compl_mem_R_iff P).mp (NEXPTIME_subset_R h)

/-- **`EXPTIME ⊆ R`**. -/
theorem EXPTIME_subset_R : EXPTIME ⊆ R :=
  fun _ _ _ h => EXPSPACE_subset_R (EXPTIME_subset_EXPSPACE h)

/-! ### The classes below -/

/-- **`PSPACE ⊆ R`**. -/
theorem PSPACE_subset_R : PSPACE ⊆ R :=
  fun _ _ _ h => EXPTIME_subset_R (PSPACE_subset_EXPTIME h)

/-- Every `Σₖᵖ` level of the polynomial hierarchy is decidable. -/
theorem sigmaP_subset_R (k : ℕ) : SigmaP k ⊆ R :=
  fun _ _ _ h => PSPACE_subset_R (sigmaP_subset_PSPACE k h)

/-- Every `Πₖᵖ` level of the polynomial hierarchy is decidable. -/
theorem piP_subset_R (k : ℕ) : PiP k ⊆ R :=
  fun _ _ _ h => PSPACE_subset_R (piP_subset_PSPACE k h)

/-- **`PH ⊆ R`**. -/
theorem PH_subset_R : PH ⊆ R :=
  fun _ _ _ h => PSPACE_subset_R (PH_subset_PSPACE h)

/-- **`PTIME ⊆ R`**. -/
theorem PTIME_subset_R : PTIME ⊆ R := sigmaP_subset_R 0

/-- **`NP ⊆ R`**. -/
theorem NP_subset_R : NP ⊆ R := sigmaP_subset_R 1

/-- **`coNP ⊆ R`**. -/
theorem coNP_subset_R : coNP ⊆ R := piP_subset_R 1

/-- **`DP ⊆ R`**. -/
theorem DP_subset_R : DP ⊆ R :=
  fun _ _ _ h => sigmaP_subset_R 2 (DP_subset_sigmaP_two h)

/-- **`NL ⊆ R`**. -/
theorem NL_subset_R : NL ⊆ R :=
  fun _ _ _ h => PTIME_subset_R (NL_subset_PTIME h)

/-- **`LOGSPACE ⊆ R`**. -/
theorem LOGSPACE_subset_R : LOGSPACE ⊆ R :=
  fun _ _ _ h => PTIME_subset_R (LOGSPACE_subset_PTIME h)

/-- **`UP ⊆ R`**. -/
theorem UP_subset_R : UP ⊆ R :=
  fun _ _ _ h => NP_subset_R (UP_subset_NP h)

/-- **`PP ⊆ R`**. -/
theorem PP_subset_R : PP ⊆ R :=
  fun _ _ _ h => PSPACE_subset_R (PP_subset_PSPACE h)

/-- **`C₌P ⊆ R`**. -/
theorem CeqP_subset_R : CeqP ⊆ R :=
  fun _ _ _ h => PSPACE_subset_R (CeqP_subset_PSPACE h)

/-- **`⊕P ⊆ R`**. -/
theorem parityP_subset_R : ParityP ⊆ R :=
  fun _ _ _ h => PSPACE_subset_R (parityP_subset_PSPACE h)

/-- **`Mod_k P ⊆ R`**, for every `k`. -/
theorem modP_subset_R (k : ℕ) : ModP k ⊆ R :=
  fun _ _ _ h => PSPACE_subset_R (modP_subset_PSPACE k h)

/-- The problems reducible to graph isomorphism are decidable. -/
theorem GI_subset_R : GI ⊆ R :=
  fun _ _ _ h => NP_subset_R (GI_subset_NP h)

end DescriptiveComplexity
