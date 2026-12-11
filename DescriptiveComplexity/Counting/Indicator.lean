/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.DecisionClasses
public import DescriptiveComplexity.Problems.CircuitNumber
public import DescriptiveComplexity.FixedPointHorn

/-!
# The indicator of a problem: PTIME as the supports of FP, and `PTIME ⊆ UP`

The indicator of a decision problem (`DescriptiveComplexity.DecisionProblem.indicator`)
is the counting problem worth `1` on the yes-instances and `0` elsewhere. That
of a problem of PTIME is in FP (`DescriptiveComplexity.indicator_mem_FP`): a
definition in FO(LFP) is one in QFO(LFP), its output formula read as a term.
As FP is inside `#P` (`DescriptiveComplexity.FP_subset_sharpP`), the indicator
is then the number of witnesses of an existential second-order sentence, a
number that is at most one and is one exactly on the yes-instances:
`DescriptiveComplexity.PTIME_subset_UP`.

Conversely the support of a problem of FP is in PTIME, so PTIME is exactly the
class of the supports of FP (`DescriptiveComplexity.mem_PTIME_iff_exists_FP_support`),
as NP is that of the supports of `#P`: the inclusion `FP ⊆ #P` of counting
classes becomes `PTIME ⊆ NP` under “is the count nonzero”.

The inclusion is immediate for machines, a deterministic machine having one
run. It is not for the logic, where a problem of PTIME is defined by a least
fixed point and a guessed fixed point need not be the least one; the witness
that is unique is the stage comparison
(`DescriptiveComplexity.StageComparison`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

variable {L : Language.{0, 0}} [L.IsRelational]

open Classical in
/-- **The indicator of a decision problem**: `1` on the yes-instances, `0` on
the others. -/
noncomputable def DecisionProblem.indicator (P : DecisionProblem L) : CountingProblem L where
  Count := fun A _ => if P A then 1 else 0
  iso_invariant := fun e => if_congr (P.iso_invariant e) rfl rfl

open Classical in
theorem DecisionProblem.indicator_apply (P : DecisionProblem L) (A : Type) [L.Structure A] :
    P.indicator A = if P A then 1 else 0 :=
  rfl

/-- **The indicator of a problem of PTIME is in FP**: the output formula of a
definition in FO(LFP), read as a term. -/
theorem indicator_mem_FP {P : DecisionProblem L} (h : P ∈ PTIME) : P.indicator ∈ FP := by
  obtain ⟨d, hd⟩ := (lfpDefinable_iff_mem_PTIME P).mpr h
  refine ⟨⟨d.B, d.k, d.rules, .ind d.out⟩, fun A _ _ _ _ => ?_⟩
  classical
  rw [DecisionProblem.indicator_apply]
  exact if_congr (hd A) rfl rfl

/-- **PTIME is the class of the supports of FP**, as NP is that of the
supports of `#P` (`DescriptiveComplexity.mem_NP_iff_exists_sharpP_support`):
asking whether a count is nonzero takes FP to PTIME and `#P` to NP. -/
theorem mem_PTIME_iff_exists_FP_support (P : DecisionProblem L) :
    P ∈ PTIME ↔ ∃ C : CountingProblem L, C ∈ FP ∧
      ∀ (A : Type) [L.Structure A] [Finite A] [Nonempty A], C.support A ↔ P A := by
  constructor
  · intro h
    refine ⟨P.indicator, indicator_mem_FP h, fun A _ _ _ => ?_⟩
    rw [CountingProblem.support_iff, DecisionProblem.indicator_apply]
    by_cases hP : P A <;> simp [hP]
  · rintro ⟨C, hC, hCP⟩
    obtain ⟨d, hd⟩ := (lfpDefinable_iff_mem_PTIME _).mpr (support_mem_PTIME_of_mem_FP hC)
    exact (lfpDefinable_iff_mem_PTIME P).mp ⟨d, fun A _ _ _ _ => (hCP A).symm.trans (hd A)⟩

/-- **`PTIME ⊆ UP`**: the indicator of a problem of PTIME is a number of
witnesses. -/
theorem PTIME_subset_UP : PTIME ⊆ UP := fun L _ P h => by
  have hI := FP_subset_sharpP (indicator_mem_FP h)
  refine mem_countClass_of_sharpP hI hI fun A _ _ _ => ?_
  rw [DecisionProblem.indicator_apply]
  by_cases hP : P A <;> simp [hP]

end DescriptiveComplexity
