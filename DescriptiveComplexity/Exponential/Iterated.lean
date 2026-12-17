/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Exponential.Inclusions
import DescriptiveComplexity.Problems.HornSat
import all DescriptiveComplexity.Exponential.Inclusions

/-!
# The `k`-fold exponential classes

`DescriptiveComplexity.ComplexityClass.exp` reads a class over an exponential expansion of the
instance, and applies to any class, the exponential ones included: an expansion of an expansion has
a doubly exponential universe. Iterating it `k` times
(`DescriptiveComplexity.ComplexityClass.iterExp`) from PTIME, NP, and PSPACE gives

* `DescriptiveComplexity.KEXPTIME`, deterministic time bounded by a tower of `k` exponentials over a
  polynomial: `PTIME` for `k = 0`, `EXPTIME` for `k = 1`, 2EXPTIME for `k = 2`;
* `DescriptiveComplexity.KNEXPTIME`, the same for nondeterministic time, from `NP` and `NEXPTIME`;
* `DescriptiveComplexity.KEXPSPACE`, the same for space, from `PSPACE` and `EXPSPACE`.

As in `DescriptiveComplexity.Exponential.Inclusions`, everything is inherited from the polynomial
level. The classes form one chain,
`KEXPTIME k ⊆ KNEXPTIME k ⊆ KEXPSPACE k ⊆ KEXPTIME (k + 1)`, the deterministic time classes and the
space classes are closed under complement, and all of them are decidable
(`DescriptiveComplexity.KEXPSPACE_subset_R`, in `DescriptiveComplexity.Decidable`).

Their union is `DescriptiveComplexity.ELEMENTARY`, defined from the levels as
`DescriptiveComplexity.PH` is from those of the polynomial hierarchy. It is closed under complement,
and one more exponential does not leave it (`DescriptiveComplexity.ELEMENTARY_exp_subset`).

## What is not proved

From `k = 2` on, no machine model is matched against these definitions, and no problem is proved
complete: the classes are the succinct-instance forms of the ones below them, which is the classical
reading of them, and not a theorem here.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language

variable {L : Language.{0, 0}} [L.IsRelational]

/-! ### Iterating the exponential of a class -/

namespace ComplexityClass

/-- **The `k`-fold exponential of a complexity class**: the class read over `k` successive
exponential expansions of the instance. -/
noncomputable def iterExp (C : ComplexityClass) : ℕ → ComplexityClass
  | 0 => C
  | k + 1 => (C.iterExp k).exp

@[simp]
theorem iterExp_zero (C : ComplexityClass) : C.iterExp 0 = C := rfl

theorem iterExp_succ (C : ComplexityClass) (k : ℕ) : C.iterExp (k + 1) = (C.iterExp k).exp := rfl

/-- Membership in a `k + 1`-fold exponential class: an exponential expansion turns the problem into
one of the `k`-fold exponential class. -/
theorem mem_iterExp_succ (C : ComplexityClass) (k : ℕ) (P : DecisionProblem L) :
    P ∈ C.iterExp (k + 1) ↔ ExpDefinable (C.iterExp k) P :=
  Iff.rfl

/-- The first of the `k + 1` exponentials can be taken on the class instead. -/
theorem iterExp_succ_eq (C : ComplexityClass) : ∀ k : ℕ, C.iterExp (k + 1) = C.exp.iterExp k
  | 0 => rfl
  | k + 1 => congrArg exp (C.iterExp_succ_eq k)

/-- The `k`-fold exponential is monotone. -/
theorem iterExp_mono {C D : ComplexityClass} (h : C ⊆ D) : ∀ k : ℕ, C.iterExp k ⊆ D.iterExp k
  | 0 => h
  | k + 1 => exp_mono (iterExp_mono h k)

/-- The `k`-fold exponential commutes with complementation. -/
theorem iterExp_compl (C : ComplexityClass) : ∀ k : ℕ, C.compl.iterExp k = (C.iterExp k).compl
  | 0 => rfl
  | k + 1 => (congrArg exp (C.iterExp_compl k)).trans (exp_compl _)

end ComplexityClass

/-! ### The three families -/

/-- **The class `k`-EXPTIME**: polynomial time read over `k` successive exponential expansions. -/
noncomputable def KEXPTIME (k : ℕ) : ComplexityClass := PTIME.iterExp k

/-- **The class `k`-NEXPTIME**: NP read over `k` successive exponential expansions. -/
noncomputable def KNEXPTIME (k : ℕ) : ComplexityClass := NP.iterExp k

/-- **The class `k`-EXPSPACE**: polynomial space read over `k` successive exponential
expansions. -/
noncomputable def KEXPSPACE (k : ℕ) : ComplexityClass := PSPACE.iterExp k

@[simp]
theorem KEXPTIME_zero : KEXPTIME 0 = PTIME := rfl

@[simp]
theorem KNEXPTIME_zero : KNEXPTIME 0 = NP := rfl

@[simp]
theorem KEXPSPACE_zero : KEXPSPACE 0 = PSPACE := rfl

@[simp]
theorem KEXPTIME_one : KEXPTIME 1 = EXPTIME := EXPTIME_eq_PTIME_exp.symm

@[simp]
theorem KNEXPTIME_one : KNEXPTIME 1 = NEXPTIME := rfl

@[simp]
theorem KEXPSPACE_one : KEXPSPACE 1 = EXPSPACE := EXPSPACE_eq_PSPACE_exp.symm

/-- `k`-EXPTIME, from EXPTIME. -/
theorem KEXPTIME_succ_eq (k : ℕ) : KEXPTIME (k + 1) = EXPTIME.iterExp k := by
  rw [KEXPTIME, ComplexityClass.iterExp_succ_eq, EXPTIME_eq_PTIME_exp]

/-! ### The chain of inclusions -/

/-- **`k`-EXPTIME ⊆ `k`-NEXPTIME**. -/
theorem KEXPTIME_subset_KNEXPTIME (k : ℕ) : KEXPTIME k ⊆ KNEXPTIME k :=
  ComplexityClass.iterExp_mono PTIME_subset_NP k

/-- **`k`-NEXPTIME ⊆ `k`-EXPSPACE**. -/
theorem KNEXPTIME_subset_KEXPSPACE (k : ℕ) : KNEXPTIME k ⊆ KEXPSPACE k :=
  ComplexityClass.iterExp_mono NP_subset_PSPACE k

/-- **`k`-EXPSPACE ⊆ `(k + 1)`-EXPTIME**. -/
theorem KEXPSPACE_subset_KEXPTIME_succ (k : ℕ) : KEXPSPACE k ⊆ KEXPTIME (k + 1) := by
  rw [KEXPTIME_succ_eq]
  exact ComplexityClass.iterExp_mono PSPACE_subset_EXPTIME k

/-- **`k`-EXPTIME ⊆ `k`-EXPSPACE**. -/
theorem KEXPTIME_subset_KEXPSPACE (k : ℕ) : KEXPTIME k ⊆ KEXPSPACE k :=
  fun _ _ _ h => KNEXPTIME_subset_KEXPSPACE k (KEXPTIME_subset_KNEXPTIME k h)

/-- The deterministic time classes grow with the number of exponentials. -/
theorem KEXPTIME_mono {k l : ℕ} (h : k ≤ l) : KEXPTIME k ⊆ KEXPTIME l := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | step _ ih =>
    exact fun _ _ _ h => KEXPSPACE_subset_KEXPTIME_succ _ (KEXPTIME_subset_KEXPSPACE _ (ih h))

/-- The space classes grow with the number of exponentials. -/
theorem KEXPSPACE_mono {k l : ℕ} (h : k ≤ l) : KEXPSPACE k ⊆ KEXPSPACE l := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | step _ ih =>
    exact fun _ _ _ h => KEXPTIME_subset_KEXPSPACE _ (KEXPSPACE_subset_KEXPTIME_succ _ (ih h))

/-- The nondeterministic time classes grow with the number of exponentials. -/
theorem KNEXPTIME_mono {k l : ℕ} (h : k ≤ l) : KNEXPTIME k ⊆ KNEXPTIME l := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | step _ ih =>
    exact fun _ _ _ h => KEXPTIME_subset_KNEXPTIME _
      (KEXPSPACE_subset_KEXPTIME_succ _ (KNEXPTIME_subset_KEXPSPACE _ (ih h)))

/-! ### Complements -/

/-- **`k`-EXPTIME is closed under complement**, as an equality of classes. -/
theorem KEXPTIME_compl_eq (k : ℕ) : (KEXPTIME k).compl = KEXPTIME k := by
  rw [KEXPTIME, ← ComplexityClass.iterExp_compl, PTIME_compl_eq]

/-- **`k`-EXPSPACE is closed under complement**, as an equality of classes. -/
theorem KEXPSPACE_compl_eq (k : ℕ) : (KEXPSPACE k).compl = KEXPSPACE k := by
  rw [KEXPSPACE, ← ComplexityClass.iterExp_compl, PSPACE_compl_eq]

/-- A problem and its complement are in `k`-EXPTIME together. -/
theorem mem_KEXPTIME_compl_iff (k : ℕ) (P : DecisionProblem L) :
    Pᶜ ∈ KEXPTIME k ↔ P ∈ KEXPTIME k := by
  conv_rhs => rw [← KEXPTIME_compl_eq]
  exact Iff.rfl

/-- A problem and its complement are in `k`-EXPSPACE together. -/
theorem mem_KEXPSPACE_compl_iff (k : ℕ) (P : DecisionProblem L) :
    Pᶜ ∈ KEXPSPACE k ↔ P ∈ KEXPSPACE k := by
  conv_rhs => rw [← KEXPSPACE_compl_eq]
  exact Iff.rfl

/-- **co-`k`-NEXPTIME ⊆ `k`-EXPSPACE**. -/
theorem KNEXPTIME_compl_subset_KEXPSPACE (k : ℕ) : (KNEXPTIME k).compl ⊆ KEXPSPACE k :=
  fun _ _ P h => (mem_KEXPSPACE_compl_iff k P).mp (KNEXPTIME_subset_KEXPSPACE k h)

/-! ### Their union -/

/-- **The class ELEMENTARY**: the union of the `k`-fold exponential classes, over all `k`. As for
`DescriptiveComplexity.PH`, a problem is ELEMENTARY-hard if it is hard for every level. -/
noncomputable def ELEMENTARY : ComplexityClass where
  Mem P := ∃ k, (KEXPTIME k).Mem P
  Hard P := ∀ k, (KEXPTIME k).Hard P
  mem_of_foReduction h := fun ⟨k, hk⟩ => ⟨k, (KEXPTIME k).mem_of_foReduction h hk⟩
  hard_of_foReduction h hP k := (KEXPTIME k).hard_of_foReduction h (hP k)
  mem_of_orderedReduction h := fun ⟨k, hk⟩ => ⟨k, (KEXPTIME k).mem_of_orderedReduction h hk⟩
  hard_of_orderedReduction h hP k := (KEXPTIME k).hard_of_orderedReduction h (hP k)
  hard_of_relOrderedReduction h hP k := (KEXPTIME k).hard_of_relOrderedReduction h (hP k)
  mem_congr_finite h := exists_congr fun k => (KEXPTIME k).mem_congr_finite h
  hard_congr_finite h := forall_congr' fun k => (KEXPTIME k).hard_congr_finite h

/-- Membership in ELEMENTARY, unfolded. -/
theorem mem_ELEMENTARY_iff (P : DecisionProblem L) : P ∈ ELEMENTARY ↔ ∃ k, P ∈ KEXPTIME k :=
  Iff.rfl

/-- **`k`-EXPTIME ⊆ ELEMENTARY**. -/
theorem KEXPTIME_subset_ELEMENTARY (k : ℕ) : KEXPTIME k ⊆ ELEMENTARY :=
  fun _ _ _ h => ⟨k, h⟩

/-- **`k`-EXPSPACE ⊆ ELEMENTARY**: the union can be taken over the space classes as well. -/
theorem KEXPSPACE_subset_ELEMENTARY (k : ℕ) : KEXPSPACE k ⊆ ELEMENTARY :=
  fun _ _ _ h => ⟨k + 1, KEXPSPACE_subset_KEXPTIME_succ k h⟩

/-- **`k`-NEXPTIME ⊆ ELEMENTARY**. -/
theorem KNEXPTIME_subset_ELEMENTARY (k : ℕ) : KNEXPTIME k ⊆ ELEMENTARY :=
  fun _ _ _ h => KEXPSPACE_subset_ELEMENTARY k (KNEXPTIME_subset_KEXPSPACE k h)

/-- **ELEMENTARY is closed under complement**, as an equality of classes. -/
theorem ELEMENTARY_compl_eq : ELEMENTARY.compl = ELEMENTARY := by
  refine ComplexityClass.ext (fun P => exists_congr fun k => mem_KEXPTIME_compl_iff k P)
    fun P => ⟨fun h k => ?_, fun h => ?_⟩
  · rw [← KEXPTIME_compl_eq k]
    intro L' _ S hS L'' _ Q hQ
    exact h S hS Q ⟨k, hQ⟩
  · intro L' _ S hS L'' _ Q hQ
    obtain ⟨k, hQ⟩ := hQ
    have hk := h k
    rw [← KEXPTIME_compl_eq k] at hk
    exact hk S hS Q hQ

/-- A problem and its complement are in ELEMENTARY together. -/
theorem mem_ELEMENTARY_compl_iff (P : DecisionProblem L) : Pᶜ ∈ ELEMENTARY ↔ P ∈ ELEMENTARY :=
  exists_congr fun k => mem_KEXPTIME_compl_iff k P

/-- **ELEMENTARY is closed under the exponential**: an elementary problem over an exponential
expansion is elementary. -/
theorem ELEMENTARY_exp_subset : ELEMENTARY.exp ⊆ ELEMENTARY := by
  rintro L₀ _ P ⟨X, Q, ⟨k, hQ⟩, hX⟩
  exact ⟨k + 1, X, Q, hQ, hX⟩

end DescriptiveComplexity
