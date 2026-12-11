/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Vocabulary
public import DescriptiveComplexity.DetLogSpace
public import DescriptiveComplexity.MarkWalk
import DescriptiveComplexity.TransitiveClosurePull

/-!
# Comparing the sizes of two marked subsets

The vocabulary is two unary predicates, so an instance is a finite set with two
marked subsets, and `DescriptiveComplexity.markCount R` asks whether their
sizes satisfy the relation `R`. Three choices of `R` are placed **in
LOGSPACE**, each by one deterministic walk along the order:

* *more elements of the first kind than of the second*
  (`DescriptiveComplexity.markCount_gt_mem_LOGSPACE`);
* *as many of each* (`DescriptiveComplexity.markCount_eq_mem_LOGSPACE`);
* *the number of elements of the first kind is not a multiple of `k`*
  (`DescriptiveComplexity.markCount_mod_mem_LOGSPACE`), with the odd case
  spelled out (`DescriptiveComplexity.markCount_odd_mem_LOGSPACE`).

These are the comparisons the decision classes defined by counting make of two
witness counts, and the witnesses of a kernel are the marked points of an
exponential expansion: `DescriptiveComplexity.Counting.UpperBounds` reads the
bounds of those classes off the memberships here.

## The walks

Neither walk counts; both are those of `DescriptiveComplexity.MarkWalk`.
`DescriptiveComplexity.syncSpec` moves through the two subsets in step, so the
one that runs out first is the smaller, and both run out together exactly when
they have the same size. `DescriptiveComplexity.modSpec` moves through one
subset carrying the rank of the element held modulo `k`.
-/

@[expose] public section

namespace FirstOrder

namespace Language

/-- The relational vocabulary of *two marked subsets*: a finite set with two
distinguished subsets of it. -/
fo_language twoMarks with tm where
  /-- `fst x`: the element `x` belongs to the first marked subset. -/
  fst : 1
  /-- `snd x`: the element `x` belongs to the second marked subset. -/
  snd : 1

/-- The first marking symbol, in the ordered expansion. -/
abbrev tmFstO : (Language.twoMarks.sum Language.order).Relations 1 :=
  Sum.inl tmFst

/-- The second marking symbol, in the ordered expansion. -/
abbrev tmSndO : (Language.twoMarks.sum Language.order).Relations 1 :=
  Sum.inl tmSnd

end Language

end FirstOrder

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### The problem -/

section Problem

variable (A : Type) [Language.twoMarks.Structure A]

/-- The first marked subset of a structure. -/
def FstMarked : Set A :=
  {x : A | RelMap Language.tmFst ![x]}

/-- The second marked subset of a structure. -/
def SndMarked : Set A :=
  {x : A | RelMap Language.tmSnd ![x]}

end Problem

/-- **The sizes of the two marked subsets satisfy `R`.** -/
def markCount (R : ℕ → ℕ → Prop) : DecisionProblem Language.twoMarks where
  Holds := fun A _ => R (FstMarked A).ncard (SndMarked A).ncard
  iso_invariant := fun {A B} _ _ e => by
    have h₁ : (FstMarked A).ncard = (FstMarked B).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun a => relMap_equiv₁ e _ a)
    have h₂ : (SndMarked A).ncard = (SndMarked B).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun a => relMap_equiv₁ e _ a)
    rw [h₁, h₂]

/-- The value of the problem, unfolded. -/
theorem markCount_holds_iff (R : ℕ → ℕ → Prop) (A : Type) [Language.twoMarks.Structure A] :
    markCount R A ↔ R (FstMarked A).ncard (SndMarked A).ncard :=
  Iff.rfl

/-! ### The comparisons in LOGSPACE -/

section Membership

variable {A : Type}

private theorem fstMarked_eq [Language.twoMarks.Structure A] [LinearOrder A] :
    FstMarked A = markedBy Language.tmFstO A := rfl

private theorem sndMarked_eq [Language.twoMarks.Structure A] [LinearOrder A] :
    SndMarked A = markedBy Language.tmSndO A := rfl

private theorem nonempty_iff_pos [Finite A] (S : Set A) : S.Nonempty ↔ 0 < S.ncard :=
  (Set.ncard_pos (Set.toFinite S)).symm

end Membership

/-- **“More elements of the first kind than of the second” is FO(DTC)
definable**: walk the two markings in step, and accept when the second runs
out first. -/
theorem markCount_gt_dtcDefinable : DTCDefinable (markCount fun c d => d < c) := by
  refine ⟨syncSpec Language.tmFstO Language.tmSndO
    (someMarkedF Language.tmFstO ⊓ ∼(someMarkedF Language.tmSndO))
    (∼(lastMarkedF Language.tmFstO 0) ⊓ lastMarkedF Language.tmSndO 1), fun A _ _ _ _ => ?_⟩
  refine Iff.trans ?_ (TCSpec.det_accepts_iff _ (functional_syncSpec _ _ _ _)).symm
  rw [accepts_syncSpec_iff _ _ _ _
    (0 < (markedBy Language.tmFstO A).ncard ∧ ¬0 < (markedBy Language.tmSndO A).ncard)
    (fun i => i ≠ (markedBy Language.tmFstO A).ncard ∧ i = (markedBy Language.tmSndO A).ncard)
    (fun x => by
      rw [Formula.realize_inf, Formula.realize_not, realize_someMarkedF, realize_someMarkedF,
        nonempty_iff_pos, nonempty_iff_pos])
    (fun y i hy => by
      rw [Formula.realize_inf, Formula.realize_not, realize_lastMarkedF, realize_lastMarkedF,
        ← rankIn_eq_ncard_iff hy.1, ← rankIn_eq_ncard_iff hy.2.1, hy.2.2.1, hy.2.2.2]),
    markCount_holds_iff, fstMarked_eq, sndMarked_eq]
  constructor
  · intro h
    by_cases hd : 0 < (markedBy Language.tmSndO A).ncard
    · exact Or.inr ⟨_, hd, h.le, le_rfl, h.ne, rfl⟩
    · exact Or.inl ⟨by omega, hd⟩
  · rintro (⟨h₁, h₂⟩ | ⟨i, -, hc, -, hne, rfl⟩) <;> omega

/-- **“As many elements of the first kind as of the second” is FO(DTC)
definable**: walk the two markings in step, and accept when both run out
together. -/
theorem markCount_eq_dtcDefinable : DTCDefinable (markCount fun c d => c = d) := by
  refine ⟨syncSpec Language.tmFstO Language.tmSndO
    (∼(someMarkedF Language.tmFstO) ⊓ ∼(someMarkedF Language.tmSndO))
    (lastMarkedF Language.tmFstO 0 ⊓ lastMarkedF Language.tmSndO 1), fun A _ _ _ _ => ?_⟩
  refine Iff.trans ?_ (TCSpec.det_accepts_iff _ (functional_syncSpec _ _ _ _)).symm
  rw [accepts_syncSpec_iff _ _ _ _
    (¬0 < (markedBy Language.tmFstO A).ncard ∧ ¬0 < (markedBy Language.tmSndO A).ncard)
    (fun i => i = (markedBy Language.tmFstO A).ncard ∧ i = (markedBy Language.tmSndO A).ncard)
    (fun x => by
      rw [Formula.realize_inf, Formula.realize_not, Formula.realize_not, realize_someMarkedF,
        realize_someMarkedF, nonempty_iff_pos, nonempty_iff_pos])
    (fun y i hy => by
      rw [Formula.realize_inf, realize_lastMarkedF, realize_lastMarkedF,
        ← rankIn_eq_ncard_iff hy.1, ← rankIn_eq_ncard_iff hy.2.1, hy.2.2.1, hy.2.2.2]),
    markCount_holds_iff, fstMarked_eq, sndMarked_eq]
  constructor
  · intro h
    by_cases hd : 0 < (markedBy Language.tmSndO A).ncard
    · exact Or.inr ⟨_, hd, h.ge, le_rfl, h.symm, rfl⟩
    · exact Or.inl ⟨by omega, hd⟩
  · rintro (⟨h₁, h₂⟩ | ⟨i, -, -, -, rfl, h⟩)
    · omega
    · exact h

/-- **“The number of elements of the first kind is not a multiple of `k`” is
FO(DTC) definable**: walk the marking with a counter modulo `k`. At `k = 0`
the condition is that something is marked, which is first-order. -/
theorem markCount_mod_dtcDefinable (k : ℕ) : DTCDefinable (markCount fun c _ => ¬k ∣ c) := by
  cases k with
  | zero =>
    refine ⟨syncSpec Language.tmFstO Language.tmSndO (someMarkedF Language.tmFstO) ⊥,
      fun A _ _ _ _ => ?_⟩
    refine Iff.trans ?_ (TCSpec.det_accepts_iff _ (functional_syncSpec _ _ _ _)).symm
    rw [accepts_syncSpec_iff _ _ _ _ (0 < (markedBy Language.tmFstO A).ncard) (fun _ => False)
      (fun x => by rw [realize_someMarkedF, nonempty_iff_pos]) (fun y i hy => Iff.rfl),
      markCount_holds_iff, fstMarked_eq, zero_dvd_iff]
    constructor
    · intro h
      exact Or.inl (by omega)
    · rintro (h | ⟨i, -, -, -, h⟩)
      · omega
      · exact h.elim
  | succ n =>
    refine ⟨modSpec Language.tmFstO n (fun m => decide (m ≠ 0)) false, fun A _ _ _ _ => ?_⟩
    refine Iff.trans ?_ (TCSpec.det_accepts_iff _ (functional_modSpec _ _ _ _)).symm
    rw [accepts_modSpec_iff, markCount_holds_iff, fstMarked_eq, decide_eq_true_iff]
    exact ⟨fun h => Or.inr ⟨fun h0 => h (h0 ▸ dvd_zero _),
        fun hz => h ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩,
      fun h => h.elim (fun h' => absurd h'.1 Bool.false_ne_true)
        fun h' hd => h'.2 ((ZMod.natCast_eq_zero_iff _ _).mpr hd)⟩

/-- **“The number of elements of the first kind is odd” is FO(DTC)
definable.** -/
theorem markCount_odd_dtcDefinable : DTCDefinable (markCount fun c _ => Odd c) :=
  (dtcDefinable_congr fun A _ _ => by
    rw [markCount_holds_iff, markCount_holds_iff, ← Nat.not_even_iff_odd,
      even_iff_two_dvd]).mpr (markCount_mod_dtcDefinable 2)

/-- **Comparing the two marked subsets by “more” is in LOGSPACE.** -/
theorem markCount_gt_mem_LOGSPACE : (markCount fun c d => d < c) ∈ LOGSPACE :=
  (mem_LOGSPACE_iff _).mpr markCount_gt_dtcDefinable

/-- **Comparing the two marked subsets by “as many” is in LOGSPACE.** -/
theorem markCount_eq_mem_LOGSPACE : (markCount fun c d => c = d) ∈ LOGSPACE :=
  (mem_LOGSPACE_iff _).mpr markCount_eq_dtcDefinable

/-- **Counting a marked subset modulo `k` is in LOGSPACE.** -/
theorem markCount_mod_mem_LOGSPACE (k : ℕ) : (markCount fun c _ => ¬k ∣ c) ∈ LOGSPACE :=
  (mem_LOGSPACE_iff _).mpr (markCount_mod_dtcDefinable k)

/-- **The parity of a marked subset, in the two-marking vocabulary, is in
LOGSPACE.** -/
theorem markCount_odd_mem_LOGSPACE : (markCount fun c _ => Odd c) ∈ LOGSPACE :=
  (mem_LOGSPACE_iff _).mpr markCount_odd_dtcDefinable



end DescriptiveComplexity
