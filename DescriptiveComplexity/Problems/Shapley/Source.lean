/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Count
public import DescriptiveComplexity.Problems.Knapsack.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The two sides of the reduction from #Knapsack, as sums over sets of items

* #Knapsack counts the sets of items of weight the target
  (`DescriptiveComplexity.ShapleyKnap.sharpKnapsack_eq_card`);
* the answer to the query at a parameter of rank `r` sums
  `(r + 1) (|S| + 1)! (n + r - |S|)!` over the same sets
  (`DescriptiveComplexity.ShapleyKnap.sharpShapleyShubik_query_eq`).

Grouping the nonempty sets by `k = n - |S|` gives the unknowns of the system
(`DescriptiveComplexity.ShapleyKnap.unk`); the empty set, of weight `0`, is
counted apart (`DescriptiveComplexity.ShapleyKnap.emp`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ShapleyKnap

variable {A : Type} [Language.binWeights.Structure A]

/-- The total weight of a set of items. -/
noncomputable def wsum (S : Finset (Itm A)) : ℕ := ∑ x ∈ S, BWWeight x.val

open Classical in
/-- The sets of items of weight the target, as a predicate on the
universe, are the sets of items. -/
noncomputable def knapEquiv [Finite A] (hlin : IsLinOrd (BWLe (A := A))) [Fintype (Itm A)] :
    {S : A → Prop // KnapsackSol A S} ≃ {S : Finset (Itm A) // wsum S = BWTarget A} where
  toFun S := ⟨Finset.univ.filter fun x => S.val x.val, by
    obtain ⟨_, _, hS, hsum⟩ := S.property
    rw [← hsum, wsum]
    have : {i : A | S.val i} = Subtype.val '' ((Finset.univ.filter fun x : Itm A => S.val x.val) :
        Set (Itm A)) := by
      ext a
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun h => ⟨hS a h, h⟩, fun ⟨_, h⟩ => h⟩
    rw [this, finsum_mem_image Subtype.val_injective.injOn, finsum_mem_coe_finset]⟩
  invFun S := ⟨fun a => ∃ h : BWItem a, (⟨a, h⟩ : Itm A) ∈ S.val, by
    refine ⟨inferInstance, hlin, fun i ⟨h, _⟩ => h, ?_⟩
    refine Eq.trans ?_ S.property
    rw [wsum]
    have : {i : A | ∃ h : BWItem i, (⟨i, h⟩ : Itm A) ∈ S.val} =
        Subtype.val '' (S.val : Set (Itm A)) := by
      ext a
      simp
    rw [this, finsum_mem_image Subtype.val_injective.injOn, finsum_mem_coe_finset]⟩
  left_inv S := Subtype.ext (funext fun a => propext (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨S.property.2.2.1 a h, h⟩⟩))
  right_inv S := Subtype.ext (Finset.ext fun x => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.property, h⟩⟩)

/-- **#Knapsack counts sets of items.** -/
theorem sharpKnapsack_eq_card [Finite A] (hlin : IsLinOrd (BWLe (A := A))) [Fintype (Itm A)] :
    SharpKnapsack A = (Finset.univ.filter fun S : Finset (Itm A) => wsum S = BWTarget A).card := by
  change Nat.card {S : A → Prop // KnapsackSol A S} = _
  rw [Nat.card_congr (knapEquiv hlin), Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sharpKnapsack_of_not_lin (hlin : ¬IsLinOrd (BWLe (A := A))) : SharpKnapsack A = 0 := by
  change Nat.card {S : A → Prop // KnapsackSol A S} = 0
  have : IsEmpty {S : A → Prop // KnapsackSol A S} := ⟨fun S => hlin S.property.2.1⟩
  exact Nat.card_of_isEmpty

/-! ### The unknowns -/

section Unknowns

variable [Fintype (Itm A)]

open Classical in
/-- The nonempty sets of items of weight the target. -/
noncomputable def solSets (A : Type) [Language.binWeights.Structure A] [Fintype (Itm A)] :
    Finset (Finset (Itm A)) :=
  Finset.univ.filter fun S => S.Nonempty ∧ wsum S = BWTarget A

open Classical in
/-- **The unknowns**: the number of nonempty sets of items of weight the
target and of `n - k` elements, `0` unless the order is linear. -/
noncomputable def unk (A : Type) [Language.binWeights.Structure A] [Fintype (Itm A)] (k : ℕ) :
    ℕ :=
  if IsLinOrd (BWLe (A := A)) then
    ((solSets A).filter fun S => Fintype.card (Itm A) - S.card = k).card
  else 0

open Classical in
/-- The empty set of items, counted when the order is linear and the target
is `0`. -/
noncomputable def emp (A : Type) [Language.binWeights.Structure A] : ℕ :=
  if IsLinOrd (BWLe (A := A)) ∧ BWTarget A = 0 then 1 else 0

open Classical in
theorem sum_solSets {N : ℕ} (hN : Fintype.card (Itm A) ≤ N) (f : ℕ → ℕ) :
    ∑ S ∈ solSets A, f (Fintype.card (Itm A) - S.card) =
      ∑ k ∈ Finset.range N,
        ((solSets A).filter fun S => Fintype.card (Itm A) - S.card = k).card * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.range N) (fun S hS => ?_) f]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, smul_eq_mul]
  · obtain ⟨hne, -⟩ := (Finset.mem_filter.mp hS).2
    have h1 := hne.card_pos
    have h2 := Finset.card_le_univ S
    rw [Finset.mem_range]
    omega

open Classical in
/-- Splitting off the empty set. -/
theorem sum_split (F : Finset (Itm A) → ℕ) :
    (∑ S : Finset (Itm A), if wsum S = BWTarget A then F S else 0) =
      ∑ S ∈ solSets A, F S + if BWTarget A = 0 then F ∅ else 0 := by
  have hpt : ∀ S : Finset (Itm A), (if wsum S = BWTarget A then F S else 0) =
      (if S.Nonempty ∧ wsum S = BWTarget A then F S else 0) +
        if S = ∅ ∧ wsum S = BWTarget A then F S else 0 := fun S => by
    rcases S.eq_empty_or_nonempty with h | h
    · subst h
      simp
    · have : S ≠ ∅ := h.ne_empty
      simp [h, this]
  rw [Finset.sum_congr rfl fun S _ => hpt S, Finset.sum_add_distrib]
  congr 1
  · rw [solSets, Finset.sum_filter]
  · rw [Finset.sum_eq_single (∅ : Finset (Itm A))]
    · simp [wsum, eq_comm]
    · intro S _ hS
      simp [hS]
    · simp

/-- **#Knapsack through the unknowns.** -/
theorem sharpKnapsack_eq_unk [Finite A] {N : ℕ} (hN : Fintype.card (Itm A) ≤ N) :
    SharpKnapsack A = ∑ k ∈ Finset.range N, unk A k + emp A := by
  classical
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · rw [sharpKnapsack_eq_card hlin, Finset.card_filter]
    have := sum_split (A := A) fun _ => 1
    rw [this, ← Finset.card_eq_sum_ones]
    have h2 := sum_solSets hN fun _ => 1
    simp only [mul_one, Finset.sum_const, smul_eq_mul] at h2
    rw [h2]
    simp only [unk, emp, hlin, true_and, ite_true]
  · rw [sharpKnapsack_of_not_lin hlin]
    simp [unk, emp, hlin]

/-- **The answer to the query through the unknowns**, with `B = r + 1`
heavy players. -/
theorem count_eq_unk [Finite A] [Nonempty A] [LinearOrder A] {q : A} {N : ℕ}
    (hN : Fintype.card (Itm A) ≤ N) :
    letI := spStructure A q
    SharpShapleyShubik (SPt A q) =
      Nat.card (Big q) * (∑ k ∈ Finset.range N, unk A k *
          ((Fintype.card (Itm A) + 1 - k).factorial * (k + Nat.card (Big q) - 1).factorial) +
        emp A * (Fintype.card (Itm A) + Nat.card (Big q) - 1).factorial) := by
  classical
  let := spStructure A q
  have : Nonempty (Big q) := ⟨⟨q, le_rfl⟩⟩
  have hB : 0 < Nat.card (Big q) := Nat.card_pos
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · rw [count_eq hlin]
    change _ * ∑ S : Finset (Itm A), (if wsum S = BWTarget A then _ else 0) = _
    rw [sum_split, Nat.card_eq_fintype_card (α := Itm A)]
    congr 1
    have hf : ∀ S ∈ solSets A, (S.card + 1).factorial *
        (Fintype.card (Itm A) + Nat.card (Big q) - 1 - S.card).factorial =
        (fun k => (Fintype.card (Itm A) + 1 - k).factorial * (k + Nat.card (Big q) - 1).factorial)
          (Fintype.card (Itm A) - S.card) := by
      intro S _
      have := Finset.card_le_univ S
      simp only
      rw [show Fintype.card (Itm A) + 1 - (Fintype.card (Itm A) - S.card) = S.card + 1 by omega,
        show Fintype.card (Itm A) - S.card + Nat.card (Big q) - 1 =
          Fintype.card (Itm A) + Nat.card (Big q) - 1 - S.card by omega]
    rw [Finset.sum_congr rfl hf, sum_solSets hN (fun k =>
      (Fintype.card (Itm A) + 1 - k).factorial * (k + Nat.card (Big q) - 1).factorial)]
    simp only [unk, emp, hlin, true_and, ite_true, Finset.card_empty, zero_add,
      Nat.factorial_one, one_mul, Nat.sub_zero]
    split_ifs <;> simp
  · have h0 : SharpShapleyShubik (SPt A q) = 0 := by
      rw [sharpShapleyShubik_apply]
      have : IsEmpty {F : SPt A q → SPt A q → Prop // ShapleyOrder (SPt A q) F} :=
        ⟨fun F => hlin (isLinOrd_of_spLe F.property.1.2.1)⟩
      exact Nat.card_of_isEmpty
    rw [h0]
    simp [unk, emp, hlin]

end Unknowns

end ShapleyKnap

end DescriptiveComplexity
