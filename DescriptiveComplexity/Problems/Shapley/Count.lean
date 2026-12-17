/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Numbers
public import DescriptiveComplexity.Problems.Shapley.Game
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

/-!
# The count of the games of the reduction from #Knapsack

In the game on the semantic points `DescriptiveComplexity.ShapleyKnap.SPt`,
a coalition without the focus is one the focus is pivotal for exactly when it
has one heavy player and items of total weight the target
(`DescriptiveComplexity.ShapleyKnap.pivotal_iff`): with no heavy player even
the focus cannot reach the quota, and with two the coalition already does.
Grouping the coalitions of `DescriptiveComplexity.sharpShapleyShubik_eq_sum`
by their items gives

`(r + 1) · ∑ S, (|S| + 1)! (n + r - |S|)!`

over the sets `S` of items of weight the target, `n` the number of items and
`r + 1` the number of heavy players
(`DescriptiveComplexity.ShapleyKnap.count_eq`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ShapleyKnap

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] {q : A}

attribute [local instance] spStructure

/-- The items. -/
abbrev Itm (A : Type) [Language.binWeights.Structure A] : Type := {x : A // BWItem x}

/-- The heavy players. -/
abbrev Big (q : A) : Type := {z : A // z ≤ q}

/-- The players of the game. -/
abbrev Pl (A : Type) [Language.binWeights.Structure A] [LinearOrder A] (q : A) : Type :=
  {v : SPt A q // VTPlayer v}

theorem vtPlayer_iff (v : SPt A q) : VTPlayer v ↔ spPlayer v := Iff.rfl

/-- An item, as a player. -/
def iP (x : Itm A) : Pl A q := ⟨.itm x, trivial⟩

/-- A heavy player, as a player. -/
def bP (z : Big q) : Pl A q := ⟨.big z, trivial⟩

/-- The focus, as a player. -/
def fP : Pl A q := ⟨.foc, trivial⟩

theorem iP_injective : Function.Injective (iP : Itm A → Pl A q) :=
  fun _ _ h => by cases h; rfl

theorem bP_injective : Function.Injective (bP : Big q → Pl A q) :=
  fun _ _ h => by cases h; rfl

/-- The players are the items, the focus, and the heavy players. -/
def plEquiv : Pl A q ≃ Itm A ⊕ (Unit ⊕ Big q) where
  toFun v := match v with
    | ⟨.itm x, _⟩ => .inl x
    | ⟨.foc, _⟩ => .inr (.inl ())
    | ⟨.big z, _⟩ => .inr (.inr z)
    | ⟨.lo, h⟩ => h.elim
    | ⟨.pos _, h⟩ => h.elim
    | ⟨.hi _, h⟩ => h.elim
  invFun u := match u with
    | .inl x => iP x
    | .inr (.inl ()) => fP
    | .inr (.inr z) => bP z
  left_inv := by
    rintro ⟨_ | _ | _ | _ | _ | _, h⟩ <;> first | exact h.elim | rfl
  right_inv := by
    rintro (_ | _ | _) <;> rfl

theorem card_pl [Finite A] :
    Nat.card (Pl A q) = Nat.card (Itm A) + 1 + Nat.card (Big q) := by
  rw [Nat.card_congr plEquiv, Nat.card_sum, Nat.card_sum, Nat.card_unique (α := Unit)]
  ring

open Classical in
/-- The coalition with the items of `S`, the focus if `b`, and the heavy
players of `Bs`. -/
def coal (S : Finset (Itm A)) (b : Prop) (Bs : Finset (Big q)) : SPt A q → Prop
  | .itm x => x ∈ S
  | .foc => b
  | .big z => z ∈ Bs
  | _ => False

variable [Finite A]

open Classical in
/-- **The weight of a coalition.** -/
theorem vtSum_coal (S : Finset (Itm A)) (b : Prop) (Bs : Finset (Big q)) :
    VTSum (coal S b Bs) =
      2 * ∑ x ∈ S, BWWeight x.val + (if b then 1 else 0) + hiW A q * Bs.card := by
  have hs : {v : SPt A q | VTPlayer v ∧ coal S b Bs v} =
      SPt.itm '' (S : Set (Itm A)) ∪ ({v | v = .foc ∧ b} ∪ SPt.big '' (Bs : Set (Big q))) := by
    ext v
    cases v <;> simp [vtPlayer_iff, spPlayer, coal]
  have hd₁ : Disjoint (SPt.itm '' (S : Set (Itm A)))
      ({v | v = .foc ∧ b} ∪ SPt.big '' (Bs : Set (Big q))) := by
    rw [Set.disjoint_left]
    rintro v ⟨x, -, rfl⟩ (⟨h, -⟩ | ⟨z, -, h⟩) <;> cases h
  have hd₂ : Disjoint ({v | v = .foc ∧ b} : Set (SPt A q)) (SPt.big '' (Bs : Set (Big q))) := by
    rw [Set.disjoint_left]
    rintro v ⟨rfl, -⟩ ⟨z, -, h⟩
    cases h
  have hitm : Function.Injective (SPt.itm : Itm A → SPt A q) := fun _ _ h => by cases h; rfl
  have hbig : Function.Injective (SPt.big : Big q → SPt A q) := fun _ _ h => by cases h; rfl
  have hfoc : (∑ᶠ v ∈ ({v | v = .foc ∧ b} : Set (SPt A q)), VTWeight v) = if b then 1 else 0 := by
    by_cases hb : b
    · rw [show ({v | v = .foc ∧ b} : Set (SPt A q)) = {.foc} by ext v; simp [hb],
        finsum_mem_singleton, weight_foc, ite_eq_left hb]
    · rw [show ({v | v = .foc ∧ b} : Set (SPt A q)) = ∅ by ext v; simp [hb],
        finsum_mem_empty, ite_eq_right hb]
  rw [VTSum, hs, finsum_mem_union hd₁ (Set.toFinite _) (Set.toFinite _),
    finsum_mem_union hd₂ (Set.toFinite _) (Set.toFinite _), hfoc,
    finsum_mem_image hitm.injOn, finsum_mem_image hbig.injOn, finsum_mem_coe_finset,
    finsum_mem_coe_finset]
  simp only [weight_itm, weight_big, Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- Twice a total weight of items is below the value of the high
positions. -/
theorem two_mul_sum_lt [Nonempty A] (hlin : IsLinOrd (BWLe (A := A))) (S : Finset (Itm A)) :
    2 * ∑ x ∈ S, BWWeight x.val < hiW A q := by
  have hw : ∀ x : Itm A, BWWeight x.val + 1 ≤ 2 ^ numPos A := fun x =>
    binNum_lt_two_pow hlin _ _ rfl _
  have hS : S.card ≤ Nat.card A := by
    let := Fintype.ofFinite (Itm A)
    calc S.card ≤ Fintype.card (Itm A) := Finset.card_le_univ S
      _ = Nat.card (Itm A) := Nat.card_eq_fintype_card.symm
      _ ≤ Nat.card A := Finite.card_subtype_le _
  have hpos : 0 < Nat.card A := Nat.card_pos
  have h1 : ∑ x ∈ S, BWWeight x.val + S.card ≤ S.card * 2 ^ numPos A := by
    have := Finset.sum_le_sum fun x (_ : x ∈ S) => hw x
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      mul_one] at this
  have h2 : S.card * 2 ^ numPos A ≤ Nat.card A * 2 ^ numPos A := Nat.mul_le_mul_right _ hS
  have h3 : 0 < 2 ^ numPos A := by positivity
  have h4 : ∑ x ∈ S, BWWeight x.val < Nat.card A * 2 ^ numPos A := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      exact Nat.mul_pos hpos h3
    · omega
  calc 2 * ∑ x ∈ S, BWWeight x.val < 2 * (Nat.card A * 2 ^ numPos A) := by omega
    _ = Nat.card A * 2 ^ (numPos A + 1) := by ring
    _ ≤ hiW A q := le_hiW

/-- Twice the target, plus one, is at most the value of the high
positions. -/
theorem two_mul_target_lt [Nonempty A] (hlin : IsLinOrd (BWLe (A := A))) :
    2 * BWTarget A + 1 ≤ hiW A q := by
  have ht : BWTarget A < 2 ^ numPos A := binNum_lt_two_pow hlin _ _ rfl _
  have hpos : 1 ≤ Nat.card A := Nat.card_pos
  calc 2 * BWTarget A + 1 ≤ 2 ^ (numPos A + 1) := by rw [pow_succ]; omega
    _ = 1 * 2 ^ (numPos A + 1) := (one_mul _).symm
    _ ≤ Nat.card A * 2 ^ (numPos A + 1) := Nat.mul_le_mul_right _ hpos
    _ ≤ hiW A q := le_hiW

/-- **The coalitions the focus is pivotal for**: one heavy player, and items
of total weight the target. -/
theorem pivotal_iff [Nonempty A] (hlin : IsLinOrd (BWLe (A := A))) (S : Finset (Itm A))
    (Bs : Finset (Big q)) :
    (¬VTWins (coal S False Bs) ∧ VTWins (coal S True Bs)) ↔
      Bs.card = 1 ∧ ∑ x ∈ S, BWWeight x.val = BWTarget A := by
  classical
  have hS := two_mul_sum_lt (q := q) hlin S
  have ht := two_mul_target_lt (q := q) hlin
  have e0 : VTSum (coal S False Bs) = 2 * ∑ x ∈ S, BWWeight x.val + hiW A q * Bs.card := by
    rw [vtSum_coal]
    simp
  have e1 : VTSum (coal S True Bs) = 2 * ∑ x ∈ S, BWWeight x.val + 1 + hiW A q * Bs.card := by
    rw [vtSum_coal]
    simp
  rw [VTWins, VTWins, quota_eq, e0, e1]
  rcases Nat.lt_or_ge Bs.card 2 with hk | hk
  · interval_cases h : Bs.card
    · simp only [mul_zero, add_zero, zero_ne_one, false_and, iff_false, not_and, not_le]
      omega
    · simp only [mul_one, true_and]
      omega
  · have : hiW A q * 2 ≤ hiW A q * Bs.card := Nat.mul_le_mul_left _ hk
    have hne : Bs.card ≠ 1 := by omega
    simp only [hne, false_and, iff_false, not_and, not_le]
    omega

open Classical in
/-- The coalition of a set of items and a set of heavy players, as a set of
players. -/
noncomputable def jMap (SB : Finset (Itm A) × Finset (Big q)) : Finset (Pl A q) :=
  SB.1.map ⟨iP, iP_injective⟩ ∪ SB.2.map ⟨bP, bP_injective⟩

open Classical in
/-- The items and the heavy players of a set of players. -/
noncomputable def iMap [Fintype (Itm A)] [Fintype (Big q)] (T : Finset (Pl A q)) :
    Finset (Itm A) × Finset (Big q) :=
  (Finset.univ.filter fun x => iP x ∈ T, Finset.univ.filter fun z => bP z ∈ T)

omit [Finite A] in
theorem iP_ne_bP (x : Itm A) (z : Big q) : iP x ≠ bP z := fun h => by
  have := congrArg Subtype.val h
  cases this

omit [Finite A] in
theorem mem_jMap_iP (SB : Finset (Itm A) × Finset (Big q)) (x : Itm A) :
    iP x ∈ jMap SB ↔ x ∈ SB.1 := by
  classical
  simp only [jMap, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    iP_injective.eq_iff, exists_eq_right]
  exact ⟨fun h => h.resolve_right fun ⟨z, _, hz⟩ => iP_ne_bP x z hz.symm, Or.inl⟩

omit [Finite A] in
theorem mem_jMap_bP (SB : Finset (Itm A) × Finset (Big q)) (z : Big q) :
    bP z ∈ jMap SB ↔ z ∈ SB.2 := by
  classical
  simp only [jMap, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
    bP_injective.eq_iff, exists_eq_right]
  exact ⟨fun h => h.resolve_left fun ⟨x, _, hx⟩ => iP_ne_bP x z hx, Or.inr⟩

omit [Finite A] in
theorem fP_notMem_jMap (SB : Finset (Itm A) × Finset (Big q)) : fP ∉ jMap SB := by
  classical
  intro h
  rcases Finset.mem_union.mp h with h | h <;> obtain ⟨_, _, e⟩ := Finset.mem_map.mp h <;>
    cases congrArg Subtype.val e

omit [Finite A] in
theorem coal_jMap (SB : Finset (Itm A) × Finset (Big q)) :
    (fun x : SPt A q => ∃ h : VTPlayer x, (⟨x, h⟩ : Pl A q) ∈ jMap SB) = coal SB.1 False SB.2 := by
  funext x
  apply propext
  cases x with
  | itm y =>
    exact ⟨fun ⟨_, h⟩ => (mem_jMap_iP SB y).mp h, fun h => ⟨trivial, (mem_jMap_iP SB y).mpr h⟩⟩
  | big z =>
    exact ⟨fun ⟨_, h⟩ => (mem_jMap_bP SB z).mp h, fun h => ⟨trivial, (mem_jMap_bP SB z).mpr h⟩⟩
  | foc => exact ⟨fun ⟨_, h⟩ => fP_notMem_jMap SB h, False.elim⟩
  | lo => exact ⟨fun ⟨h, _⟩ => h.elim, False.elim⟩
  | pos _ => exact ⟨fun ⟨h, _⟩ => h.elim, False.elim⟩
  | hi _ => exact ⟨fun ⟨h, _⟩ => h.elim, False.elim⟩

omit [Finite A] in
open Classical in
theorem coal_insert_jMap (SB : Finset (Itm A) × Finset (Big q)) :
    (fun x : SPt A q => ∃ h : VTPlayer x, (⟨x, h⟩ : Pl A q) ∈ insert fP (jMap SB)) =
      coal SB.1 True SB.2 := by
  funext x
  apply propext
  simp only [Finset.mem_insert]
  cases x with
  | itm y => exact ⟨fun ⟨_, h⟩ => (mem_jMap_iP SB y).mp (h.resolve_left fun e => by
      cases congrArg Subtype.val e), fun h => ⟨trivial, Or.inr ((mem_jMap_iP SB y).mpr h)⟩⟩
  | big z => exact ⟨fun ⟨_, h⟩ => (mem_jMap_bP SB z).mp (h.resolve_left fun e => by
      cases congrArg Subtype.val e), fun h => ⟨trivial, Or.inr ((mem_jMap_bP SB z).mpr h)⟩⟩
  | foc => exact ⟨fun _ => trivial, fun _ => ⟨trivial, Or.inl rfl⟩⟩
  | lo => exact ⟨fun ⟨h, _⟩ => h.elim, False.elim⟩
  | pos _ => exact ⟨fun ⟨h, _⟩ => h.elim, False.elim⟩
  | hi _ => exact ⟨fun ⟨h, _⟩ => h.elim, False.elim⟩

omit [Finite A] in
theorem card_jMap (SB : Finset (Itm A) × Finset (Big q)) :
    (jMap SB).card = SB.1.card + SB.2.card := by
  classical
  rw [jMap, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu hu'
  obtain ⟨x, -, rfl⟩ := hu
  obtain ⟨z, -, h⟩ := hu'
  cases h

omit [Language.binWeights.Structure A] [Finite A] in
/-- The sum over sets of heavy players with exactly one of them. -/
theorem sum_card_eq_one [Fintype (Big q)] (P : Prop) [Decidable P] (f : ℕ → ℕ) :
    ∑ Bs : Finset (Big q), (if Bs.card = 1 ∧ P then f Bs.card else 0) =
      if P then Fintype.card (Big q) * f 1 else 0 := by
  classical
  by_cases hP : P
  · simp only [hP, and_true, ite_true]
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun Bs hBs => by
      rw [(Finset.mem_filter.mp hBs).2], Finset.sum_const, smul_eq_mul]
    congr 1
    rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
      Nat.choose_one_right, Finset.card_univ]
  · simp [hP]

open Classical in
/-- **The count of the game**: `r + 1` heavy players, `n` items. -/
theorem count_eq [Nonempty A] [Fintype (Itm A)] (hlin : IsLinOrd (BWLe (A := A))) :
    SharpShapleyShubik (SPt A q) =
      Nat.card (Big q) * ∑ S : Finset (Itm A),
        if ∑ x ∈ S, BWWeight x.val = BWTarget A then
          (S.card + 1).factorial *
            (Nat.card (Itm A) + Nat.card (Big q) - 1 - S.card).factorial
        else 0 := by
  let := Fintype.ofFinite (Pl A q)
  let := Fintype.ofFinite (Big q)
  have hwf : VTWellFormed (SPt A q) := by
    refine ⟨inferInstance, isLinOrd_spLe hlin (Classical.arbitrary A), .foc, trivial, trivial,
      fun g hg => ?_⟩
    cases g <;> first | rfl | exact hg.elim
  have hright : ∀ SB : Finset (Itm A) × Finset (Big q), iMap (jMap SB) = SB := by
    rintro ⟨S, Bs⟩
    refine Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun z => ?_)
    · simp only [iMap, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_jMap_iP _ x
    · simp only [iMap, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_jMap_bP _ z
  have hleft : ∀ T ∈ (Finset.univ.erase (fP : Pl A q)).powerset, jMap (iMap T) = T := by
    intro T hT
    have hf : fP ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
    ext ⟨v, hv⟩
    cases v with
    | itm y =>
      change iP y ∈ _ ↔ iP y ∈ T
      rw [mem_jMap_iP]
      simp [iMap]
    | big z =>
      change bP z ∈ _ ↔ bP z ∈ T
      rw [mem_jMap_bP]
      simp [iMap]
    | foc => exact iff_of_false (fP_notMem_jMap _) hf
    | lo => exact hv.elim
    | pos _ => exact hv.elim
    | hi _ => exact hv.elim
  have key : ∀ G : Finset (Pl A q) → ℕ, ∑ T ∈ (Finset.univ.erase (fP : Pl A q)).powerset, G T =
      ∑ SB : Finset (Itm A) × Finset (Big q), G (jMap SB) := fun G =>
    Finset.sum_nbij' iMap jMap (fun _ _ => Finset.mem_univ _)
      (fun SB _ => Finset.mem_powerset.mpr fun u hu =>
        Finset.mem_erase.mpr ⟨fun e => fP_notMem_jMap SB (e ▸ hu), Finset.mem_univ _⟩)
      hleft (fun SB _ => hright SB) (fun T hT => congrArg G (hleft T hT).symm)
  rw [sharpShapleyShubik_eq_sum hwf (f := .foc) trivial trivial]
  change ∑ T ∈ (Finset.univ.erase (fP : Pl A q)).powerset, _ = _
  rw [key, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  trans ∑ Bs : Finset (Big q),
    if Bs.card = 1 ∧ ∑ x ∈ S, BWWeight x.val = BWTarget A then
      (fun k => (S.card + k).factorial * (Nat.card (Pl A q) - 1 - (S.card + k)).factorial)
        Bs.card
    else 0
  · refine Finset.sum_congr rfl fun Bs _ => ?_
    rw [card_jMap]
    refine if_congr ?_ rfl rfl
    rw [show (⟨SPt.foc, trivial⟩ : Pl A q) = fP from rfl, coal_jMap, coal_insert_jMap]
    exact pivotal_iff hlin S Bs
  · convert sum_card_eq_one (q := q) (∑ x ∈ S, BWWeight x.val = BWTarget A)
      (fun k => (S.card + k).factorial * (Nat.card (Pl A q) - 1 - (S.card + k)).factorial)
      using 1
    rw [← Nat.card_eq_fintype_card, card_pl]
    split_ifs
    · rw [show Nat.card (Itm A) + 1 + Nat.card (Big q) - 1 - (S.card + 1) =
        Nat.card (Itm A) + Nat.card (Big q) - 1 - S.card by omega]
    · rw [mul_zero]

end ShapleyKnap

end DescriptiveComplexity
