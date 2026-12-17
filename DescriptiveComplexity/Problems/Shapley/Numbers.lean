/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Query

/-!
# The numbers of the games of the reduction from #Knapsack

On the semantic points `DescriptiveComplexity.ShapleyKnap.SPt`, with the order
of the instance linear: the order of the game is linear, an item weighs twice
its weight in the instance, the focus `1`, a heavy player `W`, and the quota
is `2t + 1 + W`, where `W`, the value of the high positions, is at least
`2 ^ (L + 1)` for each element, `L` the number of positions of the instance
(`DescriptiveComplexity.ShapleyKnap.weight_itm` and the lemmas after it).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ShapleyKnap

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] {q : A}

attribute [local instance] spStructure

/-! ### The order -/

/-- The coordinate of a point in the instance, `c₀` for the two points without
one. -/
def SPt.coord (c₀ : A) : SPt A q → A
  | .lo => c₀
  | .pos y => y.val
  | .hi y => y
  | .itm x => x.val
  | .foc => c₀
  | .big z => z.val

theorem key_injective (c₀ : A) :
    Function.Injective fun u : SPt A q => (u.rk, u.coord c₀) := by
  intro u v h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  cases u <;> cases v <;> simp_all [SPt.rk, SPt.coord, Subtype.ext_iff]

theorem spLe_iff_key (hrefl : ∀ a : A, BWLe a a) (c₀ : A) (u v : SPt A q) :
    spLe u v ↔ lexRel (· ≤ ·) BWLe (u.rk, u.coord c₀) (v.rk, v.coord c₀) := by
  cases u <;> cases v <;> simp [spLe, lexRel, SPt.rk, SPt.coord, hrefl]

/-- **The order of the game is linear** when the order of the instance is. -/
theorem isLinOrd_spLe (hlin : IsLinOrd (BWLe (A := A))) (c₀ : A) :
    IsLinOrd (spLe (A := A) (p := q)) :=
  isLinOrd_of_key (isLinOrd_lexRel ⟨fun _ => le_rfl, fun _ _ _ => le_trans,
    fun _ _ => le_antisymm, le_total⟩ hlin) _ (key_injective c₀)
    (spLe_iff_key hlin.1 c₀)

/-- The order of the instance is linear when that of the game is: it is the
order of the high positions. -/
theorem isLinOrd_of_spLe (h : IsLinOrd (spLe (A := A) (p := q))) :
    IsLinOrd (BWLe (A := A)) :=
  isLinOrd_of_key h (fun a => SPt.hi a) (fun a b hab => by cases hab; rfl)
    fun _ _ => Iff.rfl

/-! ### The ranks of the positions -/

/-- The coordinate of a point, if it has one. -/
def SPt.coordO : SPt A q → Option A
  | .lo => none
  | .pos y => some y.val
  | .hi y => some y
  | .itm x => some x.val
  | .foc => none
  | .big z => some z.val

instance [Finite A] : Finite (SPt A q) := by
  refine Finite.of_injective (fun u : SPt A q =>
    (((⟨u.rk % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6)), u.coordO)) fun u v h => ?_
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  cases u <;> cases v <;> simp_all [SPt.rk, SPt.coordO, Subtype.ext_iff]

theorem pos_injective : Function.Injective (SPt.pos : {y : A // BWPosn y} → SPt A q) :=
  fun _ _ h => by cases h; rfl

theorem hi_injective : Function.Injective (SPt.hi : A → SPt A q) :=
  fun _ _ h => by cases h; rfl

variable [Finite A]

theorem bitRank_lo : bitRank spLe spPosn (SPt.lo : SPt A q) = 0 := by
  rw [bitRank, Set.ncard_eq_zero]
  ext v
  cases v <;> simp [spPosn, spLe, SPt.rk]

theorem bitRank_pos (y : {y : A // BWPosn y}) :
    bitRank spLe spPosn (SPt.pos y : SPt A q) = bitRank BWLe BWPosn y.val + 1 := by
  have hs : {v : SPt A q | spPosn v ∧ spLe v (.pos y) ∧ v ≠ .pos y} =
      insert .lo (SPt.pos '' {z | BWLe z.val y.val ∧ z ≠ y}) := by
    ext v
    cases v <;> simp [spPosn, spLe, SPt.rk]
  have hs' : {a : A | BWPosn a ∧ BWLe a y.val ∧ a ≠ y.val} =
      Subtype.val '' {z : {y : A // BWPosn y} | BWLe z.val y.val ∧ z ≠ y} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, ne_eq,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨ha, hle, hne⟩
      exact ⟨ha, hle, fun h => hne (congrArg Subtype.val h)⟩
    · rintro ⟨ha, hle, hne⟩
      exact ⟨ha, hle, fun h => hne (Subtype.ext h)⟩
  rw [bitRank, bitRank, hs, hs', Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ pos_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The number of positions of the instance. -/
noncomputable def numPos (A : Type) [Language.binWeights.Structure A] : ℕ :=
  ({a : A | BWPosn a} : Set A).ncard

theorem le_bitRank_hi (y : A) :
    numPos A + 1 ≤ bitRank spLe spPosn (SPt.hi y : SPt A q) := by
  have hsub : insert SPt.lo (SPt.pos '' Set.univ) ⊆
      {v : SPt A q | spPosn v ∧ spLe v (.hi y) ∧ v ≠ .hi y} := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.image_univ, Set.mem_range] at hv
    rcases hv with h | ⟨z, h⟩
    · rw [h]
      simp [spPosn, spLe, SPt.rk]
    · rw [← h]
      simp [spPosn, spLe, SPt.rk]
  have hpos : numPos A =
      (SPt.pos '' (Set.univ : Set {y : A // BWPosn y}) : Set (SPt A q)).ncard := by
    rw [Set.ncard_image_of_injective _ pos_injective, Set.ncard_univ, numPos,
      ← Nat.card_coe_set_eq]
    rfl
  have hlo : (SPt.lo : SPt A q) ∉ SPt.pos '' Set.univ := by
    rintro ⟨z, -, h⟩
    cases h
  rw [bitRank, hpos, ← Set.ncard_insert_of_notMem hlo]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-! ### The weights and the quota -/

/-- Bits at copies of positions weigh twice what they weigh in the instance. -/
theorem sum_pos_image (c : A → Prop) :
    (∑ᶠ v ∈ (SPt.pos '' {z : {y : A // BWPosn y} | c z.val} : Set (SPt A q)),
      2 ^ bitRank spLe spPosn v) = 2 * binNum BWLe BWPosn c := by
  have hs' : {a : A | BWPosn a ∧ c a} = Subtype.val '' {z : {y : A // BWPosn y} | c z.val} := by
    ext a
    simp [and_comm]
  rw [binNum, hs', finsum_mem_image pos_injective.injOn,
    finsum_mem_image Subtype.val_injective.injOn, mul_finsum_mem]
  refine finsum_mem_congr rfl fun z _ => ?_
  rw [bitRank_pos, pow_succ, mul_comm]

/-- The value of the high positions. -/
noncomputable def hiW (A : Type) [Language.binWeights.Structure A] [LinearOrder A] (q : A) : ℕ :=
  binNum spLe spPosn (fun v : SPt A q => ∃ y, v = .hi y)

omit [Finite A] in
theorem hiW_eq : hiW A q = ∑ᶠ y : A, 2 ^ bitRank spLe spPosn (SPt.hi y : SPt A q) := by
  have hs : {v : SPt A q | spPosn v ∧ ∃ y, v = .hi y} = SPt.hi '' Set.univ := by
    ext v
    cases v <;> simp [spPosn]
  rw [hiW, binNum, hs, finsum_mem_image hi_injective.injOn, finsum_mem_univ]

theorem le_hiW : Nat.card A * 2 ^ (numPos A + 1) ≤ hiW A q := by
  let := Fintype.ofFinite A
  rw [hiW_eq, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y _ => Nat.pow_le_pow_right (by norm_num) (le_bitRank_hi y)

theorem weight_itm (x : {x : A // BWItem x}) :
    VTWeight (SPt.itm x : SPt A q) = 2 * BWWeight x.val := by
  have hs : {v : SPt A q | spPosn v ∧ spBit (.itm x) v} =
      SPt.pos '' {z : {y : A // BWPosn y} | BWBit x.val z.val} := by
    ext v
    cases v <;> simp [spPosn, spBit]
  change binNum spLe spPosn (spBit (.itm x)) = _
  rw [binNum, hs, sum_pos_image]
  rfl

theorem weight_foc : VTWeight (SPt.foc : SPt A q) = 1 := by
  have hs : {v : SPt A q | spPosn v ∧ spBit .foc v} = {.lo} := by
    ext v
    cases v <;> simp [spPosn, spBit]
  change binNum spLe spPosn (spBit .foc) = _
  rw [binNum, hs, finsum_mem_singleton, bitRank_lo, pow_zero]

omit [Finite A] in
theorem weight_big (z : {z : A // z ≤ q}) : VTWeight (SPt.big z : SPt A q) = hiW A q := by
  change binNum spLe spPosn (spBit (.big z)) = _
  refine binNum_congr fun v => ?_
  cases v <;> simp [spBit]

theorem quota_eq : VTQuotaVal (SPt A q) = 2 * BWTarget A + 1 + hiW A q := by
  have hs : {v : SPt A q | spPosn v ∧ spQuota v} =
      insert .lo (SPt.pos '' {z : {y : A // BWPosn y} | BWTgt z.val} ∪
        {v | spPosn v ∧ ∃ y, v = .hi y}) := by
    ext v
    cases v <;> simp [spPosn, spQuota]
  have hdisj : Disjoint (SPt.pos '' {z : {y : A // BWPosn y} | BWTgt z.val} : Set (SPt A q))
      {v | spPosn v ∧ ∃ y, v = .hi y} := by
    rw [Set.disjoint_left]
    rintro v ⟨z, -, rfl⟩ ⟨-, y, h⟩
    cases h
  change binNum spLe spPosn spQuota = _
  rw [binNum, hs, finsum_mem_insert _ (by simp) (Set.toFinite _),
    finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _), sum_pos_image, bitRank_lo]
  rw [hiW, pow_zero]
  simp only [BWTarget, binNum]
  ring

end ShapleyKnap

end DescriptiveComplexity
