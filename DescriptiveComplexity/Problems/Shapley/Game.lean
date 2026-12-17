/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Defs
public import DescriptiveComplexity.Problems.LinearExtensions.Count
public import DescriptiveComplexity.Problems.LinearExtensions.Positions
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Shapley value of a cooperative game

The **Shapley value** ([Shapley 1953][shapley1953value]) of a player `i` in a
cooperative game `v` on `n` players is the average, over the coalitions `S`
not containing `i` weighted by `|S|! (n - 1 - |S|)! / n!`, of the marginal
contribution `v (S ∪ {i}) - v S` of `i` (`DescriptiveComplexity.shapleyValue`).

* `DescriptiveComplexity.card_predecessors_eq`: the strict linear orders of
  the players in which the players before `i` are exactly those of a coalition
  `S` not containing `i` are `|S|! (n - 1 - |S|)!` in number.
* `DescriptiveComplexity.card_pivotal_eq_sum`: so the orders in which `i` is
  **pivotal** (the players before it lose, and win once it joins them) are
  counted by summing these numbers over the coalitions in which `i` is.
* `DescriptiveComplexity.factorial_mul_shapleyValue`: for a simple monotone
  game, `n !` times the Shapley value is that number of orders.
* `DescriptiveComplexity.sharpShapleyShubik_eq_shapleyValue`: the count of
  `DescriptiveComplexity.SharpShapleyShubik` is `n !` times the Shapley value
  of the game a weighted voting instance defines on its players
  (`DescriptiveComplexity.votingGame`); `DescriptiveComplexity.sharpShapleyShubik_eq_sum`
  is the same count as a sum over coalitions.
-/

@[expose] public section

namespace DescriptiveComplexity

/-! ### The Shapley value -/

section Game

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The **Shapley value** of the player `i` in the cooperative game `v`. -/
noncomputable def shapleyValue (v : Finset N → ℚ) (i : N) : ℚ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    ((S.card.factorial * (Fintype.card N - 1 - S.card).factorial : ℕ) : ℚ) /
      (Fintype.card N).factorial * (v (insert i S) - v S)

open Classical in
/-- The points that come before `i` in the relation `F`. -/
noncomputable def predecessors (F : N → N → Prop) (i : N) : Finset N :=
  Finset.univ.filter fun x => F x i

omit [DecidableEq N] in
/-- The predecessors of `i` are the points before it. -/
theorem mem_predecessors {F : N → N → Prop} {i x : N} : x ∈ predecessors F i ↔ F x i := by
  simp [predecessors]

/-- The relation forcing the points of `S` first, then `i`, then the others. -/
private def splitRel (S : Finset N) (i : N) (a b : N) : Prop :=
  (a ∈ S ∧ b ∉ S) ∨ (a = i ∧ b ∉ S ∧ b ≠ i)

/-- The universe, split into `S`, then `i`, then the others. -/
private def splitEquiv (S : Finset N) (i : N) (hi : i ∉ S) :
    N ≃ ({x // x ∈ S} ⊕ (Unit ⊕ {x // x ∉ S ∧ x ≠ i})) where
  toFun x := if h : x ∈ S then Sum.inl ⟨x, h⟩ else
    if h' : x = i then Sum.inr (Sum.inl ()) else Sum.inr (Sum.inr ⟨x, h, h'⟩)
  invFun
    | Sum.inl a => a.val
    | Sum.inr (Sum.inl _) => i
    | Sum.inr (Sum.inr b) => b.val
  left_inv x := by
    by_cases h : x ∈ S
    · simp [h]
    · by_cases h' : x = i
      · subst h'; simp [h]
      · simp [h, h']
  right_inv := by
    rintro (a | _ | b)
    · simp [a.property]
    · simp [hi]
    · simp [b.property.1, b.property.2]

omit [DecidableEq N] in
/-- **Orders with prescribed predecessors.** The strict linear orders in which
the points before `i` are exactly those of `S`, a set not containing `i`, are
`|S|! (n - 1 - |S|)!` in number. -/
theorem card_predecessors_eq (S : Finset N) {i : N} (hi : i ∉ S) :
    Nat.card {F : N → N → Prop // IsLinExt (fun _ _ => False) F ∧ predecessors F i = S} =
      S.card.factorial * (Fintype.card N - 1 - S.card).factorial := by
  classical
  have h1 : Nat.card {F : N → N → Prop // IsLinExt (fun _ _ => False) F ∧
      predecessors F i = S} = leCount (splitRel S i) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ⟨fun ⟨hF, hp⟩ => ?_,
      fun hF => ⟨hF.mono fun _ _ h => h.elim, ?_⟩⟩)
    · have hb : ∀ b, b ∉ S → b ≠ i → F i b := by
        intro b hb hbi
        rcases hF.2.2.1 i b with h | h | h
        · exact h
        · exact absurd (hp ▸ mem_predecessors.mpr h) hb
        · exact absurd h.symm hbi
      refine ⟨hF.1, hF.2.1, hF.2.2.1, ?_⟩
      rintro a b (⟨ha, hb'⟩ | ⟨rfl, hb', hbi⟩)
      · have hai : F a i := mem_predecessors.mp (hp ▸ ha)
        by_cases hbi : b = i
        · exact hbi ▸ hai
        · exact hF.2.1 _ _ _ hai (hb b hb' hbi)
      · exact hb b hb' hbi
    · ext x
      rw [mem_predecessors]
      refine ⟨fun h => ?_, fun h => hF.2.2.2 _ _ (Or.inl ⟨h, hi⟩)⟩
      by_contra hx
      have hxi : x ≠ i := fun e => hF.1 x (e ▸ h)
      exact hF.asymm h (hF.2.2.2 _ _ (Or.inr ⟨rfl, hx, hxi⟩))
  have h2 : leCount (splitRel S i) = leCount (Sum.Lex (fun _ _ : {x // x ∈ S} => False)
      (Sum.Lex (fun _ _ : Unit => False) fun _ _ : {x // x ∉ S ∧ x ≠ i} => False)) := by
    refine leCount_congr (splitEquiv S i hi) fun x y => ?_
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hx' : x = i <;>
      by_cases hy' : y = i <;> simp_all [splitRel, splitEquiv]
  have hcard : Nat.card {x // x ∉ S ∧ x ≠ i} = Fintype.card N - 1 - S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : Finset.univ.filter (fun x => x ∉ S ∧ x ≠ i) = Finset.univ \ insert i S := by
      ext x; simp [not_or, and_comm]
    rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_insert_of_notMem hi, Finset.card_univ]
    omega
  rw [h1, h2, leCount_sumLex, leCount_sumLex, leCount_false, leCount_false, leCount_false,
    hcard]
  simp

/-- **The orders in which a player is pivotal**, counted by coalitions: each
coalition `S` in which `i` is pivotal contributes the `|S|! (n - 1 - |S|)!`
orders in which `S` is the set of players before `i`. -/
theorem card_pivotal_eq_sum (v : Finset N → ℚ) (i : N) :
    Nat.card {F : N → N → Prop // IsLinExt (fun _ _ => False) F ∧
        v (insert i (predecessors F i)) = 1 ∧ v (predecessors F i) = 0} =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        if v (insert i S) = 1 ∧ v S = 0 then
          S.card.factorial * (Fintype.card N - 1 - S.card).factorial else 0 := by
  let L := {F : N → N → Prop // IsLinExt (fun _ _ => False) F}
  let _ : Fintype L := Fintype.ofFinite L
  have hcount : ∀ (Q : Finset N → Prop) [DecidablePred Q],
      Nat.card {F : N → N → Prop // IsLinExt (fun _ _ => False) F ∧ Q (predecessors F i)} =
        ∑ F : L, if Q (predecessors F.val i) then 1 else 0 := by
    intro Q _
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun F : N → N → Prop => IsLinExt (fun _ _ => False) F)
      fun F => Q (predecessors F i)), Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter]
  have hmem : ∀ F : L, predecessors F.val i ∈ (Finset.univ.erase i).powerset := by
    intro F
    rw [Finset.mem_powerset]
    intro x hx
    rw [mem_predecessors] at hx
    exact Finset.mem_erase.mpr ⟨fun e => F.property.1 x (e ▸ hx), Finset.mem_univ _⟩
  rw [hcount (fun S => v (insert i S) = 1 ∧ v S = 0)]
  have hS : ∀ S ∈ (Finset.univ.erase i).powerset,
      (if v (insert i S) = 1 ∧ v S = 0 then
          S.card.factorial * (Fintype.card N - 1 - S.card).factorial else 0) =
        ∑ F : L, if predecessors F.val i = S ∧ (v (insert i S) = 1 ∧ v S = 0) then 1 else 0 := by
    intro S hS
    have hi : i ∉ S := fun h => by simpa using Finset.mem_powerset.mp hS h
    rw [← card_predecessors_eq S hi, hcount (· = S)]
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl hS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  symm
  rw [Finset.sum_congr rfl (g := fun S => if predecessors F.val i = S then
      (if v (insert i (predecessors F.val i)) = 1 ∧ v (predecessors F.val i) = 0 then 1 else 0)
      else 0) (fun S _ => by by_cases e : predecessors F.val i = S <;> simp [e]),
    Finset.sum_ite_eq]
  simp [hmem F]

/-- **The Shapley value of a simple monotone game, by orders.** When every
coalition wins (`1`) or loses (`0`) and joining a winning coalition never
makes it lose, `n !` times the Shapley value of `i` is the number of strict
linear orders of the players in which `i` is pivotal. -/
theorem factorial_mul_shapleyValue {v : Finset N → ℚ} (hv : ∀ S, v S = 0 ∨ v S = 1)
    (hmono : ∀ S T, S ⊆ T → v S ≤ v T) (i : N) :
    ((Fintype.card N).factorial : ℚ) * shapleyValue v i =
      Nat.card {F : N → N → Prop // IsLinExt (fun _ _ => False) F ∧
        v (insert i (predecessors F i)) = 1 ∧ v (predecessors F i) = 0} := by
  classical
  rw [card_pivotal_eq_sum, shapleyValue, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hfac : ((Fintype.card N).factorial : ℚ) ≠ 0 := by positivity
  rw [← mul_assoc, mul_div_cancel₀ _ hfac]
  have hle := hmono S (insert i S) (Finset.subset_insert i S)
  rcases hv S with h0 | h1 <;> rcases hv (insert i S) with h0' | h1'
  · simp [h0, h0']
  · simp [h0, h1']
  · rw [h1, h0'] at hle; norm_num at hle
  · simp [h1, h1']

end Game

/-! ### Weighted voting games -/

section Voting

open FirstOrder Language

variable (A : Type) [Language.voting.Structure A]

open Classical in
/-- The cooperative game of a weighted voting instance, on its players: a
coalition is worth `1` when it wins and `0` when it loses. -/
noncomputable def votingGame : Finset {x : A // VTPlayer x} → ℚ := fun S =>
  if VTWins (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ S) then 1 else 0

variable {A}

/-- A larger coalition weighs at least as much. -/
private theorem vtSum_mono [Finite A] {S T : A → Prop} (h : ∀ x, S x → T x) :
    VTSum S ≤ VTSum T := by
  unfold VTSum
  have hsub : {i : A | VTPlayer i ∧ S i} ⊆ {i : A | VTPlayer i ∧ T i} :=
    fun x hx => ⟨hx.1, h x hx.2⟩
  have := finsum_mem_add_sdiff (f := fun i : A => VTWeight i) hsub (Set.toFinite _)
  omega

private theorem votingGame_eq_one {S : Finset {x : A // VTPlayer x}} :
    votingGame A S = 1 ↔ VTWins (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ S) := by
  unfold votingGame; split_ifs with h <;> simp [h]

private theorem votingGame_eq_zero {S : Finset {x : A // VTPlayer x}} :
    votingGame A S = 0 ↔ ¬VTWins (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ S) := by
  unfold votingGame; split_ifs with h <;> simp [h]

private theorem votingGame_monotone [Finite A] (S T : Finset {x : A // VTPlayer x})
    (h : S ⊆ T) : votingGame A S ≤ votingGame A T := by
  unfold votingGame
  split_ifs with hS hT hT
  · exact le_rfl
  · exact absurd (le_trans hS (vtSum_mono fun x ⟨hx, hm⟩ => ⟨hx, h hm⟩)) hT
  · norm_num
  · exact le_rfl

variable [Fintype {x : A // VTPlayer x}] [DecidableEq A]

/-- Being pivotal in an ordering, read on the players. -/
private theorem isPivotal_iff {F : A → A → Prop} {G : {x : A // VTPlayer x} →
    {x : A // VTPlayer x} → Prop} (hpl : ∀ x y, F x y → VTPlayer x ∧ VTPlayer y)
    (hG : ∀ a b, G a b ↔ F a.val b.val) {f : A} (hp : VTPlayer f) :
    IsPivotal F f ↔ ¬VTWins (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ predecessors G ⟨f, hp⟩) ∧
      VTWins (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ insert ⟨f, hp⟩ (predecessors G ⟨f, hp⟩)) := by
  have e1 : (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ predecessors G ⟨f, hp⟩) = fun x => F x f := by
    funext x
    refine propext ⟨fun ⟨_, hm⟩ => (hG _ _).mp (mem_predecessors.mp hm), fun hx =>
      ⟨(hpl _ _ hx).1, mem_predecessors.mpr ((hG _ _).mpr hx)⟩⟩
  have e2 : (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ insert ⟨f, hp⟩ (predecessors G ⟨f, hp⟩)) =
      fun x => F x f ∨ x = f := by
    funext x
    refine propext ⟨fun ⟨_, hm⟩ => ?_, fun hx => ?_⟩
    · rcases Finset.mem_insert.mp hm with e | hm
      · exact Or.inr (congrArg Subtype.val e)
      · exact Or.inl ((hG _ _).mp (mem_predecessors.mp hm))
    · rcases hx with hx | rfl
      · exact ⟨(hpl _ _ hx).1, Finset.mem_insert_of_mem
          (mem_predecessors.mpr ((hG _ _).mpr hx))⟩
      · exact ⟨hp, Finset.mem_insert_self _ _⟩
  rw [e1, e2]
  rfl

/-- The orderings counted by `SharpShapleyShubik` are the orders of the
players in which the focus is pivotal for `votingGame`. -/
private noncomputable def shapleyOrderEquivPivotal (h : VTWellFormed A) {f : A} (hf : VTFocus f)
    (hp : VTPlayer f) :
    {F : A → A → Prop // ShapleyOrder A F} ≃
      {G : {x : A // VTPlayer x} → {x : A // VTPlayer x} → Prop //
        IsLinExt (fun _ _ => False) G ∧
        votingGame A (insert ⟨f, hp⟩ (predecessors G ⟨f, hp⟩)) = 1 ∧
        votingGame A (predecessors G ⟨f, hp⟩) = 0} where
  toFun F :=
    ⟨fun a b => F.val a.val b.val, by
      obtain ⟨_, ⟨hpl, hirr, htr, htot⟩, hpiv⟩ := F.property
      refine ⟨⟨fun a => hirr _, fun a b c => htr _ _ _, fun a b => ?_, fun _ _ h => h.elim⟩, ?_⟩
      · rcases htot a.val b.val a.property b.property with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Subtype.ext h))
      · obtain ⟨h1, h2⟩ := (isPivotal_iff hpl (fun _ _ => Iff.rfl) hp).mp (hpiv f hf)
        exact ⟨votingGame_eq_one.mpr h2, votingGame_eq_zero.mpr h1⟩⟩
  invFun G :=
    ⟨fun x y => ∃ hx hy, G.val ⟨x, hx⟩ ⟨y, hy⟩, by
      obtain ⟨⟨hirr, htr, htot, _⟩, h1, h0⟩ := G.property
      have hpl : ∀ x y, (∃ hx hy, G.val ⟨x, hx⟩ ⟨y, hy⟩) → VTPlayer x ∧ VTPlayer y :=
        fun _ _ ⟨hx, hy, _⟩ => ⟨hx, hy⟩
      refine ⟨h, ⟨hpl, fun x ⟨_, _, hx⟩ => hirr _ hx, fun x y z ⟨hx, _, hxy⟩ ⟨_, hz, hyz⟩ =>
        ⟨hx, hz, htr _ _ _ hxy hyz⟩, fun x y hx hy => ?_⟩, fun g hg => ?_⟩
      · rcases htot ⟨x, hx⟩ ⟨y, hy⟩ with e | e | e
        · exact Or.inl ⟨hx, hy, e⟩
        · exact Or.inr (Or.inl ⟨hy, hx, e⟩)
        · exact Or.inr (Or.inr (congrArg Subtype.val e))
      · obtain ⟨f₀, _, _, hu⟩ := h.2.2
        have hgf : g = f := (hu g hg).trans (hu f hf).symm
        subst hgf
        exact (isPivotal_iff hpl (fun a b => ⟨fun e => ⟨a.property, b.property, e⟩,
          fun ⟨_, _, e⟩ => e⟩) hp).mpr ⟨votingGame_eq_zero.mp h0, votingGame_eq_one.mp h1⟩⟩
  left_inv F := Subtype.ext (funext fun x => funext fun y => propext
    ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨(F.property.2.1.1 _ _ e).1, (F.property.2.1.1 _ _ e).2, e⟩⟩)
  right_inv G := Subtype.ext (funext fun a => funext fun b => propext
    ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨a.property, b.property, e⟩⟩)

/-- **#Shapley–Shubik computes a Shapley value**: on a well-formed instance,
the count is `n !` times the Shapley value of the focus in the game of the
instance, `n` the number of players. -/
theorem sharpShapleyShubik_eq_shapleyValue (h : VTWellFormed A) {f : A}
    (hf : VTFocus f) (hp : VTPlayer f) :
    (SharpShapleyShubik A : ℚ) =
      ((Nat.card {x : A // VTPlayer x}).factorial : ℚ) * shapleyValue (votingGame A) ⟨f, hp⟩ := by
  have : Finite A := h.1
  rw [Nat.card_eq_fintype_card, factorial_mul_shapleyValue
    (fun S => by unfold votingGame; split_ifs <;> simp) votingGame_monotone,
    sharpShapleyShubik_apply, Nat.card_congr (shapleyOrderEquivPivotal h hf hp)]

open Classical in
/-- **#Shapley–Shubik as a sum over coalitions**: on a well-formed instance,
the count sums `|T|! (n - 1 - |T|)!` over the coalitions `T` of players other
than the focus that lose, and win once the focus joins them. -/
theorem sharpShapleyShubik_eq_sum (h : VTWellFormed A) {f : A}
    (hf : VTFocus f) (hp : VTPlayer f) :
    SharpShapleyShubik A =
      ∑ T ∈ (Finset.univ.erase (⟨f, hp⟩ : {x : A // VTPlayer x})).powerset,
        if ¬VTWins (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ T) ∧
            VTWins (fun x => ∃ h : VTPlayer x, ⟨x, h⟩ ∈ insert ⟨f, hp⟩ T) then
          T.card.factorial * (Nat.card {x : A // VTPlayer x} - 1 - T.card).factorial
        else 0 := by
  rw [sharpShapleyShubik_apply, Nat.card_congr (shapleyOrderEquivPivotal h hf hp),
    card_pivotal_eq_sum, Nat.card_eq_fintype_card]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact if_congr (by rw [votingGame_eq_one, votingGame_eq_zero, and_comm]) rfl rfl

end Voting

end DescriptiveComplexity
