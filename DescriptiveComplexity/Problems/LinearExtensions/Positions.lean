/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.LinearExtensions.Star
import all DescriptiveComplexity.Problems.LinearExtensions.Star
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Linear extensions with forced positions

General lemmas on `DescriptiveComplexity.leCount` for relations in which some
points sit at the same position in every linear extension.

* `DescriptiveComplexity.leCount_sumLex`: the linear extensions of two
  relations put one above the other are the pairs of a linear extension of
  each, and `DescriptiveComplexity.leCount_initial`: a finite type has
  `|X|! * |Xᶜ|!` strict linear orders in which a set `X` is an initial segment.
* `DescriptiveComplexity.topPos`: in a layered relation
  (`DescriptiveComplexity.Layered`) in which every lower point is below some
  top, a top is above exactly the points that the relation puts below it, so
  that every linear extension puts it at the same position. These positions
  are pairwise distinct (`DescriptiveComplexity.Layered.topPos_injective`).
* `DescriptiveComplexity.Layered.leCount_mul_prod_topPos`: the number of
  linear extensions times the positions of the tops is the factorial of the
  number of points. Equivalently, the number of linear extensions is the
  product of the positions that no top occupies
  (`DescriptiveComplexity.Layered.leCount_eq_prod`).
* Modulo a prime `p`: a multiple of `p` that is the position of no top makes
  the count a multiple of `p` (`DescriptiveComplexity.Layered.dvd_leCount`),
  and when the tops occupy the multiples of `p` up to `n * p` and every
  position above `n * p`, the count is `(p - 1) ^ n`
  (`DescriptiveComplexity.Layered.leCount_modEq_of_aligned`), by Wilson's
  theorem.

## The proof of the identity

As for `DescriptiveComplexity.Layered.leCountOn_modEq`, the count is computed
on downward-closed sets, from the greatest top downward. The greatest top `z`
of such a set `P` is above every other point of `P`, so its position is the
number of points of `P`, and it can be removed. The lower points that were
below `z` only are then isolated, and removing them divides the count by a
product of consecutive integers, which are the positions between the set that
is left and `z`.
-/

@[expose] public section

namespace DescriptiveComplexity

/-! ### One relation above another -/

section SumLex

variable {T₁ T₂ : Type}

/-- Putting a linear extension of a relation below a linear extension of
another gives a linear extension of the first relation put below the second. -/
theorem isLinExt_sumLex {S₁ F₁ : T₁ → T₁ → Prop} {S₂ F₂ : T₂ → T₂ → Prop}
    (h₁ : IsLinExt S₁ F₁) (h₂ : IsLinExt S₂ F₂) :
    IsLinExt (Sum.Lex S₁ S₂) (Sum.Lex F₁ F₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | a) h
    · exact h₁.1 a (Sum.lex_inl_inl.1 h)
    · exact h₂.1 a (Sum.lex_inr_inr.1 h)
  · rintro (a | a) (b | b) (c | c) h h'
    · exact Sum.Lex.inl (h₁.2.1 _ _ _ (Sum.lex_inl_inl.1 h) (Sum.lex_inl_inl.1 h'))
    · exact Sum.Lex.sep _ _
    · exact (Sum.lex_inr_inl h').elim
    · exact Sum.Lex.sep _ _
    · exact (Sum.lex_inr_inl h).elim
    · exact (Sum.lex_inr_inl h).elim
    · exact (Sum.lex_inr_inl h').elim
    · exact Sum.Lex.inr (h₂.2.1 _ _ _ (Sum.lex_inr_inr.1 h) (Sum.lex_inr_inr.1 h'))
  · rintro (a | a) (b | b)
    · rcases h₁.2.2.1 a b with h | h | h
      · exact Or.inl (Sum.Lex.inl h)
      · exact Or.inr (Or.inl (Sum.Lex.inl h))
      · exact Or.inr (Or.inr (congrArg Sum.inl h))
    · exact Or.inl (Sum.Lex.sep _ _)
    · exact Or.inr (Or.inl (Sum.Lex.sep _ _))
    · rcases h₂.2.2.1 a b with h | h | h
      · exact Or.inl (Sum.Lex.inr h)
      · exact Or.inr (Or.inl (Sum.Lex.inr h))
      · exact Or.inr (Or.inr (congrArg Sum.inr h))
  · intro x y h
    cases h with
    | inl h => exact Sum.Lex.inl (h₁.2.2.2 _ _ h)
    | inr h => exact Sum.Lex.inr (h₂.2.2.2 _ _ h)
    | sep a b => exact Sum.Lex.sep a b

/-- **The linear extensions of a relation put below another** are the pairs of
a linear extension of each. -/
theorem leCount_sumLex (S₁ : T₁ → T₁ → Prop) (S₂ : T₂ → T₂ → Prop) :
    leCount (Sum.Lex S₁ S₂) = leCount S₁ * leCount S₂ := by
  unfold leCount
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun F =>
        (⟨fun a b => F.val (Sum.inl a) (Sum.inl b),
            F.property.comap Sum.inl_injective fun _ _ h => Sum.Lex.inl h⟩,
          ⟨fun a b => F.val (Sum.inr a) (Sum.inr b),
            F.property.comap Sum.inr_injective fun _ _ h => Sum.Lex.inr h⟩)
      invFun := fun x => ⟨Sum.Lex x.1.val x.2.val, isLinExt_sumLex x.1.property x.2.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨F, hF⟩
    refine Subtype.ext ?_
    funext x y
    rcases x with a | a <;> rcases y with b | b
    · exact propext Sum.lex_inl_inl
    · exact propext ⟨fun _ => hF.2.2.2 _ _ (Sum.Lex.sep a b), fun _ => Sum.Lex.sep a b⟩
    · exact propext ⟨fun h => (Sum.lex_inr_inl h).elim,
        fun h => (hF.asymm h (hF.2.2.2 _ _ (Sum.Lex.sep b a))).elim⟩
    · exact propext Sum.lex_inr_inr
  · rintro ⟨⟨F₁, h₁⟩, ⟨F₂, h₂⟩⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext a b
      exact propext Sum.lex_inl_inl
    · funext a b
      exact propext Sum.lex_inr_inr

end SumLex

/-- **Linear orders with a prescribed initial segment.** A strict linear order
in which every point of `X` is below every point outside `X` is a linear order
of `X` together with a linear order of its complement. -/
theorem leCount_initial {E : Type} [Finite E] (X : Set E) :
    leCount (fun a b : E => a ∈ X ∧ b ∉ X) = X.ncard.factorial * Xᶜ.ncard.factorial := by
  classical
  rw [← leCount_congr (Equiv.Set.sumCompl X)
      (S := Sum.Lex (fun _ _ => False) fun _ _ => False),
    leCount_sumLex, leCount_false, leCount_false, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  rintro (a | a) (b | b)
  · exact ⟨fun h => (Sum.lex_inl_inl.1 h).elim, fun h => (h.2 (by simp)).elim⟩
  · refine ⟨fun _ => ⟨by simp, ?_⟩, fun _ => Sum.Lex.sep a b⟩
    rw [Equiv.Set.sumCompl_apply_inr]
    exact b.property
  · exact ⟨fun h => (Sum.lex_inr_inl h).elim, fun h => (a.property (by simpa using h.1)).elim⟩
  · exact ⟨fun h => (Sum.lex_inr_inr.1 h).elim, fun h => (a.property (by simpa using h.1)).elim⟩

/-! ### The positions of the tops of a layered relation -/

section Positions

variable {T : Type} {S : T → T → Prop} {Top : T → Prop}

/-- The position of a top in every linear extension: the number of points below it, plus one. -/
noncomputable def topPos (S : T → T → Prop) (Top : T → Prop) (k : T) : ℕ :=
  (topsBelow S Top k).ncard + (lowBelow S Top k).ncard + 1

/-- The position of a point counts the points below it. -/
theorem topPos_eq [Finite T] (S : T → T → Prop) (Top : T → Prop) (k : T) :
    topPos S Top k = {a | S a k}.ncard + 1 := by
  rw [topPos, ← Set.ncard_union_eq]
  · congr 2
    ext a
    constructor
    · rintro (h | h) <;> exact h.2
    · intro h
      by_cases ht : Top a
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, h⟩
  · rw [Set.disjoint_left]
    exact fun a ha ha' => ha'.1 ha.1

/-- A position is positive. -/
theorem topPos_pos (S : T → T → Prop) (Top : T → Prop) (k : T) : 0 < topPos S Top k :=
  Nat.succ_pos _

/-- The position of a top is at most the number of points. -/
theorem Layered.topPos_le [Finite T] (L : Layered S Top) {k : T} (_hk : Top k) :
    topPos S Top k ≤ Nat.card T := by
  rw [topPos_eq, ← Set.ncard_insert_of_notMem fun h : k ∈ {a | S a k} => L.irrefl k h,
    ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- Two tops have different positions. -/
theorem Layered.topPos_injective [Finite T] (L : Layered S Top) {k k' : T} (hk : Top k)
    (hk' : Top k') (h : topPos S Top k = topPos S Top k') : k = k' := by
  have key : ∀ a b, S a b → topPos S Top a < topPos S Top b := by
    intro a b hab
    rw [topPos_eq, topPos_eq, Nat.add_lt_add_iff_right]
    refine Set.ncard_lt_ncard ⟨fun c hc => L.trans _ _ _ hc hab, fun hsub => ?_⟩
    exact L.irrefl a (hsub hab)
  rcases L.total k k' hk hk' with h' | h' | h'
  · exact absurd h (key _ _ h').ne
  · exact absurd h (key _ _ h').ne'
  · exact h'

private theorem factorial_mul_prod (n m : ℕ) :
    n.factorial * ∏ j ∈ Finset.range m, (n + j + 1) = (n + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ, mul_comm]

private theorem prod_Icc_eq_prod_range (f : ℕ → ℕ) (M : ℕ) :
    ∏ x ∈ Finset.Icc 1 M, f x = ∏ j ∈ Finset.range M, f (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' f 0 M 1]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- The identity on a downward-closed set in which every lower point is below
a top. -/
private theorem Layered.leCountOn_mul_finprod_topPos [Finite T] (L : Layered S Top) :
    ∀ (n : ℕ) (P : Set T), {k | k ∈ P ∧ Top k}.ncard = n → (∀ a k, k ∈ P → S a k → a ∈ P) →
      (∀ b ∈ P, ¬Top b → ∃ k ∈ P, S b k) →
      leCountOn S P * ∏ᶠ k ∈ {k | k ∈ P ∧ Top k}, topPos S Top k = P.ncard.factorial := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hD hE
  by_cases h : ∃ k ∈ P, Top k
  swap
  · have hP : P = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      by_cases hat : Top a
      · exact h ⟨a, ha, hat⟩
      · obtain ⟨k, hk, hak⟩ := hE a ha hat
        exact h ⟨k, hk, L.top _ _ hak⟩
    rw [leCountOn_of_eq_empty S hP]
    subst hP
    simp
  obtain ⟨z, hz, hzt, hmax⟩ := L.exists_greatest h
  have hbelow : ∀ a ∈ P, a ≠ z → S a z := by
    intro a ha hne
    by_cases hat : Top a
    · exact (hmax a ha hat).resolve_left hne
    · obtain ⟨k, hk, hak⟩ := hE a ha hat
      rcases hmax k hk (L.top _ _ hak) with h' | h'
      · rw [← h']
        exact hak
      · exact L.trans _ _ _ hak h'
  have habove : ∀ a ∈ P, ¬S z a := by
    intro a ha hza
    by_cases hne : a = z
    · rw [hne] at hza
      exact L.irrefl z hza
    · exact L.irrefl z (L.trans _ _ _ hza (hbelow a ha hne))
  obtain ⟨I, hI⟩ : ∃ I : Set T, I = {b | ¬Top b ∧ S b z ∧ ∀ k, S b k → ¬S k z} := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Set T, P' = (P \ {z}) \ I := ⟨_, rfl⟩
  have hmem : ∀ a, a ∈ P' ↔ S a z ∧ (Top a ∨ ∃ k, S a k ∧ S k z) := by
    intro a
    rw [hP', hI]
    constructor
    · rintro ⟨⟨ha, hne⟩, hnI⟩
      have haz := hbelow a ha hne
      refine ⟨haz, ?_⟩
      by_contra hcon
      rw [not_or, not_exists] at hcon
      exact hnI ⟨hcon.1, haz, fun k hak hkz => hcon.2 k ⟨hak, hkz⟩⟩
    · rintro ⟨haz, hor⟩
      refine ⟨⟨hD a z hz haz, fun hne => ?_⟩, fun hin => ?_⟩
      · rw [Set.mem_singleton_iff.mp hne] at haz
        exact L.irrefl z haz
      · rcases hor with hat | ⟨k, hak, hkz⟩
        · exact hin.1 hat
        · exact hin.2.2 k hak hkz
  have hD' : ∀ a k, k ∈ P' → S a k → a ∈ P' := by
    intro a k hk hak
    have hkz := ((hmem k).1 hk).1
    exact (hmem a).2 ⟨L.trans _ _ _ hak hkz, Or.inr ⟨k, hak, hkz⟩⟩
  have hE' : ∀ b ∈ P', ¬Top b → ∃ k ∈ P', S b k := by
    intro b hb hbt
    obtain ⟨k, hbk, hkz⟩ := ((hmem b).1 hb).2.resolve_left hbt
    exact ⟨k, (hmem k).2 ⟨hkz, Or.inl (L.top _ _ hbk)⟩, hbk⟩
  have htops' : {k | k ∈ P' ∧ Top k} = topsBelow S Top z := by
    ext a
    exact ⟨fun ha => ⟨ha.2, ((hmem a).1 ha.1).1⟩,
      fun ha => ⟨(hmem a).2 ⟨ha.2, Or.inl ha.1⟩, ha.1⟩⟩
  have hzn : z ∉ topsBelow S Top z := fun h => L.irrefl z h.2
  have hn' : n = (topsBelow S Top z).ncard + 1 := by
    rw [← hn, tops_eq_insert hD hz hzt hmax, Set.ncard_insert_of_notMem hzn]
  have hIsub : I ⊆ P \ {z} := by
    rw [hI]
    rintro b ⟨hbt, hbz, -⟩
    refine ⟨hD b z hz hbz, fun hne => hbt ?_⟩
    rw [Set.mem_singleton_iff.mp hne]
    exact hzt
  have hpeel : leCountOn S P =
      leCountOn S P' * ∏ j ∈ Finset.range I.ncard, (P'.ncard + j + 1) := by
    rw [leCountOn_eq_of_greatest S hz hbelow habove, hP']
    refine leCountOn_eq_mul_prod_of_isolated S hIsub ?_
    rw [hI]
    rintro b ⟨hbt, hbz, hb⟩ a ⟨ha, hne⟩
    exact ⟨fun hab => hbt (L.top _ _ hab), fun hba => hb a hba (hbelow a ha hne)⟩
  have hcard : P.ncard = P'.ncard + I.ncard + 1 := by
    rw [hP', Set.ncard_sdiff_add_ncard_of_subset hIsub, Set.ncard_sdiff_singleton_add_one hz]
  have hbz : {a | S a z} = P \ {z} := by
    ext a
    exact ⟨fun h => ⟨hD a z hz h, fun e => L.irrefl z (Set.mem_singleton_iff.mp e ▸ h)⟩,
      fun h => hbelow a h.1 h.2⟩
  have hpos : topPos S Top z = P.ncard := by
    rw [topPos_eq, hbz, Set.ncard_sdiff_singleton_add_one hz]
  have ih' := ih (topsBelow S Top z).ncard (by omega) P' (by rw [htops']) hD' hE'
  rw [htops'] at ih'
  rw [tops_eq_insert hD hz hzt hmax, finprod_mem_insert _ hzn (Set.toFinite _), hpos, hpeel]
  have e : ∀ a b c d : ℕ, a * b * (c * d) = a * d * b * c := fun a b c d => by ring
  rw [e, ih', factorial_mul_prod, hcard, Nat.factorial_succ, mul_comm]

/-- **The count times the positions of the tops is the factorial of the size.** -/
theorem Layered.leCount_mul_prod_topPos [Finite T] (L : Layered S Top)
    (hlow : ∀ b, ¬Top b → ∃ k, S b k) :
    leCount S * ∏ᶠ k : {k : T // Top k}, topPos S Top k.val = (Nat.card T).factorial := by
  have main := L.leCountOn_mul_finprod_topPos _ Set.univ rfl (fun _ _ _ _ => trivial)
    fun b _ hb => (hlow b hb).imp fun _ h => ⟨trivial, h⟩
  rw [leCountOn_univ, Set.ncard_univ] at main
  rw [← main, finprod_subtype_eq_finprod_cond]
  congr 1
  refine finprod_congr fun k => ?_
  exact finprod_congr_Prop (propext ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩) fun _ => rfl

open Classical in
/-- **The count is the product of the positions that no top occupies.** -/
theorem Layered.leCount_eq_prod [Finite T] (L : Layered S Top)
    (hlow : ∀ b, ¬Top b → ∃ k, S b k) :
    leCount S =
      ∏ x ∈ Finset.Icc 1 (Nat.card T) with ¬∃ k, Top k ∧ topPos S Top k = x, x := by
  obtain ⟨tops, htops⟩ : ∃ tops : Finset T, ∀ k, k ∈ tops ↔ Top k :=
    ⟨(Set.toFinite {k | Top k}).toFinset, fun k => by simp⟩
  have hprod : ∏ᶠ k : {k : T // Top k}, topPos S Top k.val =
      ∏ x ∈ tops.image (topPos S Top), x := by
    rw [Finset.prod_image fun a ha b hb h =>
        L.topPos_injective ((htops a).1 ha) ((htops b).1 hb) h,
      finprod_subtype_eq_finprod_cond]
    exact finprod_cond_eq_prod_of_cond_iff _ fun {k} _ => (htops k).symm
  have hsub : tops.image (topPos S Top) ⊆ Finset.Icc 1 (Nat.card T) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_Icc.2 ⟨topPos_pos S Top k, L.topPos_le ((htops k).1 hk)⟩
  have hfilter : (Finset.Icc 1 (Nat.card T)).filter
      (fun x => ¬∃ k, Top k ∧ topPos S Top k = x) =
      Finset.Icc 1 (Nat.card T) \ tops.image (topPos S Top) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, htops]
  have hpos : 0 < ∏ x ∈ tops.image (topPos S Top), x := by
    refine Finset.prod_pos fun x hx => ?_
    exact (Finset.mem_Icc.1 (hsub hx)).1
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [hfilter, Finset.prod_sdiff hsub, prod_Icc_eq_prod_range,
    Finset.prod_range_add_one_eq_factorial, ← hprod]
  exact L.leCount_mul_prod_topPos hlow

/-- A multiple of `p` that is the position of no top makes the count a multiple of `p`. -/
theorem Layered.dvd_leCount [Finite T] (L : Layered S Top) (hlow : ∀ b, ¬Top b → ∃ k, S b k)
    {p : ℕ} (_hp : p.Prime) {x : ℕ} (hx : 0 < x) (hxN : x ≤ Nat.card T) (hpx : p ∣ x)
    (hno : ∀ k, Top k → topPos S Top k ≠ x) : p ∣ leCount S := by
  classical
  rw [L.leCount_eq_prod hlow]
  refine hpx.trans (Finset.dvd_prod_of_mem _ ?_)
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hx, hxN⟩, fun ⟨k, hk, h⟩ => hno k hk h⟩

/-- The product of the numbers up to `n * p` that are not multiples of the
prime `p = q + 1` is `q ^ n` modulo `p`. -/
private theorem prod_range_not_dvd {q : ℕ} (hq : (q + 1).Prime) (n : ℕ) :
    ∏ j ∈ Finset.range (n * (q + 1)), (if ¬(q + 1) ∣ j + 1 then j + 1 else 1) ≡
      q ^ n [MOD q + 1] := by
  induction n with
  | zero => simp [Nat.ModEq.refl]
  | succ n ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, pow_succ]
    refine ih.mul ?_
    have hlast : (q + 1) ∣ n * (q + 1) + q + 1 := ⟨n + 1, by ring⟩
    rw [Finset.prod_range_succ, ite_eq_right (not_not.2 hlast), mul_one]
    refine (Nat.ModEq.prod (g := fun j => j + 1) fun j hj => ?_).trans ?_
    · have hj' : j < q := Finset.mem_range.1 hj
      have hnd : ¬(q + 1) ∣ n * (q + 1) + j + 1 := by
        rw [add_assoc, Nat.dvd_add_right (Dvd.intro_left n rfl)]
        intro hd
        have := Nat.le_of_dvd (Nat.succ_pos j) hd
        omega
      rw [ite_eq_left hnd, Nat.ModEq, add_assoc, Nat.mul_add_mod']
    · rw [Finset.prod_range_add_one_eq_factorial]
      exact factorial_modEq hq

/-- When the positions of the tops are the multiples of `p` up to `n * p` and all the positions
above `n * p`, the count is `(p - 1) ^ n` modulo `p`. -/
theorem Layered.leCount_modEq_of_aligned [Finite T] (L : Layered S Top)
    (hlow : ∀ b, ¬Top b → ∃ k, S b k) {p : ℕ} (hp : p.Prime) (n : ℕ)
    (hn : n * p ≤ Nat.card T)
    (h : ∀ x, 0 < x → x ≤ Nat.card T → ((∃ k, Top k ∧ topPos S Top k = x) ↔ p ∣ x ∨ n * p < x)) :
    leCount S ≡ (p - 1) ^ n [MOD p] := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [Nat.add_sub_cancel]
  have hfilter : (Finset.Icc 1 (Nat.card T)).filter
      (fun x => ¬∃ k, Top k ∧ topPos S Top k = x) =
      (Finset.Icc 1 (n * (q + 1))).filter fun x => ¬(q + 1) ∣ x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      rw [h x h₁ h₂, not_or] at h₃
      exact ⟨⟨h₁, by omega⟩, h₃.1⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      have h₂' : x ≤ Nat.card T := h₂.trans hn
      refine ⟨⟨h₁, h₂'⟩, ?_⟩
      rw [h x h₁ h₂', not_or]
      exact ⟨h₃, by omega⟩
  rw [L.leCount_eq_prod hlow, hfilter, Finset.prod_filter, prod_Icc_eq_prod_range]
  exact prod_range_not_dvd hp n

end Positions

end DescriptiveComplexity
