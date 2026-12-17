/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Matchings.Defs
public import DescriptiveComplexity.Problems.CycleCover.Defs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pendant vertices: the matchings of each size, as a polynomial

The combinatorial core of the reduction from counting cycle covers to
counting matchings. The **double cover** of a relation `R` on `A` is the
bipartite graph with a left copy and a right copy of every element, the left
copy of `u` joined to the right copy of `v` when `R u v`. Its matchings are
the **partial covers** of `R` (`DescriptiveComplexity.IsPartialCover`):
relations along `R` in which every element has at most one successor and at
most one predecessor. Those with `|A|` pairs are the cycle covers
(`DescriptiveComplexity.isCycleCover_iff`).

Attach to every vertex of the double cover the elements of a set `W` as
*pendant* vertices, each joined to that vertex alone
(`DescriptiveComplexity.pendEdge`). A matching of the result is a partial
cover together with, for each vertex it leaves uncovered, at most one of its
pendant vertices (`DescriptiveComplexity.pendMatchEquiv`). A partial cover
with `k` pairs leaves `2 (n - k)` vertices uncovered, so the number of
matchings is

`∑ F, ((|W| + 1) ^ 2) ^ (n - k(F))`

(`DescriptiveComplexity.card_pendMatching`): a polynomial in `(|W| + 1) ^ 2`
whose coefficient of degree `n - k` is the number of partial covers with `k`
pairs (`DescriptiveComplexity.sum_pow_pairCount`), the constant one being the
number of cycle covers.
-/

@[expose] public section

namespace DescriptiveComplexity

variable {A W : Type}

/-! ### Partial covers -/

/-- **`F` is a partial cover of `R`**: a relation along `R` in which every
element has at most one successor and at most one predecessor. -/
def IsPartialCover (R F : A → A → Prop) : Prop :=
  (∀ x y z, F x y → F x z → y = z) ∧ (∀ x y z, F x z → F y z → x = y) ∧ ∀ x y, F x y → R x y

/-- The number of pairs of a relation. -/
noncomputable def pairCount (F : A → A → Prop) : ℕ :=
  Nat.card {q : A × A // F q.1 q.2}

/-- The pairs of a relation in which every element has at most one successor
are its sources. -/
private noncomputable def pairsEquivDom {F : A → A → Prop} (h : ∀ x y z, F x y → F x z → y = z) :
    {q : A × A // F q.1 q.2} ≃ {u : A // ∃ v, F u v} :=
  Equiv.ofBijective (fun q => ⟨q.val.1, q.val.2, q.property⟩)
    ⟨fun q q' hqq' => by
      have h1 : q.val.1 = q'.val.1 := congrArg Subtype.val hqq'
      have h2 : q.val.2 = q'.val.2 := h _ _ _ q.property (h1 ▸ q'.property)
      exact Subtype.ext (Prod.ext h1 h2),
     fun u => ⟨⟨(u.val, u.property.choose), u.property.choose_spec⟩, rfl⟩⟩

/-- The pairs of a relation in which every element has at most one
predecessor are its targets. -/
private noncomputable def pairsEquivRan {F : A → A → Prop} (h : ∀ x y z, F x z → F y z → x = y) :
    {q : A × A // F q.1 q.2} ≃ {v : A // ∃ u, F u v} :=
  Equiv.ofBijective (fun q => ⟨q.val.2, q.val.1, q.property⟩)
    ⟨fun q q' hqq' => by
      have h2 : q.val.2 = q'.val.2 := congrArg Subtype.val hqq'
      have h1 : q.val.1 = q'.val.1 := h _ _ _ q.property (h2 ▸ q'.property)
      exact Subtype.ext (Prod.ext h1 h2),
     fun v => ⟨⟨(v.property.choose, v.val), v.property.choose_spec⟩, rfl⟩⟩

/-- A predicate and its negation split the cardinality. -/
private theorem card_add_card_not [Finite A] (p : A → Prop) :
    Nat.card {x // p x} + Nat.card {x // ¬p x} = Nat.card A := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

/-- A partial cover has at most `|A|` pairs. -/
theorem pairCount_le [Finite A] {R F : A → A → Prop} (h : IsPartialCover R F) :
    pairCount F ≤ Nat.card A := by
  rw [pairCount, Nat.card_congr (pairsEquivDom h.1)]
  exact Finite.card_subtype_le _

/-- **The cycle covers are the partial covers with `|A|` pairs.** -/
theorem isCycleCover_iff [Finite A] (R F : A → A → Prop) :
    IsCycleCover R F ↔ IsPartialCover R F ∧ pairCount F = Nat.card A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hf : ∀ x y z, F x y → F x z → y = z := fun x y z hy hz =>
      (h1 x).unique hy hz
    refine ⟨⟨hf, fun x y z hx hy => (h2 z).unique hx hy, h3⟩, ?_⟩
    rw [pairCount, Nat.card_congr (pairsEquivDom hf)]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun u => (h1 u).exists)
  · rintro ⟨⟨h1, h2, h3⟩, hc⟩
    have hdom := card_add_card_not fun u => ∃ v, F u v
    have hran := card_add_card_not fun v => ∃ u, F u v
    rw [← Nat.card_congr (pairsEquivDom h1), ← pairCount, hc] at hdom
    rw [← Nat.card_congr (pairsEquivRan h2), ← pairCount, hc] at hran
    have hd : ∀ u, ∃ v, F u v := fun u => by
      by_contra hu
      have : Nat.card {x // ¬∃ v, F x v} ≠ 0 :=
        Nat.card_ne_zero.mpr ⟨⟨⟨u, hu⟩⟩, inferInstance⟩
      omega
    have hr : ∀ v, ∃ u, F u v := fun v => by
      by_contra hv
      have : Nat.card {x // ¬∃ u, F u x} ≠ 0 :=
        Nat.card_ne_zero.mpr ⟨⟨⟨v, hv⟩⟩, inferInstance⟩
      omega
    refine ⟨fun x => ?_, fun y => ?_, h3⟩
    · obtain ⟨y, hy⟩ := hd x
      exact ⟨y, hy, fun z hz => h1 _ _ _ hz hy⟩
    · obtain ⟨x, hx⟩ := hr y
      exact ⟨x, hx, fun z hz => h2 _ _ _ hz hx⟩

/-- The only partial cover with no pair is the empty relation. -/
theorem card_pairCount_eq_zero [Finite A] (R : A → A → Prop) :
    Nat.card {F : {F : A → A → Prop // IsPartialCover R F} // pairCount F.val = 0} = 1 := by
  have hbot : IsPartialCover R fun _ _ => False :=
    ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩
  have hzero : ∀ F : A → A → Prop, pairCount F = 0 ↔ ∀ x y, ¬F x y := fun F => by
    rw [pairCount]
    let := Fintype.ofFinite (A × A)
    rw [Nat.card_eq_zero]
    constructor
    · rintro (h | h)
      · exact fun x y hxy => h.false ⟨(x, y), hxy⟩
      · exact absurd h (not_infinite_iff_finite.mpr inferInstance)
    · exact fun h => Or.inl ⟨fun q => h _ _ q.property⟩
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨⟨fun _ _ => False, hbot⟩, (hzero _).mpr fun _ _ h => h⟩, fun F => ?_⟩
  refine Subtype.ext (Subtype.ext (funext fun x => funext fun y => propext ?_))
  exact ⟨fun h => (hzero _).mp F.property x y h, False.elim⟩

/-! ### The pendant graph -/

/-- The vertices of the double cover with pendant vertices: the copies
`(b, u)`, left for `b = false` and right for `b = true`, and the pendant
vertices `((b, u), w)` of each copy. -/
abbrev PendV (A W : Type) : Type := (Bool × A) ⊕ ((Bool × A) × W)

/-- The left side: the left copies, and the pendant vertices of the right
copies. -/
def pendLeft : PendV A W → Prop
  | .inl c => c.1 = false
  | .inr (c, _) => c.1 = true

/-- The edges, from the left to the right: along `R` between the copies, and
between a copy and its own pendant vertices. -/
def pendEdge (R : A → A → Prop) : PendV A W → PendV A W → Prop
  | .inl (false, u), .inl (true, v) => R u v
  | .inl (false, u), .inr ((false, u'), _) => u = u'
  | .inr ((true, v'), _), .inl (true, v) => v' = v
  | _, _ => False

/-- The copy is not covered by `F`: the left copy of an element with no
successor, the right copy of one with no predecessor. -/
def PendUncov (F : A → A → Prop) : Bool × A → Prop
  | (false, u) => ∀ v, ¬F u v
  | (true, v) => ∀ u, ¬F u v

/-- The choice of pendant vertices that completes a partial cover into a
matching: at most one for each copy, and none for a covered copy. -/
def PendOK (F : A → A → Prop) (G : Bool × A → W → Prop) : Prop :=
  (∀ c w w', G c w → G c w' → w = w') ∧ ∀ c w, G c w → PendUncov F c

/-- The pairs of a matching between copies. -/
def pendCore (M : PendV A W → PendV A W → Prop) : A → A → Prop :=
  fun u v => M (.inl (false, u)) (.inl (true, v))

/-- The pendant vertices a matching uses. -/
def pendPart (M : PendV A W → PendV A W → Prop) : Bool × A → W → Prop
  | (false, u), w => M (.inl (false, u)) (.inr ((false, u), w))
  | (true, v), w => M (.inr ((true, v), w)) (.inl (true, v))

/-- The matching made of a partial cover and of pendant vertices. -/
def pendGlue (F : A → A → Prop) (G : Bool × A → W → Prop) : PendV A W → PendV A W → Prop
  | .inl (false, u), .inl (true, v) => F u v
  | .inl (false, u), .inr ((false, u'), w) => u = u' ∧ G (false, u) w
  | .inr ((true, v'), w), .inl (true, v) => v' = v ∧ G (true, v) w
  | _, _ => False

variable {R : A → A → Prop}

theorem isPartialCover_pendCore {M : PendV A W → PendV A W → Prop}
    (h : IsBipMatching pendLeft (pendEdge R) M) : IsPartialCover R (pendCore M) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x y z hy hz => ?_, fun x y z hx hy => ?_, fun x y hxy => (h1 _ _ hxy).2.2⟩
  · have := h2 _ _ _ hy hz
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
    exact this
  · have := h3 _ _ _ hx hy
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
    exact this

theorem pendOK_pendPart {M : PendV A W → PendV A W → Prop}
    (h : IsBipMatching pendLeft (pendEdge R) M) : PendOK (pendCore M) (pendPart M) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c w w' hw hw' => ?_, fun c w hw => ?_⟩
  · rcases c with ⟨_ | _, u⟩
    · have := h2 _ _ _ hw hw'
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    · have := h3 _ _ _ hw hw'
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
  · rcases c with ⟨_ | _, u⟩
    · intro v hv
      exact Sum.inl_ne_inr (h2 _ _ _ hv hw)
    · intro v hv
      exact Sum.inl_ne_inr (h3 _ _ _ hv hw)

theorem isBipMatching_pendGlue {F : A → A → Prop} {G : Bool × A → W → Prop}
    (hF : IsPartialCover R F) (hG : PendOK F G) :
    IsBipMatching pendLeft (pendEdge R) (pendGlue F G) := by
  obtain ⟨f1, f2, f3⟩ := hF
  obtain ⟨g1, g2⟩ := hG
  refine ⟨fun x y h => ?_, fun x y z hy hz => ?_, fun x y z hx hy => ?_⟩
  · rcases x with ⟨_ | _, u⟩ | ⟨⟨_ | _, u⟩, w⟩ <;>
      rcases y with ⟨_ | _, v⟩ | ⟨⟨_ | _, v⟩, w'⟩ <;>
      simp only [pendGlue] at h <;>
      simp only [pendLeft, pendEdge, Bool.true_eq_false, Bool.false_eq_true,
        not_false_eq_true, true_and]
    · exact f3 _ _ h
    · exact h.1
    · exact h.1
  · rcases x with ⟨_ | _, u⟩ | ⟨⟨_ | _, u⟩, w⟩ <;>
      rcases y with ⟨_ | _, v⟩ | ⟨⟨_ | _, v⟩, w'⟩ <;>
      simp only [pendGlue] at hy <;>
      rcases z with ⟨_ | _, t⟩ | ⟨⟨_ | _, t⟩, w''⟩ <;>
      simp only [pendGlue] at hz
    · rw [f1 _ _ _ hy hz]
    · exact (g2 _ _ hz.2 v (hz.1 ▸ hy)).elim
    · exact (g2 _ _ hy.2 t (hy.1 ▸ hz)).elim
    · obtain ⟨rfl, hy⟩ := hy
      obtain ⟨rfl, hz⟩ := hz
      rw [g1 _ _ _ hy hz]
    · rw [← hy.1, ← hz.1]
  · rcases z with ⟨_ | _, t⟩ | ⟨⟨_ | _, t⟩, w⟩ <;>
      rcases x with ⟨_ | _, u⟩ | ⟨⟨_ | _, u⟩, w'⟩ <;>
      simp only [pendGlue] at hx <;>
      rcases y with ⟨_ | _, v⟩ | ⟨⟨_ | _, v⟩, w''⟩ <;>
      simp only [pendGlue] at hy
    · rw [f2 _ _ _ hx hy]
    · exact (g2 _ _ hy.2 u (hy.1 ▸ hx)).elim
    · exact (g2 _ _ hx.2 v (hx.1 ▸ hy)).elim
    · obtain ⟨rfl, hx⟩ := hx
      obtain ⟨rfl, hy⟩ := hy
      rw [g1 _ _ _ hx hy]
    · rw [hx.1, hy.1]

/-- **A matching of the pendant graph is a partial cover and a choice of
pendant vertices** for the copies it leaves uncovered. -/
def pendMatchEquiv (R : A → A → Prop) :
    {M : PendV A W → PendV A W → Prop // IsBipMatching pendLeft (pendEdge R) M} ≃
      {FG : (A → A → Prop) × (Bool × A → W → Prop) //
        IsPartialCover R FG.1 ∧ PendOK FG.1 FG.2} where
  toFun M := ⟨(pendCore M.val, pendPart M.val), isPartialCover_pendCore M.property,
    pendOK_pendPart M.property⟩
  invFun FG := ⟨pendGlue FG.val.1 FG.val.2, isBipMatching_pendGlue FG.property.1 FG.property.2⟩
  left_inv M := by
    obtain ⟨M, h1, h2, h3⟩ := M
    refine Subtype.ext (funext fun x => funext fun y => propext ?_)
    rcases x with ⟨_ | _, u⟩ | ⟨⟨_ | _, u⟩, w⟩ <;>
      rcases y with ⟨_ | _, v⟩ | ⟨⟨_ | _, v⟩, w'⟩ <;>
      simp only [pendGlue, pendCore, pendPart, false_iff]
    all_goals try (intro h; have := h1 _ _ h; simp [pendLeft, pendEdge] at this)
    · constructor
      · rintro ⟨rfl, h⟩
        exact h
      · intro h
        have := (h1 _ _ h).2.2
        simp only [pendEdge] at this
        subst this
        exact ⟨rfl, h⟩
    · constructor
      · rintro ⟨rfl, h⟩
        exact h
      · intro h
        have := (h1 _ _ h).2.2
        simp only [pendEdge] at this
        subst this
        exact ⟨rfl, h⟩
  right_inv FG := by
    obtain ⟨⟨F, G⟩, hFG⟩ := FG
    refine Subtype.ext (Prod.ext rfl (funext fun c => funext fun w => propext ?_))
    rcases c with ⟨_ | _, u⟩ <;> simp [pendPart, pendGlue]

/-! ### Counting -/

/-- The sets with at most one element are the options. -/
private noncomputable def atMostOneEquiv :
    {S : W → Prop // ∀ w w', S w → S w' → w = w'} ≃ Option W where
  toFun S := by
    classical
    exact if h : ∃ w, S.val w then some h.choose else none
  invFun o := ⟨fun w => o = some w, fun w w' hw hw' => Option.some_injective _ (hw.symm.trans hw')⟩
  left_inv S := by
    classical
    refine Subtype.ext (funext fun w => propext ?_)
    by_cases h : ∃ w, S.val w
    · simp only [h, ↓reduceDIte, Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun hw => S.property _ _ h.choose_spec hw⟩
    · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
      exact fun hw => h ⟨w, hw⟩
  right_inv o := by
    classical
    rcases o with _ | w
    · simp
    · have h : ∃ w', (some w : Option W) = some w' := ⟨w, rfl⟩
      change (if h : ∃ w', (some w : Option W) = some w' then some h.choose else none) = some w
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact congrArg some (Option.some_injective _ h.choose_spec).symm

/-- The choices of pendant vertices completing a partial cover: one option for
each uncovered copy. -/
private noncomputable def pendOKEquiv (F : A → A → Prop) :
    {G : Bool × A → W → Prop // PendOK F G} ≃
      ({c : Bool × A // PendUncov F c} → {S : W → Prop // ∀ w w', S w → S w' → w = w'}) where
  toFun G := fun c => ⟨G.val c.val, G.property.1 c.val⟩
  invFun f := ⟨fun c w => ∃ h : PendUncov F c, (f ⟨c, h⟩).val w,
    fun c w w' hw hw' => (f ⟨c, hw.1⟩).property w w' hw.2 hw'.2, fun _ _ hw => hw.1⟩
  left_inv G := Subtype.ext (funext fun c => funext fun w => propext
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨G.property.2 c w h, h⟩⟩)
  right_inv _ := funext fun c => Subtype.ext (funext fun _ => propext
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨c.property, h⟩⟩)

/-- The uncovered copies: the left copies with no successor and the right
copies with no predecessor. -/
private def pendUncovEquiv (F : A → A → Prop) :
    {c : Bool × A // PendUncov F c} ≃ {u // ¬∃ v, F u v} ⊕ {v // ¬∃ u, F u v} where
  toFun c := match c with
    | ⟨(false, u), h⟩ => .inl ⟨u, fun ⟨v, hv⟩ => h v hv⟩
    | ⟨(true, v), h⟩ => .inr ⟨v, fun ⟨u, hu⟩ => h u hu⟩
  invFun x := match x with
    | .inl u => ⟨(false, u.val), fun v hv => u.property ⟨v, hv⟩⟩
    | .inr v => ⟨(true, v.val), fun u hu => v.property ⟨u, hu⟩⟩
  left_inv c := by
    obtain ⟨⟨_ | _, u⟩, h⟩ := c <;> rfl
  right_inv x := by
    rcases x with u | v <;> rfl

/-- A partial cover with `k` pairs leaves `2 (n - k)` copies uncovered. -/
private theorem card_pendUncov [Finite A] {F : A → A → Prop} (h : IsPartialCover R F) :
    Nat.card {c : Bool × A // PendUncov F c} = 2 * (Nat.card A - pairCount F) := by
  have hdom := card_add_card_not fun u => ∃ v, F u v
  have hran := card_add_card_not fun v => ∃ u, F u v
  rw [← Nat.card_congr (pairsEquivDom h.1), ← pairCount] at hdom
  rw [← Nat.card_congr (pairsEquivRan h.2.1), ← pairCount] at hran
  rw [Nat.card_congr (pendUncovEquiv F), Nat.card_sum]
  omega

/-- **The number of matchings of the pendant graph**: a sum over the partial
covers `F`, with `((|W| + 1) ^ 2) ^ (n - k(F))` for a cover with `k(F)`
pairs. -/
theorem card_pendMatching [Finite A] [Finite W] (R : A → A → Prop) :
    Nat.card {M : PendV A W → PendV A W → Prop // IsBipMatching pendLeft (pendEdge R) M} =
      ∑ᶠ F : {F : A → A → Prop // IsPartialCover R F},
        ((Nat.card W + 1) ^ 2) ^ (Nat.card A - pairCount F.val) := by
  classical
  let := Fintype.ofFinite {F : A → A → Prop // IsPartialCover R F}
  have e : {FG : (A → A → Prop) × (Bool × A → W → Prop) //
        IsPartialCover R FG.1 ∧ PendOK FG.1 FG.2} ≃
      Σ F : {F : A → A → Prop // IsPartialCover R F}, {G : Bool × A → W → Prop // PendOK F.val G} :=
    { toFun := fun FG => ⟨⟨FG.val.1, FG.property.1⟩, ⟨FG.val.2, FG.property.2⟩⟩
      invFun := fun FG => ⟨(FG.1.val, FG.2.val), FG.1.property, FG.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr ((pendMatchEquiv R).trans e), Nat.card_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun F _ => ?_
  have hopt : Nat.card (Option W) = Nat.card W + 1 := by
    let := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [Nat.card_congr (pendOKEquiv F.val), Nat.card_fun, Nat.card_congr atMostOneEquiv,
    hopt, card_pendUncov F.property, pow_mul]

/-- **The polynomial, by degree**: the sum over the partial covers of
`b ^ (n - k(F))` is `b ^ n`, for the empty cover, plus, for each degree
`e < n`, `b ^ e` times the number of covers with `n - e` pairs. -/
theorem sum_pow_pairCount [Finite A] (R : A → A → Prop) (b : ℕ) :
    ∑ᶠ F : {F : A → A → Prop // IsPartialCover R F}, b ^ (Nat.card A - pairCount F.val) =
      b ^ Nat.card A + ∑ e ∈ Finset.range (Nat.card A),
        b ^ e * Nat.card {F : {F : A → A → Prop // IsPartialCover R F} //
          pairCount F.val + e = Nat.card A} := by
  classical
  set n := Nat.card A with hn
  let := Fintype.ofFinite {F : A → A → Prop // IsPartialCover R F}
  have hcard : ∀ (q : {F : A → A → Prop // IsPartialCover R F} → Prop) [DecidablePred q],
      (Finset.univ.filter q).card = Nat.card {F // q F} := fun q _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
    (g := fun F : {F : A → A → Prop // IsPartialCover R F} => n - pairCount F.val)
    (t := Finset.range (n + 1)) (fun F _ => Finset.mem_range.mpr (by omega)),
    Finset.sum_range_succ, add_comm]
  congr 1
  · have : ∀ F ∈ Finset.univ.filter
        (fun F : {F : A → A → Prop // IsPartialCover R F} => n - pairCount F.val = n),
        b ^ (n - pairCount F.val) = b ^ n := fun F hF => by
      rw [(Finset.mem_filter.mp hF).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hcard]
    have h0 : Nat.card {F : {F : A → A → Prop // IsPartialCover R F} //
        n - pairCount F.val = n} = 1 := by
      rw [← card_pairCount_eq_zero R]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
      have := pairCount_le F.property
      omega
    rw [h0, one_mul]
  · refine Finset.sum_congr rfl fun e he => ?_
    have he' := Finset.mem_range.mp he
    have : ∀ F ∈ Finset.univ.filter
        (fun F : {F : A → A → Prop // IsPartialCover R F} => n - pairCount F.val = e),
        b ^ (n - pairCount F.val) = b ^ e := fun F hF => by
      rw [(Finset.mem_filter.mp hF).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hcard, mul_comm]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
    have := pairCount_le F.property
    omega

end DescriptiveComplexity
