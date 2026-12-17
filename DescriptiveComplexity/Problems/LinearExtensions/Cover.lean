/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.LinearExtensions.Positions
public import DescriptiveComplexity.Problems.CycleCover.Defs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The cover relation, and its linear extensions modulo a prime

The **cover relation** of a relation `R` on `A`
(`DescriptiveComplexity.coverRel`) has a *top* for every arc of `R`, and two
blocks of *lower* points for every point `v` of `A`: the points of the *row*
of `v`, which are below the arcs leaving `v`, and the points of the *column*
of `v`, which are below the arcs entering `v`. It has height two
(`DescriptiveComplexity.heightTwo_coverRel`). Let `n` be the number of points
of `A`, and let the rows have `r` points each and the columns `s` points each,
with `r + s = p - 1` for a prime `p` that is large enough, and `r` large
enough. Then the number of linear extensions of the cover relation is, modulo
`p`, the number of cycle covers of `R` times `(p - 1) ^ n * n ! * (m - n)!`,
where `m` is the number of arcs (`DescriptiveComplexity.leCount_coverRel_modEq`).

A relation in which some point has no successor or no predecessor
(`DescriptiveComplexity.Deficient`) has no cycle cover; its cover relation
relates every point to every point, and has no linear extension.

## The proof

The linear extensions are sorted by the linear order `μ` they induce on the
arcs (`DescriptiveComplexity.leCount_eq_finsum_restrict`). Once `μ` is fixed
and the pairs it implies are added, the relation is layered
(`DescriptiveComplexity.Layered`), so that every arc `e` sits at the same
position in every linear extension, namely `k + r * a + s * b`, where `k` is
the number of arcs that are at most `e`, and `a` and `b` are the numbers of
points that such an arc leaves and enters, respectively.

The bounds on `r` and `p` make such a position a multiple `j * p` of `p` only
when `k = a = b = j`. So the multiples of `p` up to `n * p` are all positions
of arcs exactly when the first `j` arcs leave `j` points and enter `j` points
for every `j ≤ n`, i.e., when the first `n` arcs of `μ` are the arcs of a
cycle cover. In that case the other arcs sit at the positions above `n * p`,
and the count is `(p - 1) ^ n` modulo `p`
(`DescriptiveComplexity.Layered.leCount_modEq_of_aligned`); otherwise it is
`0` modulo `p` (`DescriptiveComplexity.Layered.dvd_leCount`).

It remains to count the orders `μ` whose first `n` arcs are those of a cycle
cover. The cycle cover is determined by `μ`, and the orders that start with
the arcs of a given one number `n ! * (m - n)!`
(`DescriptiveComplexity.leCount_initial`).
-/

@[expose] public section

namespace DescriptiveComplexity

/-! ### The cover relation -/

/-- The arcs of a relation, as a type. -/
abbrev Arc {A : Type} (R : A → A → Prop) : Type := {e : A × A // R e.1 e.2}

/-- A relation is **deficient** when some point has no successor or some point has no
predecessor; it then has no cycle cover. -/
def Deficient {A : Type} (R : A → A → Prop) : Prop :=
  (∃ v, ∀ w, ¬R v w) ∨ ∃ w, ∀ v, ¬R v w

/-- The relation of the cover poset, apart from the degenerate case: a lower point of the row
of `v` is below the arcs leaving `v`, and a lower point of the column of `v` is below the arcs
entering `v`. -/
def coverBase {A Λr Λc : Type} (R : A → A → Prop) :
    Arc R ⊕ (A × Λr) ⊕ (A × Λc) → Arc R ⊕ (A × Λr) ⊕ (A × Λc) → Prop
  | .inr (.inl (v, _)), .inl e => v = e.val.1
  | .inr (.inr (v, _)), .inl e => v = e.val.2
  | _, _ => False

/-- The **cover relation** of `R`: its arcs as tops, and for every point `v` a block of lower
points below the arcs leaving `v` and a block of lower points below the arcs entering `v`;
when `R` is deficient every point is related to every point, which leaves no linear
extension. -/
def coverRel {A Λr Λc : Type} (R : A → A → Prop)
    (a b : Arc R ⊕ (A × Λr) ⊕ (A × Λc)) : Prop :=
  Deficient R ∨ coverBase R a b

/-- The cover relation of a relation that is not deficient has height two. -/
theorem heightTwo_coverRel {A Λr Λc : Type} {R : A → A → Prop} (h : ¬Deficient R) :
    HeightTwo (coverRel (Λr := Λr) (Λc := Λc) R) := by
  rintro (e | ⟨v, l⟩ | ⟨v, l⟩) (e' | ⟨v', l'⟩ | ⟨v', l'⟩) (e'' | ⟨v'', l''⟩ | ⟨v'', l''⟩) h₁ h₂ <;>
    first
    | exact (h₁.resolve_left h).elim
    | exact (h₂.resolve_left h).elim

/-! ### Ranks in a linear order -/

section Rank

variable {E : Type} {μ : E → E → Prop}

/-- The points that are at most a point, in the order `μ`. -/
private def dn (μ : E → E → Prop) (e : E) : Set E := {e' | e' = e ∨ μ e' e}

/-- The rank of a point in the order `μ`, counted from one. -/
private noncomputable def rank (μ : E → E → Prop) (e : E) : ℕ := (dn μ e).ncard

private theorem self_mem_dn (μ : E → E → Prop) (e : E) : e ∈ dn μ e := Or.inl rfl

private theorem dn_subset (hμ : IsLinExt (fun _ _ => False) μ) {e e' : E} (h : e ∈ dn μ e') :
    dn μ e ⊆ dn μ e' := by
  rintro x (hx | hx)
  · rw [hx]
    exact h
  · rcases h with h | h
    · rw [← h]
      exact Or.inr hx
    · exact Or.inr (hμ.2.1 _ _ _ hx h)

private theorem rank_lt [Finite E] (hμ : IsLinExt (fun _ _ => False) μ) {e e' : E}
    (h : μ e e') : rank μ e < rank μ e' := by
  refine Set.ncard_lt_ncard ⟨dn_subset hμ (Or.inr h), fun hsub => ?_⟩
  rcases hsub (self_mem_dn μ e') with h' | h'
  · rw [h'] at h
    exact hμ.1 _ h
  · exact hμ.asymm h h'

private theorem lt_of_rank_lt [Finite E] (hμ : IsLinExt (fun _ _ => False) μ) {e e' : E}
    (h : rank μ e < rank μ e') : μ e e' := by
  rcases hμ.2.2.1 e e' with h' | h' | h'
  · exact h'
  · exact absurd (rank_lt hμ h') (Nat.lt_asymm h)
  · rw [h'] at h
    exact absurd h (Nat.lt_irrefl _)

private theorem rank_injective [Finite E] (hμ : IsLinExt (fun _ _ => False) μ) :
    Function.Injective (rank μ) := by
  intro e e' h
  rcases hμ.2.2.1 e e' with h' | h' | h'
  · exact absurd h (rank_lt hμ h').ne
  · exact absurd h (rank_lt hμ h').ne'
  · exact h'

private theorem rank_pos [Finite E] (μ : E → E → Prop) (e : E) : 0 < rank μ e :=
  (Set.ncard_pos).2 ⟨e, self_mem_dn μ e⟩

private theorem rank_le_card [Finite E] (μ : E → E → Prop) (e : E) : rank μ e ≤ Nat.card E :=
  Set.ncard_le_card _

/-- Every number from one to the number of points is a rank. -/
private theorem exists_rank_eq [Finite E] (hμ : IsLinExt (fun _ _ => False) μ) {j : ℕ}
    (h₁ : 0 < j) (h₂ : j ≤ Nat.card E) : ∃ e, rank μ e = j := by
  classical
  let _ := Fintype.ofFinite E
  have hsub : Finset.univ.image (rank μ) ⊆ Finset.Icc 1 (Nat.card E) := by
    intro x hx
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_Icc.2 ⟨rank_pos μ e, rank_le_card μ e⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ (rank_injective hμ), Nat.card_Icc, Finset.card_univ,
      Nat.card_eq_fintype_card, Nat.add_sub_cancel])
  have hj : j ∈ Finset.univ.image (rank μ) := by
    rw [heq]
    exact Finset.mem_Icc.2 ⟨h₁, h₂⟩
  obtain ⟨e, -, he⟩ := Finset.mem_image.1 hj
  exact ⟨e, he⟩

/-- In an order whose first points are sent by `f` to as many values as there are points, for
every number up to the number of values, `f` is injective on the first points, and reaches
every value on them. -/
private theorem rank_image [Finite E] {A : Type} [Finite A]
    (hμ : IsLinExt (fun _ _ => False) μ) (f : E → A)
    (hall : ∀ j, 0 < j → j ≤ Nat.card A → ∃ e, rank μ e = j ∧ (f '' dn μ e).ncard = j) :
    (∀ e e', rank μ e ≤ Nat.card A → rank μ e' ≤ Nat.card A → f e = f e' → e = e') ∧
      ∀ v, ∃ e, rank μ e ≤ Nat.card A ∧ f e = v := by
  have hinj : ∀ e, rank μ e ≤ Nat.card A → Set.InjOn f (dn μ e) := by
    intro e he
    obtain ⟨e', he', hc⟩ := hall _ (rank_pos μ e) he
    rw [rank_injective hμ he'] at hc
    exact Set.injOn_of_ncard_image_eq hc
  constructor
  · intro e e' he he' hf
    rcases hμ.2.2.1 e e' with h | h | h
    · exact hinj e' he' (Or.inr h) (self_mem_dn μ e') hf
    · exact hinj e he (self_mem_dn μ e) (Or.inr h) hf
    · exact h
  · intro v
    have hpos : 0 < Nat.card A := Nat.card_pos_iff.2 ⟨⟨v⟩, inferInstance⟩
    obtain ⟨e, he, hc⟩ := hall _ hpos le_rfl
    have huniv : f '' dn μ e = Set.univ := (Set.eq_univ_iff_ncard _).2 hc
    obtain ⟨e₀, he₀, hv⟩ : v ∈ f '' dn μ e := by
      rw [huniv]
      exact Set.mem_univ v
    refine ⟨e₀, ?_, hv⟩
    rw [← he]
    exact Set.ncard_le_ncard (dn_subset hμ he₀)

end Rank

/-! ### The arithmetic of the positions -/

/-- A position `k + a * r + b * s` that is a multiple `j * p` of `p` has `k = a = b = j`. -/
private theorem pos_arith {n r s p k a b j : ℕ} (hΛ : r + s + 1 = p) (hr : n * (n - 1) < r)
    (hp' : (r + n) * n < p) (ha₁ : 1 ≤ a) (ha : a ≤ n) (hb₁ : 1 ≤ b) (hb : b ≤ n)
    (hbk : b ≤ k) (hkb : k ≤ n * b) (h : k + a * r + b * s = j * p) :
    k = j ∧ a = j ∧ b = j := by
  subst hΛ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hr
  zify at *
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hD : ((k : ℤ) - b) + r * (a - b) = (j - b) * (r + s + 1) := by linarith
  have h₁ : (k : ℤ) - b ≤ m * (m + 1) := by nlinarith
  have h₂ : (r : ℤ) * (a - b) ≤ r * m := mul_le_mul_of_nonneg_left (by linarith) hr0
  have h₃ : -((r : ℤ) * m) ≤ r * (a - b) := by
    have := mul_le_mul_of_nonneg_left (show (-(m : ℤ)) ≤ a - b by linarith) hr0
    linarith
  have h₄ : (r : ℤ) * m + m * (m + 1) < r + s + 1 := by nlinarith
  have hzero : ((k : ℤ) - b) + r * (a - b) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := (r : ℤ) + s + 1) ⟨j - b, by linarith⟩ ?_
    rw [abs_lt]
    constructor <;> linarith
  have hjb : (j : ℤ) = b := by
    rw [hzero] at hD
    have := mul_eq_zero.1 hD.symm
    rcases this with h' | h' <;> linarith
  have hab : (a : ℤ) = b := by
    rcases lt_trichotomy (a : ℤ) b with h' | h' | h'
    · have := mul_le_mul_of_nonneg_left (show (a : ℤ) - b ≤ -1 by linarith) hr0
      linarith
    · exact h'
    · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ a - b by linarith) hr0
      linarith
  rw [hab] at hzero
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### The arcs of a cycle cover -/

section Arcs

variable {A : Type} {R : A → A → Prop}

/-- The source of an arc. -/
private def src (e : Arc R) : A := e.val.1

/-- The target of an arc. -/
private def tgt (e : Arc R) : A := e.val.2

/-- The arcs of a relation contained in `R`. -/
private def arcSet (F : A → A → Prop) : Set (Arc R) := {e | F e.val.1 e.val.2}

/-- The order `μ` **starts with** `F` when the arcs of `F` come before the other arcs. -/
private def StartsWith (F : A → A → Prop) (μ : Arc R → Arc R → Prop) : Prop :=
  IsLinExt (fun a b : Arc R => a ∈ arcSet F ∧ b ∉ arcSet F) μ

private theorem src_injOn {F : A → A → Prop} (hF : IsCycleCover R F) :
    Set.InjOn src (arcSet (R := R) F) := by
  intro e he e' he' h
  have he'' : F e.val.1 e'.val.2 := by
    rw [show e.val.1 = e'.val.1 from h]
    exact he'
  exact Subtype.ext (Prod.ext h ((hF.1 e.val.1).unique he he''))

private theorem tgt_injOn {F : A → A → Prop} (hF : IsCycleCover R F) :
    Set.InjOn tgt (arcSet (R := R) F) := by
  intro e he e' he' h
  have he'' : F e'.val.1 e.val.2 := by
    rw [show e.val.2 = e'.val.2 from h]
    exact he'
  exact Subtype.ext (Prod.ext ((hF.2.1 e.val.2).unique he he'') h)

private theorem src_image_arcSet {F : A → A → Prop} (hF : IsCycleCover R F) :
    src '' arcSet (R := R) F = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  obtain ⟨w, hw, -⟩ := hF.1 v
  exact ⟨⟨(v, w), hF.2.2 v w hw⟩, hw, rfl⟩

private theorem tgt_image_arcSet {F : A → A → Prop} (hF : IsCycleCover R F) :
    tgt '' arcSet (R := R) F = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  obtain ⟨v, hv, -⟩ := hF.2.1 w
  exact ⟨⟨(v, w), hF.2.2 v w hv⟩, hv, rfl⟩

/-- A cycle cover has as many arcs as there are points. -/
private theorem ncard_arcSet [Finite A] {F : A → A → Prop} (hF : IsCycleCover R F) :
    (arcSet (R := R) F).ncard = Nat.card A := by
  rw [← (src_injOn hF).ncard_image, src_image_arcSet hF, Set.ncard_univ]

/-- Two cycle covers that an order starts with are equal. -/
private theorem cover_unique [Finite A] {F F' : A → A → Prop} {μ : Arc R → Arc R → Prop}
    (hF : IsCycleCover R F) (hF' : IsCycleCover R F') (h : StartsWith F μ)
    (h' : StartsWith F' μ) : F = F' := by
  have key : ∀ {G G' : A → A → Prop}, IsCycleCover R G → IsCycleCover R G' →
      StartsWith G μ → StartsWith G' μ → arcSet (R := R) G ⊆ arcSet G' := by
    intro G G' hG hG' hs hs' e he
    by_contra hne
    have hsub : arcSet (R := R) G' ⊆ arcSet G := fun e' he' => by
      by_contra hn
      exact hs.asymm (hs.2.2.2 e e' ⟨he, hn⟩) (hs'.2.2.2 e' e ⟨he', hne⟩)
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_arcSet hG, ncard_arcSet hG'])
    rw [heq] at hne
    exact hne he
  funext x y
  exact propext ⟨fun hxy => key hF hF' h h' (a := ⟨(x, y), hF.2.2 x y hxy⟩) hxy,
    fun hxy => key hF' hF h' h (a := ⟨(x, y), hF'.2.2 x y hxy⟩) hxy⟩

/-- The orders of the arcs that start with a cycle cover number `n ! * (m - n)!` for each
cycle cover. -/
private theorem card_startsWith [Finite A] (R : A → A → Prop) :
    Nat.card {μ : {μ : Arc R → Arc R → Prop // IsLinExt (fun _ _ => False) μ} //
        ∃ F, IsCycleCover R F ∧ StartsWith F μ.val} =
      (Nat.card A).factorial * (Nat.card (Arc R) - Nat.card A).factorial *
        Nat.card {F : A → A → Prop // IsCycleCover R F} := by
  let _ := Fintype.ofFinite {F : A → A → Prop // IsCycleCover R F}
  have hbij : Function.Bijective
      fun x : (F : {F : A → A → Prop // IsCycleCover R F}) ×
          {μ : Arc R → Arc R → Prop // StartsWith F.val μ} =>
        (⟨⟨x.2.val, x.2.property.mono fun _ _ h => h.elim⟩, x.1.val, x.1.property, x.2.property⟩ :
          {μ : {μ : Arc R → Arc R → Prop // IsLinExt (fun _ _ => False) μ} //
            ∃ F, IsCycleCover R F ∧ StartsWith F μ.val}) := by
    constructor
    · rintro ⟨⟨F, hF⟩, ⟨μ, h⟩⟩ ⟨⟨F', hF'⟩, ⟨μ', h'⟩⟩ heq
      have hμ : μ = μ' := Subtype.ext_iff.mp (Subtype.ext_iff.mp heq)
      subst hμ
      have hFF := cover_unique hF hF' h h'
      subst hFF
      rfl
    · rintro ⟨⟨μ, hμ⟩, F, hF, h⟩
      exact ⟨⟨⟨F, hF⟩, ⟨μ, h⟩⟩, rfl⟩
  have hc : ∀ F : {F : A → A → Prop // IsCycleCover R F},
      Nat.card {μ : Arc R → Arc R → Prop // StartsWith F.val μ} =
        (Nat.card A).factorial * (Nat.card (Arc R) - Nat.card A).factorial := by
    intro F
    have := leCount_initial (arcSet (R := R) F.val)
    rw [Set.ncard_compl, ncard_arcSet F.property] at this
    exact this
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sigma,
    Finset.sum_congr rfl fun F _ => hc F, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul, Nat.mul_comm]

end Arcs

/-! ### The closed cover relation -/

section Closure

variable {A Λr Λc : Type} {R : A → A → Prop} {μ : Arc R → Arc R → Prop}

/-- The points that the arcs up to `e` leave. -/
private def rows (μ : Arc R → Arc R → Prop) (e : Arc R) : Set A := src '' dn μ e

/-- The points that the arcs up to `e` enter. -/
private def cols (μ : Arc R → Arc R → Prop) (e : Arc R) : Set A := tgt '' dn μ e

/-- The cover relation of `R`, with the arcs ordered by `μ` and each lower point below every
arc above one of its own. -/
private def coverClosure (R : A → A → Prop) (μ : Arc R → Arc R → Prop) :
    Arc R ⊕ (A × Λr) ⊕ (A × Λc) → Arc R ⊕ (A × Λr) ⊕ (A × Λc) → Prop
  | .inl e, .inl e' => μ e e'
  | .inr (.inl (v, _)), .inl e => v ∈ rows μ e
  | .inr (.inr (v, _)), .inl e => v ∈ cols μ e
  | _, _ => False

/-- The tops of the cover relation. -/
private def IsCoverTop : Arc R ⊕ (A × Λr) ⊕ (A × Λc) → Prop
  | .inl _ => True
  | .inr _ => False

private theorem layered_coverClosure (hμ : IsLinExt (fun _ _ => False) μ) :
    Layered (coverClosure (Λr := Λr) (Λc := Λc) R μ) IsCoverTop where
  top := by
    rintro (e | ⟨v, l⟩ | ⟨v, l⟩) (e' | ⟨v', l'⟩ | ⟨v', l'⟩) h <;>
      first | exact trivial | exact h.elim
  irrefl := by
    rintro (e | ⟨v, l⟩ | ⟨v, l⟩) h
    · exact hμ.1 e h
    · exact h
    · exact h
  trans := by
    rintro (e | ⟨v, l⟩ | ⟨v, l⟩) (e' | ⟨v', l'⟩ | ⟨v', l'⟩) (e'' | ⟨v'', l''⟩ | ⟨v'', l''⟩)
      h₁ h₂ <;>
      first
      | exact h₁.elim
      | exact h₂.elim
      | exact hμ.2.1 _ _ _ h₁ h₂
      | exact Set.image_mono (dn_subset hμ (Or.inr h₂)) h₁
  total := by
    rintro (e | b) (e' | b') ha hb
    · rcases hμ.2.2.1 e e' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (congrArg Sum.inl h))
    · exact hb.elim
    · exact ha.elim
    · exact ha.elim

/-- The position of an arc. -/
private theorem topPos_coverClosure [Finite A] [Finite Λr] [Finite Λc]
    (hμ : IsLinExt (fun _ _ => False) μ) (e : Arc R) :
    topPos (coverClosure (Λr := Λr) (Λc := Λc) R μ) IsCoverTop (.inl e) =
      rank μ e + (rows μ e).ncard * Nat.card Λr + (cols μ e).ncard * Nat.card Λc := by
  have h₁ : topsBelow (coverClosure (Λr := Λr) (Λc := Λc) R μ) IsCoverTop (.inl e) =
      Sum.inl '' {e' | μ e' e} := by
    ext (e' | ⟨v, l⟩ | ⟨v, l⟩)
    · simp [topsBelow, coverClosure, IsCoverTop]
    · simp [topsBelow, IsCoverTop]
    · simp [topsBelow, IsCoverTop]
  have h₂ : lowBelow (coverClosure (Λr := Λr) (Λc := Λc) R μ) IsCoverTop (.inl e) =
      Sum.inr '' (Sum.inl '' rows μ e ×ˢ (Set.univ : Set Λr) ∪
        Sum.inr '' cols μ e ×ˢ (Set.univ : Set Λc)) := by
    ext (e' | ⟨v, l⟩ | ⟨v, l⟩)
    · simp [lowBelow, IsCoverTop]
    · simp [lowBelow, coverClosure, IsCoverTop]
    · simp [lowBelow, coverClosure, IsCoverTop]
  have h₃ : rank μ e = {e' | μ e' e}.ncard + 1 :=
    Set.ncard_insert_of_notMem fun h : e ∈ {e' | μ e' e} => hμ.1 e h
  rw [topPos, h₁, h₂, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_prod,
    Set.ncard_univ, Set.ncard_univ, h₃]
  omega

private theorem rank_le_mul_cols [Finite A] (μ : Arc R → Arc R → Prop) (e : Arc R) :
    rank μ e ≤ Nat.card A * (cols μ e).ncard := by
  have hsub : Subtype.val '' dn μ e ⊆ (Set.univ : Set A) ×ˢ cols μ e := by
    rintro _ ⟨e₀, he₀, rfl⟩
    exact ⟨Set.mem_univ _, e₀, he₀, rfl⟩
  have := Set.ncard_le_ncard hsub
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_prod,
    Set.ncard_univ] at this

/-- The arcs of a cycle cover that the order starts with sit at the multiples of `p`, in
order. -/
private theorem counts_of_mem [Finite A] {F : A → A → Prop} (hF : IsCycleCover R F)
    (h : StartsWith F μ) {e : Arc R} (he : e ∈ arcSet F) :
    (rows μ e).ncard = rank μ e ∧ (cols μ e).ncard = rank μ e ∧ rank μ e ≤ Nat.card A := by
  have hsub : dn μ e ⊆ arcSet F := by
    rintro x (hx | hx)
    · rw [hx]
      exact he
    · by_contra hn
      exact h.asymm hx (h.2.2.2 e x ⟨he, hn⟩)
  refine ⟨((src_injOn hF).mono hsub).ncard_image, ((tgt_injOn hF).mono hsub).ncard_image, ?_⟩
  rw [← ncard_arcSet hF]
  exact Set.ncard_le_ncard hsub

/-- The other arcs are above every row and every column. -/
private theorem counts_of_notMem [Finite A] {F : A → A → Prop} (hF : IsCycleCover R F)
    (h : StartsWith F μ) {e : Arc R} (he : e ∉ arcSet F) :
    (rows μ e).ncard = Nat.card A ∧ (cols μ e).ncard = Nat.card A ∧ Nat.card A < rank μ e := by
  have hsub : arcSet F ⊆ dn μ e := fun x hx => Or.inr (h.2.2.2 x e ⟨hx, he⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Set.eq_univ_iff_ncard, ← Set.univ_subset_iff, ← src_image_arcSet hF]
    exact Set.image_mono hsub
  · rw [← Set.eq_univ_iff_ncard, ← Set.univ_subset_iff, ← tgt_image_arcSet hF]
    exact Set.image_mono hsub
  · rw [← ncard_arcSet hF]
    exact Set.ncard_lt_ncard ⟨hsub, fun hsup => he (hsup (self_mem_dn μ e))⟩

/-- The linear extensions of the closed cover relation, modulo a prime: they are counted by
`(p - 1) ^ n` when the order of the arcs starts with a cycle cover, and by `0` otherwise. -/
private theorem leCount_coverClosure_modEq [Finite A] [Finite Λr] [Finite Λc]
    (hR : ¬Deficient R) {p : ℕ} (hp : p.Prime) (hΛ : Nat.card Λr + Nat.card Λc + 1 = p)
    (hr : Nat.card A * (Nat.card A - 1) < Nat.card Λr)
    (hp' : (Nat.card Λr + Nat.card A) * Nat.card A < p)
    (hμ : IsLinExt (fun _ _ => False) μ) :
    ((∃ F, IsCycleCover R F ∧ StartsWith F μ) →
        leCount (coverClosure (Λr := Λr) (Λc := Λc) R μ) ≡ (p - 1) ^ Nat.card A [MOD p]) ∧
      ((¬∃ F, IsCycleCover R F ∧ StartsWith F μ) →
        leCount (coverClosure (Λr := Λr) (Λc := Λc) R μ) ≡ 0 [MOD p]) := by
  have L := layered_coverClosure (Λr := Λr) (Λc := Λc) hμ
  have hout : ∀ v, ∃ w, R v w := fun v => by
    by_contra hc
    exact hR (Or.inl ⟨v, fun w hw => hc ⟨w, hw⟩⟩)
  have hin : ∀ w, ∃ v, R v w := fun w => by
    by_contra hc
    exact hR (Or.inr ⟨w, fun v hv => hc ⟨v, hv⟩⟩)
  have hlow : ∀ b, ¬IsCoverTop b → ∃ k, coverClosure (Λr := Λr) (Λc := Λc) R μ b k := by
    rintro (e | ⟨v, l⟩ | ⟨v, l⟩) hb
    · exact (hb trivial).elim
    · obtain ⟨w, hw⟩ := hout v
      exact ⟨.inl ⟨(v, w), hw⟩, _, self_mem_dn μ _, rfl⟩
    · obtain ⟨w, hw⟩ := hin v
      exact ⟨.inl ⟨(w, v), hw⟩, _, self_mem_dn μ _, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.card A := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r, r = Nat.card Λr := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = Nat.card Λc := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.card (Arc R) := ⟨_, rfl⟩
  have hnm : n ≤ m := by
    rw [hn, hm]
    exact Nat.card_le_card_of_injective (fun v => (⟨(v, (hout v).choose), (hout v).choose_spec⟩ :
      Arc R)) fun v v' h => congrArg (fun e : Arc R => e.val.1) h
  have hcard : Nat.card (Arc R ⊕ (A × Λr) ⊕ (A × Λc)) = m + (n * r + n * s) := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, hn, hr', hs', hm]
  have hpos : ∀ e, topPos (coverClosure (Λr := Λr) (Λc := Λc) R μ) IsCoverTop (.inl e) =
      rank μ e + (rows μ e).ncard * r + (cols μ e).ncard * s := fun e => by
    rw [topPos_coverClosure hμ, hr', hs']
  rw [← hn, ← hr'] at hr hp'
  rw [← hr', ← hs'] at hΛ
  rw [← hn]
  have hnp : n * p = n * r + n * s + n := by
    rw [← hΛ]
    ring
  constructor
  · rintro ⟨F, hF, hst⟩
    have hin' : ∀ e, e ∈ arcSet F → topPos (coverClosure (Λr := Λr) (Λc := Λc) R μ)
        IsCoverTop (.inl e) = rank μ e * p ∧ rank μ e ≤ n := by
      intro e he
      obtain ⟨h₁, h₂, h₃⟩ := counts_of_mem hF hst he
      rw [hpos, h₁, h₂, ← hΛ, hn]
      exact ⟨by ring, h₃⟩
    have hout' : ∀ e, e ∉ arcSet F → topPos (coverClosure (Λr := Λr) (Λc := Λc) R μ)
        IsCoverTop (.inl e) = rank μ e + (n * r + n * s) ∧ n < rank μ e := by
      intro e he
      obtain ⟨h₁, h₂, h₃⟩ := counts_of_notMem hF hst he
      rw [hpos, h₁, h₂, hn]
      exact ⟨by ring, h₃⟩
    refine L.leCount_modEq_of_aligned hlow hp n (by rw [hcard]; omega) fun x hx0 hxN => ?_
    rw [hcard] at hxN
    constructor
    · rintro ⟨e | b, ht, hx⟩
      · by_cases he : e ∈ arcSet F
        · exact Or.inl ⟨rank μ e, by rw [← hx, (hin' e he).1, mul_comm]⟩
        · have := hout' e he
          omega
      · exact ht.elim
    · intro hx
      by_cases hle : x ≤ n * p
      · obtain ⟨j, rfl⟩ := hx.resolve_right (not_lt.2 hle)
        have hp0 : 0 < p := hp.pos
        have hj0 : 0 < j := Nat.pos_of_mul_pos_left hx0
        have hjn : j ≤ n := by
          rw [mul_comm] at hle
          exact Nat.le_of_mul_le_mul_right hle hp0
        obtain ⟨e, he⟩ := exists_rank_eq hμ hj0 (by omega)
        have hmem : e ∈ arcSet F := by
          by_contra hmem
          have := (hout' e hmem).2
          omega
        exact ⟨.inl e, trivial, by rw [(hin' e hmem).1, he, mul_comm]⟩
      · obtain ⟨e, he⟩ := exists_rank_eq (j := x - (n * r + n * s)) hμ (by omega) (by omega)
        have hmem : e ∉ arcSet F := fun hmem => by
          have := (hin' e hmem).2
          omega
        exact ⟨.inl e, trivial, by rw [(hout' e hmem).1]; omega⟩
  · intro hnv
    have hex : ∃ j, 0 < j ∧ j ≤ n ∧ ∀ e, topPos (coverClosure (Λr := Λr) (Λc := Λc) R μ)
        IsCoverTop (.inl e) ≠ j * p := by
      by_contra hcon
      have hall : ∀ j, 0 < j → j ≤ n → ∃ e, rank μ e = j ∧ (rows μ e).ncard = j ∧
          (cols μ e).ncard = j := by
        intro j hj0 hjn
        by_contra hj
        refine hcon ⟨j, hj0, hjn, fun e he => hj ⟨e, ?_⟩⟩
        rw [hpos] at he
        have hb₁ : 1 ≤ (cols μ e).ncard := (Set.ncard_pos).2 ⟨_, e, self_mem_dn μ e, rfl⟩
        have ha₁ : 1 ≤ (rows μ e).ncard := (Set.ncard_pos).2 ⟨_, e, self_mem_dn μ e, rfl⟩
        have ha : (rows μ e).ncard ≤ n := hn ▸ Set.ncard_le_card _
        have hb : (cols μ e).ncard ≤ n := hn ▸ Set.ncard_le_card _
        have hbk : (cols μ e).ncard ≤ rank μ e := Set.ncard_image_le
        have hkb : rank μ e ≤ n * (cols μ e).ncard := hn ▸ rank_le_mul_cols μ e
        exact pos_arith hΛ hr hp' ha₁ ha hb₁ hb hbk hkb he
      subst hn
      obtain ⟨hs₁, hs₂⟩ := rank_image hμ src fun j hj0 hjn =>
        (hall j hj0 hjn).imp fun e he => ⟨he.1, he.2.1⟩
      obtain ⟨ht₁, ht₂⟩ := rank_image hμ tgt fun j hj0 hjn =>
        (hall j hj0 hjn).imp fun e he => ⟨he.1, he.2.2⟩
      refine hnv ⟨fun x y => ∃ e : Arc R, rank μ e ≤ Nat.card A ∧ e.val = (x, y), ⟨?_, ?_, ?_⟩,
        hμ.1, hμ.2.1, hμ.2.2.1, ?_⟩
      · intro x
        obtain ⟨e, he, hx⟩ := hs₂ x
        refine ⟨e.val.2, ⟨e, he, Prod.ext hx rfl⟩, ?_⟩
        rintro y ⟨e', he', hxy⟩
        have : e' = e := hs₁ e' e he' he ((congrArg Prod.fst hxy).trans hx.symm)
        rw [← this]
        exact (congrArg Prod.snd hxy).symm
      · intro y
        obtain ⟨e, he, hy⟩ := ht₂ y
        refine ⟨e.val.1, ⟨e, he, Prod.ext rfl hy⟩, ?_⟩
        rintro x ⟨e', he', hxy⟩
        have : e' = e := ht₁ e' e he' he ((congrArg Prod.snd hxy).trans hy.symm)
        rw [← this]
        exact (congrArg Prod.fst hxy).symm
      · rintro x y ⟨e, -, he⟩
        have := e.property
        rw [he] at this
        exact this
      · rintro e e' ⟨⟨e₀, he₀, heq⟩, hne⟩
        have : e₀ = e := Subtype.ext heq
        rw [this] at he₀
        refine lt_of_rank_lt hμ (lt_of_le_of_lt he₀ ?_)
        by_contra hle
        exact hne ⟨e', not_lt.1 hle, rfl⟩
    obtain ⟨j, hj0, hjn, hj⟩ := hex
    refine (Nat.modEq_zero_iff_dvd).2 (L.dvd_leCount hlow hp (x := j * p)
      (Nat.mul_pos hj0 hp.pos) ?_ (Dvd.intro_left j rfl) ?_)
    · rw [hcard]
      have := Nat.mul_le_mul_right p hjn
      omega
    · rintro (e | b) ht
      · exact hj e
      · exact ht.elim

end Closure

/-! ### The count modulo a prime -/

/-- **The linear extensions of the cover relation, modulo a prime.** With rows of `r` points
and columns of `s` points, where `r + s = p - 1` for a prime `p`, `r` is more than `n * (n - 1)`,
and `p` is more than `(r + n) * n`, the cover relation of a relation `R` on `n` points with `m`
arcs has `(p - 1) ^ n * n ! * (m - n)!` times as many linear extensions as `R` has cycle
covers, modulo `p`. -/
theorem leCount_coverRel_modEq {A Λr Λc : Type} [Finite A] [Finite Λr] [Finite Λc]
    (R : A → A → Prop) {p : ℕ} (hp : p.Prime) (hΛ : Nat.card Λr + Nat.card Λc = p - 1)
    (hr : Nat.card A * (Nat.card A - 1) < Nat.card Λr)
    (hp' : (Nat.card Λr + Nat.card A) * Nat.card A < p) :
    leCount (coverRel (Λr := Λr) (Λc := Λc) R) ≡
      (p - 1) ^ Nat.card A * ((Nat.card A).factorial *
        (Nat.card (Arc R) - Nat.card A).factorial *
          Nat.card {F : A → A → Prop // IsCycleCover R F}) [MOD p] := by
  by_cases hdef : Deficient R
  · have h₁ : Nat.card {F : A → A → Prop // IsCycleCover R F} = 0 := by
      have : IsEmpty {F : A → A → Prop // IsCycleCover R F} := ⟨fun F => by
        rcases hdef with ⟨v, hv⟩ | ⟨w, hw⟩
        · obtain ⟨y, hy, -⟩ := F.property.1 v
          exact hv y (F.property.2.2 v y hy)
        · obtain ⟨x, hx, -⟩ := F.property.2.1 w
          exact hw x (F.property.2.2 x w hx)⟩
      exact Nat.card_of_isEmpty
    have hA : Nonempty A := by
      rcases hdef with ⟨v, -⟩ | ⟨w, -⟩
      · exact ⟨v⟩
      · exact ⟨w⟩
    have hne : Nonempty Λr := (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt hr)).1
    obtain ⟨v⟩ := hA
    obtain ⟨l⟩ := hne
    have h₂ : leCount (coverRel (Λr := Λr) (Λc := Λc) R) = 0 := by
      have : IsEmpty {F // IsLinExt (coverRel (Λr := Λr) (Λc := Λc) R) F} :=
        ⟨fun F => F.property.1 (.inr (.inl (v, l))) (F.property.2.2.2 _ _ (Or.inl hdef))⟩
      exact Nat.card_of_isEmpty
    rw [h₁, h₂, mul_zero, mul_zero]
  have hΛ' : Nat.card Λr + Nat.card Λc + 1 = p := by
    have := hp.two_le
    omega
  have hbase : coverRel (Λr := Λr) (Λc := Λc) R = coverBase R := by
    funext a b
    exact propext ⟨fun h => h.resolve_left hdef, Or.inr⟩
  rw [hbase, leCount_eq_finsum_restrict]
  let _ := Fintype.ofFinite {μ : Arc R → Arc R → Prop // IsLinExt (fun _ _ => False) μ}
  rw [finsum_eq_sum_of_fintype]
  classical
  have hterm : ∀ μ : {μ : Arc R → Arc R → Prop // IsLinExt (fun _ _ => False) μ},
      leCount (fun a b => coverBase (Λr := Λr) (Λc := Λc) R a b ∨
          Sum.LiftRel μ.val (fun _ _ => False) a b) ≡
        (if ∃ F, IsCycleCover R F ∧ StartsWith F μ.val then (p - 1) ^ Nat.card A else 0)
          [MOD p] := by
    intro μ
    have hcl : leCount (fun a b => coverBase (Λr := Λr) (Λc := Λc) R a b ∨
          Sum.LiftRel μ.val (fun _ _ => False) a b) =
        leCount (coverClosure (Λr := Λr) (Λc := Λc) R μ.val) := by
      refine leCount_eq_of_transGen ?_ ?_
      · rintro (e | ⟨v, l⟩ | ⟨v, l⟩) (e' | ⟨v', l'⟩ | ⟨v', l'⟩) (h | h) <;>
          first
          | exact h.elim
          | exact ⟨_, self_mem_dn μ.val _, h.symm⟩
          | (cases h with | inl h => exact h)
          | (cases h with | inr h => exact h.elim)
          | nomatch h
      · rintro (e | ⟨v, l⟩ | ⟨v, l⟩) (e' | ⟨v', l'⟩ | ⟨v', l'⟩) h
        · exact .single (Or.inr (Sum.LiftRel.inl h))
        · exact h.elim
        · exact h.elim
        · obtain ⟨e₀, he₀, hv⟩ := h
          rcases he₀ with he₀ | he₀
          · subst he₀
            exact .single (Or.inl hv.symm)
          · have hb : coverBase (Λr := Λr) (Λc := Λc) R (.inr (.inl (v, l))) (.inl e₀) := hv.symm
            exact .tail (.single (Or.inl hb)) (Or.inr (Sum.LiftRel.inl he₀))
        · exact h.elim
        · exact h.elim
        · obtain ⟨e₀, he₀, hv⟩ := h
          rcases he₀ with he₀ | he₀
          · subst he₀
            exact .single (Or.inl hv.symm)
          · have hb : coverBase (Λr := Λr) (Λc := Λc) R (.inr (.inr (v, l))) (.inl e₀) := hv.symm
            exact .tail (.single (Or.inl hb)) (Or.inr (Sum.LiftRel.inl he₀))
        · exact h.elim
        · exact h.elim
    rw [hcl]
    obtain ⟨h₁, h₂⟩ :=
      leCount_coverClosure_modEq (Λr := Λr) (Λc := Λc) hdef hp hΛ' hr hp' μ.property
    split_ifs with h
    · exact h₁ h
    · exact h₂ h
  refine (Nat.ModEq.sum fun μ _ => hterm μ).trans ?_
  have hcard : (Finset.univ.filter
      fun μ : {μ : Arc R → Arc R → Prop // IsLinExt (fun _ _ => False) μ} =>
        ∃ F, IsCycleCover R F ∧ StartsWith F μ.val).card =
      (Nat.card A).factorial * (Nat.card (Arc R) - Nat.card A).factorial *
        Nat.card {F : A → A → Prop // IsCycleCover R F} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_startsWith R
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hcard,
    mul_comm]

end DescriptiveComplexity
