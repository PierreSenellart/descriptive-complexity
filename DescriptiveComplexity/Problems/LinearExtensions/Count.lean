/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.LinearExtensions.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card

/-!
# Counting the linear extensions of a relation

General lemmas on `DescriptiveComplexity.leCount`, the number of linear
extensions of an arbitrary binary relation on a finite type, the tools a
reduction between counting problems on orders computes with.

* `DescriptiveComplexity.leCount_congr`: the number is invariant under
  relabeling.
* `DescriptiveComplexity.leCount_eq_of_transGen`: adding pairs that the
  relation already implies by transitivity does not change it.
* `DescriptiveComplexity.leCount_eq_finsum_restrict`: on a sum type, the
  linear extensions are partitioned by the linear order they induce on the
  first summand.
* `DescriptiveComplexity.leCount_optRel`: the linear extensions of a relation
  with one new point, required to be below the points of a given set and
  otherwise unrelated, are the pairs of a linear extension of the relation and
  of a position for the new point, i.e., the point right above it, or nothing
  when it is the greatest (`DescriptiveComplexity.optInsert`).
* `DescriptiveComplexity.leCount_optBelow`, the case of a new point below a
  single point whose number of predecessors is forced, and
  `DescriptiveComplexity.leCount_optIsolated`, the case of an isolated new
  point, both follow.
* `DescriptiveComplexity.leCount_false`: the empty relation on `n` points has
  `n !` linear extensions.
-/

@[expose] public section

namespace DescriptiveComplexity

/-- The number of linear extensions of a relation. -/
noncomputable def leCount {T : Type} (S : T → T → Prop) : ℕ :=
  Nat.card {F : T → T → Prop // IsLinExt S F}

/-! ### Linear extensions -/

section Basic

variable {T : Type} {S S' F F' : T → T → Prop}

/-- A linear extension of a relation is one of every smaller relation. -/
theorem IsLinExt.mono (h : ∀ x y, S' x y → S x y) (hF : IsLinExt S F) : IsLinExt S' F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, fun x y hxy => hF.2.2.2 x y (h x y hxy)⟩

/-- A linear extension is asymmetric. -/
theorem IsLinExt.asymm (hF : IsLinExt S F) {x y : T} (h : F x y) : ¬F y x :=
  fun h' => hF.1 x (hF.2.1 x y x h h')

/-- Two strict linear orders, one contained in the other, are equal. -/
theorem IsLinExt.eq_of_le (hF : IsLinExt S F) (hF' : IsLinExt S' F')
    (h : ∀ x y, F x y → F' x y) : F = F' := by
  funext x y
  refine propext ⟨h x y, fun h' => ?_⟩
  rcases hF.2.2.1 x y with h1 | h1 | h1
  · exact h1
  · exact absurd (h y x h1) (hF'.asymm h')
  · subst h1
    exact absurd h' (hF'.1 x)

/-- A linear extension contains the transitive closure of the relation. -/
theorem IsLinExt.of_transGen (h : ∀ x y, S' x y → Relation.TransGen S x y)
    (hF : IsLinExt S F) : IsLinExt S' F := by
  have key : ∀ x y, Relation.TransGen S x y → F x y := by
    intro x y hxy
    induction hxy with
    | single h => exact hF.2.2.2 _ _ h
    | tail _ h ih => exact hF.2.1 _ _ _ ih (hF.2.2.2 _ _ h)
  exact ⟨hF.1, hF.2.1, hF.2.2.1, fun x y hxy => key x y (h x y hxy)⟩

/-- The pullback of a linear extension along an injective map is a linear
extension of every relation the map sends into the extended one. -/
theorem IsLinExt.comap {T' : Type} {S' F' : T' → T' → Prop} {f : T → T'}
    (hf : Function.Injective f) (h : ∀ x y, S x y → S' (f x) (f y)) (hF : IsLinExt S' F') :
    IsLinExt S fun x y => F' (f x) (f y) :=
  ⟨fun x => hF.1 (f x), fun x y z => hF.2.1 (f x) (f y) (f z),
    fun x y => (hF.2.2.1 (f x) (f y)).imp_right fun h' => h'.imp_right fun h'' => hf h'',
    fun x y hxy => hF.2.2.2 _ _ (h x y hxy)⟩

end Basic

/-! ### Relabeling and implied pairs -/

/-- **The number of linear extensions is invariant under relabeling.** -/
theorem leCount_congr {T T' : Type} (e : T ≃ T') {S : T → T → Prop} {S' : T' → T' → Prop}
    (h : ∀ x y, S x y ↔ S' (e x) (e y)) : leCount S = leCount S' := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.arrowCongr e (Equiv.arrowCongr e (Equiv.refl Prop)))
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩)
  · change IsLinExt S' fun x y => F (e.symm x) (e.symm y)
    exact hF.comap e.symm.injective fun x y hxy => (h _ _).2 (by simpa using hxy)
  · change IsLinExt S' fun x y => F (e.symm x) (e.symm y) at hF
    have h' := hF.comap e.injective fun x y hxy => (h x y).1 hxy
    simpa using h'

/-- **Pairs implied by transitivity do not matter**: a relation between `S`
and its transitive closure has the linear extensions of `S`. -/
theorem leCount_eq_of_transGen {T : Type} {S S' : T → T → Prop}
    (h₁ : ∀ x y, S x y → S' x y) (h₂ : ∀ x y, S' x y → Relation.TransGen S x y) :
    leCount S = leCount S' :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨.of_transGen h₂, .mono h₁⟩)

/-! ### Decomposition by the order induced on a part -/

/-- **The linear extensions of a relation on a sum are partitioned by the
linear order they induce on the first summand.** -/
theorem leCount_eq_finsum_restrict {T₁ T₂ : Type} [Finite T₁] [Finite T₂]
    (S : T₁ ⊕ T₂ → T₁ ⊕ T₂ → Prop) :
    leCount S = ∑ᶠ μ : {μ : T₁ → T₁ → Prop // IsLinExt (fun _ _ => False) μ},
      leCount fun a b => S a b ∨ Sum.LiftRel μ.val (fun _ _ => False) a b := by
  let _ := Fintype.ofFinite {μ : T₁ → T₁ → Prop // IsLinExt (fun _ _ => False) μ}
  rw [finsum_eq_sum_of_fintype]
  unfold leCount
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun F =>
        ⟨⟨fun x y => F.val (Sum.inl x) (Sum.inl y),
            F.property.comap Sum.inl_injective fun _ _ h => h.elim⟩,
          ⟨F.val, F.property.1, F.property.2.1, F.property.2.2.1, ?_⟩⟩
      invFun := fun x => ⟨x.2.val, x.2.property.mono fun _ _ h => Or.inl h⟩
      left_inv := fun _ => rfl
      right_inv := ?_ }
  · rintro a b (h | h)
    · exact F.property.2.2.2 a b h
    · cases h with
      | inl h => exact h
      | inr h => exact h.elim
  · rintro ⟨⟨μ, hμ⟩, ⟨F, hF⟩⟩
    have hF' : IsLinExt (fun _ _ => False) fun x y => F (Sum.inl x) (Sum.inl y) :=
      hF.comap Sum.inl_injective fun _ _ h => h.elim
    have : μ = fun x y => F (Sum.inl x) (Sum.inl y) :=
      hμ.eq_of_le hF' fun x y h => hF.2.2.2 _ _ (Or.inr (Sum.LiftRel.inl h))
    subst this
    rfl

/-! ### Adding a point -/

section Option

variable {T : Type}

/-- The relation `S` with a new point below the points of `Y`, and related to
nothing else. -/
def optRel (S : T → T → Prop) (Y : T → Prop) : Option T → Option T → Prop
  | some a, some b => S a b
  | none, some b => Y b
  | _, none => False

/-- The relation `S` with a new point below `y`. -/
def optBelow (S : T → T → Prop) (y : T) : Option T → Option T → Prop
  | some a, some b => S a b
  | none, some b => b = y
  | _, none => False

/-- The relation `S` with a new point related to nothing. -/
def optIsolated (S : T → T → Prop) : Option T → Option T → Prop
  | some a, some b => S a b
  | _, _ => False

/-- A **position** for a new point in the order `F` is the point right above
it, or `none` when the new point is the greatest; `optLe F p b` says that the
position `p` is at most `b`, i.e., that the new point is below `b`. -/
def optLe (F : T → T → Prop) : Option T → T → Prop
  | some a, b => a = b ∨ F a b
  | none, _ => False

/-- The order `F` with a new point inserted at the position `p`. -/
def optInsert (F : T → T → Prop) (p : Option T) : Option T → Option T → Prop
  | some a, some b => F a b
  | none, some b => optLe F p b
  | some a, none => ¬optLe F p a
  | none, none => False

private theorem optLe_trans {S F : T → T → Prop} (hF : IsLinExt S F) {p : Option T} {a b : T}
    (h : optLe F p a) (hab : F a b) : optLe F p b := by
  cases p with
  | none => exact h
  | some c =>
    rcases h with rfl | h
    · exact Or.inr hab
    · exact Or.inr (hF.2.1 _ _ _ h hab)

/-- Inserting a new point in a linear extension of `S`, at a position below
the points of `Y`, gives a linear extension of `optRel S Y`. -/
theorem isLinExt_optInsert {S F : T → T → Prop} {Y : T → Prop} {p : Option T}
    (hF : IsLinExt S F) (hp : ∀ b, Y b → optLe F p b) :
    IsLinExt (optRel S Y) (optInsert F p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | a)
    · exact id
    · exact hF.1 a
  · rintro (_ | a) (_ | b) (_ | c) h₁ h₂
    · exact h₁
    · exact h₁.elim
    · exact h₂ h₁
    · exact optLe_trans hF h₁ h₂
    · exact h₂.elim
    · rcases hF.2.2.1 a c with h | h | h
      · exact h
      · exact absurd (optLe_trans hF h₂ h) h₁
      · subst h
        exact absurd h₂ h₁
    · exact fun h => h₂ (optLe_trans hF h h₁)
    · exact hF.2.1 a b c h₁ h₂
  · rintro (_ | a) (_ | b)
    · exact Or.inr (Or.inr rfl)
    · by_cases h : optLe F p b
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · by_cases h : optLe F p a
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases hF.2.2.1 a b with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (congrArg some h))
  · rintro (_ | a) (_ | b) h
    · exact h
    · exact hp b h
    · exact h.elim
    · exact hF.2.2.2 a b h

/-- The order and the position are determined by the result of the
insertion. -/
theorem optInsert_inj {S F F' : T → T → Prop} {p p' : Option T} (hF : IsLinExt S F)
    (h : optInsert F p = optInsert F' p') : F = F' ∧ p = p' := by
  have hFF : F = F' := by
    funext a b
    exact congrFun (congrFun h (some a)) (some b)
  subst hFF
  refine ⟨rfl, ?_⟩
  have hle : ∀ b, optLe F p b ↔ optLe F p' b := fun b =>
    iff_of_eq (congrFun (congrFun h none) (some b))
  cases p with
  | none =>
    cases p' with
    | none => rfl
    | some a' => exact ((hle a').2 (Or.inl rfl)).elim
  | some a =>
    cases p' with
    | none => exact ((hle a).1 (Or.inl rfl)).elim
    | some a' =>
      rcases (hle a).1 (Or.inl rfl) with h₁ | h₁
      · rw [h₁]
      · rcases (hle a').2 (Or.inl rfl) with h₂ | h₂
        · rw [h₂]
        · exact absurd h₂ (hF.asymm h₁)

/-- Every linear extension of `optRel S Y` is the insertion of the new point
in a linear extension of `S`, at a position below the points of `Y`. -/
theorem exists_eq_optInsert [Finite T] {S : T → T → Prop} {Y : T → Prop}
    {G : Option T → Option T → Prop} (hG : IsLinExt (optRel S Y) G) :
    ∃ F p, IsLinExt S F ∧ (∀ b, Y b → optLe F p b) ∧ G = optInsert F p := by
  have hF : IsLinExt S fun a b => G (some a) (some b) :=
    hG.comap (Option.some_injective T) fun _ _ h => h
  obtain ⟨p, hp⟩ : ∃ p, ∀ b, G none (some b) ↔ optLe (fun a b => G (some a) (some b)) p b := by
    by_cases hex : ∃ a, G none (some a)
    · have : IsTrans T fun a b => G (some a) (some b) := ⟨hF.2.1⟩
      have : Std.Irrefl fun a b : T => G (some a) (some b) := ⟨hF.1⟩
      obtain ⟨a, ha, hmin⟩ :=
        (Finite.wellFounded_of_trans_of_irrefl fun a b => G (some a) (some b)).has_min
          {a | G none (some a)} hex
      refine ⟨some a, fun b => ⟨fun hb => ?_, ?_⟩⟩
      · rcases hF.2.2.1 a b with h | h | h
        · exact Or.inr h
        · exact absurd h (hmin b hb)
        · exact Or.inl h
      · rintro (rfl | h)
        · exact ha
        · exact hG.2.1 _ _ _ ha h
    · exact ⟨none, fun b => ⟨fun hb => hex ⟨b, hb⟩, fun hb => hb.elim⟩⟩
  refine ⟨_, p, hF, fun b hb => (hp b).1 (hG.2.2.2 none (some b) hb), ?_⟩
  funext x y
  cases x with
  | none =>
    cases y with
    | none => exact propext ⟨fun h => hG.1 none h, fun h => h.elim⟩
    | some b => exact propext (hp b)
  | some a =>
    cases y with
    | none =>
      refine propext ⟨fun h h' => hG.asymm h ((hp a).2 h'), fun h => ?_⟩
      rcases hG.2.2.1 (some a) none with h' | h' | h'
      · exact h'
      · exact absurd ((hp a).1 h') h
      · exact (Option.some_ne_none a h').elim
    | some b => rfl

/-- **Adding a point below the points of a set.** When every linear extension
of `S` leaves the same number `c` of positions for a new point that has to be
below the points of `Y`, the relation with the new point has `c` times as many
linear extensions as `S`. -/
theorem leCount_optRel [Finite T] (S : T → T → Prop) (Y : T → Prop) (c : ℕ)
    (hc : ∀ F, IsLinExt S F → Nat.card {p : Option T // ∀ b, Y b → optLe F p b} = c) :
    leCount (optRel S Y) = c * leCount S := by
  let _ := Fintype.ofFinite {F : T → T → Prop // IsLinExt S F}
  have hbij : Function.Bijective
      fun x : (F : {F : T → T → Prop // IsLinExt S F}) ×
          {p : Option T // ∀ b, Y b → optLe F.val p b} =>
        (⟨optInsert x.1.val x.2.val, isLinExt_optInsert x.1.property x.2.property⟩ :
          {G : Option T → Option T → Prop // IsLinExt (optRel S Y) G}) := by
    constructor
    · rintro ⟨⟨F, hF⟩, ⟨p, hp⟩⟩ ⟨⟨F', hF'⟩, ⟨p', hp'⟩⟩ h
      obtain ⟨rfl, rfl⟩ := optInsert_inj hF (Subtype.ext_iff.mp h)
      rfl
    · rintro ⟨G, hG⟩
      obtain ⟨F, p, hF, hp, rfl⟩ := exists_eq_optInsert hG
      exact ⟨⟨⟨F, hF⟩, ⟨p, hp⟩⟩, rfl⟩
  unfold leCount
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sigma,
    Finset.sum_congr rfl fun F _ => hc F.val F.property, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul, Nat.mul_comm]

/-- **Adding a point below a point whose number of predecessors is forced.**
When `y` has `r` predecessors in every linear extension of `S`, the relation
with a new point below `y` has `r + 1` times as many linear extensions. -/
theorem leCount_optBelow [Finite T] (S : T → T → Prop) (y : T) (r : ℕ)
    (hr : ∀ F, IsLinExt S F → Nat.card {a : T // F a y} = r) :
    leCount (optBelow S y) = (r + 1) * leCount S := by
  have heq : optBelow S y = optRel S fun b => b = y := by
    funext a b
    rcases a with _ | a <;> rcases b with _ | b <;> rfl
  rw [heq]
  refine leCount_optRel S _ (r + 1) fun F hF => ?_
  have hbij : Function.Bijective
      (fun o : Option {a : T // F a y} =>
        (match o with
          | none => ⟨some y, fun b hb => Or.inl hb.symm⟩
          | some a => ⟨some a.val, fun b hb => Or.inr (hb ▸ a.property)⟩ :
          {p : Option T // ∀ b, b = y → optLe F p b})) := by
    constructor
    · rintro (_ | ⟨a, ha⟩) (_ | ⟨a', ha'⟩) h
      · rfl
      · have h' : y = a' := Option.some.inj (Subtype.ext_iff.mp h)
        subst h'
        exact absurd ha' (hF.1 _)
      · have h' : a = y := Option.some.inj (Subtype.ext_iff.mp h)
        subst h'
        exact absurd ha (hF.1 _)
      · have h' : a = a' := Option.some.inj (Subtype.ext_iff.mp h)
        subst h'
        rfl
    · rintro ⟨_ | a, hp⟩
      · exact (hp y rfl).elim
      · rcases hp y rfl with h | h
        · subst h
          exact ⟨none, rfl⟩
        · exact ⟨some ⟨a, h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Finite.card_option, hr F hF]

/-- **Adding an isolated point** multiplies the number of linear extensions by
the number of points plus one. -/
theorem leCount_optIsolated [Finite T] (S : T → T → Prop) :
    leCount (optIsolated S) = (Nat.card T + 1) * leCount S := by
  have heq : optIsolated S = optRel S fun _ => False := by
    funext a b
    rcases a with _ | a <;> rcases b with _ | b <;> rfl
  rw [heq]
  refine leCount_optRel S _ _ fun F _ => ?_
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ h => h.elim), Finite.card_option]

end Option

/-! ### The empty relation -/

/-- **The empty relation on `n` points has `n !` linear extensions.** -/
theorem leCount_false {T : Type} [Finite T] :
    leCount (fun _ _ : T => False) = (Nat.card T).factorial := by
  refine Finite.induction_empty_option
    (P := fun T => leCount (fun _ _ : T => False) = (Nat.card T).factorial) ?_ ?_ ?_ T
  · intro α β e h
    rw [← leCount_congr e (S := fun _ _ => False) fun _ _ => Iff.rfl, h, Nat.card_congr e]
  · have : Nonempty {F : PEmpty → PEmpty → Prop // IsLinExt (fun _ _ => False) F} :=
      ⟨⟨fun _ _ => False, fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩⟩
    rw [leCount, Nat.card_unique, Nat.card_of_isEmpty, Nat.factorial_zero]
  · intro α _ h
    have heq : (fun _ _ : Option α => False) = optIsolated fun _ _ : α => False := by
      funext a b
      rcases a with _ | a <;> rcases b with _ | b <;> rfl
    rw [heq, leCount_optIsolated, h, Finite.card_option, Nat.factorial_succ]

end DescriptiveComplexity
