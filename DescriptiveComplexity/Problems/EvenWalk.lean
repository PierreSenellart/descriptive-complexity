/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Even
public import DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.OrderWalk

/-!
# Walking a linear order two steps at a time

The gadget behind the order-invariant inexpressibility of the graph problems
of the catalog: on a finite linear order, the edges joining each element to the
one two steps further (`DescriptiveComplexity.Step2`, first-order definable as
`DescriptiveComplexity.step2F`) lead from the least element to exactly the
elements of even rank (`DescriptiveComplexity.reflTransGen_step2_iff`). So the
greatest element is reachable from the least one exactly when the order has an
odd number of elements, and EVEN, which no first-order sentence defines even
with the order in hand (`DescriptiveComplexity.even_not_foDefinable`), reduces
to reachability, connectivity, and acyclicity by ordered first-order
reductions of dimension one.

Locality (`DescriptiveComplexity.Games.Hanf`) proves the same problems
inexpressible without an order, which these reductions do not give; and they
prove them inexpressible with one, which locality does not give.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

/-! ### Two steps along the order -/

section Walk

variable {A : Type} [LinearOrder A] [Finite A]

/-- `y` lies two steps after `x` in the order. -/
def Step2 (x y : A) : Prop :=
  ∃ z, x ⋖ z ∧ z ⋖ y

/-- Consecutive ranks are a cover. -/
theorem covBy_of_orank {u v : A} (huv : orank v = orank u + 1) : u ⋖ v :=
  ⟨lt_of_not_ge fun h => by have := orank_le_orank h; omega,
    fun c huc hcv => by
      have := orank_lt_orank huc
      have := orank_lt_orank hcv
      omega⟩

theorem step2_iff {x y : A} : Step2 x y ↔ orank y = orank x + 2 := by
  constructor
  · rintro ⟨z, hxz, hzy⟩
    rw [orank_covBy hzy, orank_covBy hxz]
  · intro h
    have hy := orank_lt_card y
    obtain ⟨z, hz⟩ := exists_orank_eq (A := A) (m := orank x + 1) (by omega)
    exact ⟨z, covBy_of_orank hz, covBy_of_orank (by omega)⟩

/-- **The two-step walk reaches the elements at an even distance above.** -/
theorem reflTransGen_step2_iff {x y : A} :
    Relation.ReflTransGen Step2 x y ↔ orank x ≤ orank y ∧ Even (orank y - orank x) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨le_rfl, by simp⟩
    | tail _ hbc ih =>
      rw [step2_iff] at hbc
      obtain ⟨h1, h2⟩ := ih
      rw [Nat.even_iff] at h2 ⊢
      omega
  · rintro ⟨hle, hev⟩
    obtain ⟨d, hd⟩ : ∃ d, orank y = orank x + d := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
    rw [hd, Nat.add_sub_cancel_left] at hev
    clear hle
    induction d using Nat.strong_induction_on generalizing y with
    | _ d ih =>
      rcases Nat.lt_or_ge d 2 with hlt | hge
      · obtain rfl : d = 0 := by rw [Nat.even_iff] at hev; omega
        rw [orank_inj (by omega : orank y = orank x)]
      · have hy := orank_lt_card y
        obtain ⟨w, hw⟩ := exists_orank_eq (A := A) (m := orank x + (d - 2)) (by omega)
        refine (ih (d - 2) (by omega) ?_ hw).tail (step2_iff.mpr (by omega))
        rw [Nat.even_iff] at hev ⊢
        omega

theorem exists_isMin_rank [Nonempty A] : ∃ x : A, ∀ a, x ≤ a := by
  obtain ⟨x, hx⟩ := exists_orank_eq (A := A) (m := 0) Nat.card_pos
  exact ⟨x, fun a => le_of_not_gt fun h => by have := orank_lt_orank h; omega⟩

theorem exists_isMax_rank [Nonempty A] : ∃ y : A, ∀ a, a ≤ y := by
  obtain ⟨y, hy⟩ := exists_orank_eq (A := A) (m := Nat.card A - 1)
    (Nat.sub_lt Nat.card_pos Nat.one_pos)
  exact ⟨y, fun a => le_of_not_gt fun h => by
    have := orank_lt_orank h
    have := orank_lt_card a
    omega⟩

/-- **The greatest element is two steps at a time from the least exactly when
the order has an odd number of elements.** -/
theorem reach_min_max_iff [Nonempty A] {x y : A} (hx : ∀ a, x ≤ a) (hy : ∀ a, a ≤ y) :
    Relation.ReflTransGen Step2 x y ↔ ¬Even (Nat.card A) := by
  rw [reflTransGen_step2_iff, orank_eq_zero hx, orank_isTop hy]
  have := Nat.card_pos (α := A)
  rw [Nat.even_iff, Nat.even_iff]
  omega

end Walk

/-! ### Complements -/

/-- Order-invariant first-order definability is closed under complement. -/
theorem FODefinable.compl {L : Language.{0, 0}} [L.IsRelational] {P : DecisionProblem L}
    (h : FODefinable P) : FODefinable Pᶜ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨∼φ, fun A _ _ _ _ => ?_⟩
  rw [Sentence.realize_not, ← hφ A]
  exact Iff.rfl

/-! ### The formula -/

section Formula

variable {L : Language.{0, 0}} {α : Type}

/-- `y` lies two steps after `x`, as a formula over the ordered expansion. -/
noncomputable def step2F (x y : α) : (L.sum Language.order).Formula α :=
  (succF (Sum.inl x) (Sum.inr 0) ⊓ succF (Sum.inr 0) (Sum.inl y)).iExs (Fin 1)

variable {A : Type} [L.Structure A] [LinearOrder A] {v : α → A}

theorem covBy_iff_forall {a b : A} : a ⋖ b ↔ a < b ∧ ∀ c : A, ¬(a < c ∧ c < b) :=
  ⟨fun h => ⟨h.1, fun _ hc => h.2 hc.1 hc.2⟩, fun h => ⟨h.1, fun c h1 h2 => h.2 c ⟨h1, h2⟩⟩⟩

@[simp]
theorem realize_step2F (x y : α) :
    (step2F (L := L) x y).Realize v ↔ ∃ z, v x ⋖ z ∧ z ⋖ v y := by
  rw [step2F]
  simp only [Formula.realize_iExs, Formula.realize_inf, realize_succF, Sum.elim_inl,
    Sum.elim_inr, covBy_iff_forall]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨z, h⟩ => ⟨fun _ => z, h⟩⟩

end Formula

/-! ### Interpretations of dimension one with one tag -/

section Points

variable {L L' : Language.{0, 0}} (I : FOInterpretation L L' Unit 1) {A : Type}

/-- The point of the interpreted structure standing for an element. -/
def upt (a : A) : I.Map A :=
  ((), fun _ => a)

variable {I}

theorem eq_upt (p : I.Map A) : p = upt I (p.2 0) := by
  obtain ⟨⟨⟩, f⟩ := p
  refine Prod.ext rfl (funext fun i => ?_)
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- The points of the interpreted structure are the elements. -/
def uptEquiv : I.Map A ≃ A where
  toFun p := p.2 0
  invFun := upt I
  left_inv p := (eq_upt p).symm
  right_inv _ := rfl

/-- Paths along a relation on the points are paths along the relation it
reads on the elements. -/
theorem reflTransGen_upt {E : I.Map A → I.Map A → Prop} {S : A → A → Prop}
    (hE : ∀ p q, E p q ↔ S (p.2 0) (q.2 0)) (p q : I.Map A) :
    Relation.ReflTransGen E p q ↔ Relation.ReflTransGen S (p.2 0) (q.2 0) := by
  constructor
  · exact Relation.ReflTransGen.lift (fun p : I.Map A => p.2 0) (fun p q h => (hE p q).mp h) p q
  · intro h
    rw [eq_upt p, eq_upt q]
    exact Relation.ReflTransGen.lift (upt I) (fun a b h => (hE _ _).mpr h) _ _ h

end Points

end DescriptiveComplexity
