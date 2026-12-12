/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.LanguageMap

/-!
# Predicates one formula says over a family of structures

An induction, an interpretation, or a reduction carries one formula per
relation, the same at every structure. Writing such a formula by hand and then
proving what it says costs more than the mathematics behind it. A predicate on
valuations is **defined** (`DescriptiveComplexity.Defines`) over a family of
structures when one formula says it at every member; defined predicates are
closed under the connectives, the quantifiers over an element or a tuple,
finite conjunctions and disjunctions, and renaming of variables. A predicate is
shown defined by following its own shape, and the formula is never written.

The family is arbitrary, indexed by any type `E`: the instances of a
vocabulary, or these instances together with an assignment of relation
variables, when the formula is the step of an induction.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

universe u

variable {M : Language.{0, 0}} {E : Type u} (car : E → Type) (str : ∀ e, M.Structure (car e))

/-- **A predicate defined over a family of structures**: one formula of `M`
says it at every member. -/
def Defines {α : Type} (P : ∀ e, (α → car e) → Prop) : Prop :=
  ∃ φ : M.Formula α, ∀ (e : E) (v : α → car e), @Formula.Realize M (car e) (str e) α φ v ↔ P e v

namespace Defines

variable {car str} {α β : Type} {P Q : ∀ e, (α → car e) → Prop}

theorem congr (h : Defines car str Q) (hiff : ∀ e (v : α → car e), P e v ↔ Q e v) :
    Defines car str P := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun e v => (hφ e v).trans (hiff e v).symm⟩

/-- What a given formula says. -/
theorem formula (φ : M.Formula α) :
    Defines car str fun e v => @Formula.Realize M (car e) (str e) α φ v :=
  ⟨φ, fun _ _ => Iff.rfl⟩

/-- A statement that depends on nothing. -/
theorem prop (p : Prop) : Defines (α := α) car str fun _ _ => p := by
  by_cases hp : p
  · refine ⟨⊤, fun e v => iff_of_true ?_ hp⟩
    let := str e
    exact Formula.realize_top.mpr trivial
  · exact ⟨⊥, fun e v => iff_of_false (fun h => h) hp⟩

theorem and (hP : Defines car str P) (hQ : Defines car str Q) :
    Defines car str fun e v => P e v ∧ Q e v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ ⊓ ψ, fun e v => ?_⟩
  let := str e
  rw [Formula.realize_inf]
  exact and_congr (hφ e v) (hψ e v)

theorem or (hP : Defines car str P) (hQ : Defines car str Q) :
    Defines car str fun e v => P e v ∨ Q e v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ ⊔ ψ, fun e v => ?_⟩
  let := str e
  rw [Formula.realize_sup]
  exact or_congr (hφ e v) (hψ e v)

theorem not (hP : Defines car str P) : Defines car str fun e v => ¬P e v := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨∼φ, fun e v => ?_⟩
  let := str e
  rw [Formula.realize_not]
  exact not_congr (hφ e v)

theorem imp (hP : Defines car str P) (hQ : Defines car str Q) :
    Defines car str fun e v => P e v → Q e v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ.imp ψ, fun e v => ?_⟩
  let := str e
  rw [Formula.realize_imp]
  exact imp_congr (hφ e v) (hψ e v)

theorem iff (hP : Defines car str P) (hQ : Defines car str Q) :
    Defines car str fun e v => (P e v ↔ Q e v) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ _ => iff_iff_implies_and_implies

/-- A finite conjunction. -/
theorem fall {ι : Type} [Finite ι] {P : ι → ∀ e, (α → car e) → Prop}
    (h : ∀ i, Defines car str (P i)) : Defines car str fun e v => ∀ i, P i e v := by
  choose φ hφ using h
  refine ⟨Formula.iInf φ, fun e v => ?_⟩
  let := str e
  exact (BoundedFormula.realize_iInf (f := φ)).trans (forall_congr' fun i => hφ i e v)

/-- A finite disjunction. -/
theorem fex {ι : Type} [Finite ι] {P : ι → ∀ e, (α → car e) → Prop}
    (h : ∀ i, Defines car str (P i)) : Defines car str fun e v => ∃ i, P i e v := by
  choose φ hφ using h
  refine ⟨Formula.iSup φ, fun e v => ?_⟩
  let := str e
  exact (BoundedFormula.realize_iSup (f := φ)).trans (exists_congr fun i => hφ i e v)

/-- Some tuple. -/
theorem exT [Finite β] {Q : ∀ e, (α → car e) → (β → car e) → Prop}
    (h : Defines (α := α ⊕ β) car str fun e v => Q e (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    Defines car str fun e v => ∃ w : β → car e, Q e v w := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.iExs β, fun e v => ?_⟩
  let := str e
  rw [Formula.realize_iExs]
  exact exists_congr fun w => hφ e (Sum.elim v w)

/-- Every tuple. -/
theorem allT [Finite β] {Q : ∀ e, (α → car e) → (β → car e) → Prop}
    (h : Defines (α := α ⊕ β) car str fun e v => Q e (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    Defines car str fun e v => ∀ w : β → car e, Q e v w := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.iAlls β, fun e v => ?_⟩
  let := str e
  rw [Formula.realize_iAlls]
  exact forall_congr' fun w => hφ e (Sum.elim v w)

/-- The variables renamed. -/
theorem relabel {P : ∀ e, (β → car e) → Prop} (h : Defines car str P) (g : β → α) :
    Defines car str fun e (v : α → car e) => P e (v ∘ g) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.relabel g, fun e v => ?_⟩
  let := str e
  rw [Formula.realize_relabel]
  exact hφ e (v ∘ g)

/-- Equality of two variables. -/
theorem eq (x y : α) : Defines car str fun e (v : α → car e) => v x = v y := by
  refine ⟨Term.equal (Term.var x) (Term.var y), fun e v => ?_⟩
  let := str e
  rw [Formula.realize_equal]
  exact Iff.rfl

/-- Equality of two tuples of variables. -/
theorem eqT {n : ℕ} (xs ys : Fin n → α) :
    Defines car str fun e (v : α → car e) => v ∘ xs = v ∘ ys :=
  (fall fun k => eq (xs k) (ys k)).congr fun _ _ => funext_iff

/-- **A formula of a smaller vocabulary**, read through a map of vocabularies
along which every member expands a structure of the smaller one. -/
theorem onLHom {M' : Language.{0, 0}} (Φ : M' →ᴸ M) (str' : ∀ e, M'.Structure (car e))
    (hexp : ∀ e, @LHom.IsExpansionOn M' M Φ (car e) (str' e) (str e))
    (φ : M'.Formula α) :
    Defines car str fun e v => @Formula.Realize M' (car e) (str' e) α φ v := by
  refine ⟨Φ.onFormula φ, fun e v => ?_⟩
  let := str e
  let := str' e
  have := hexp e
  exact LHom.realize_onFormula Φ φ

end Defines

end DescriptiveComplexity
