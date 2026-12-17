/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Interpretation

/-!
# Constraint satisfaction problems and primitive-positive interpretations

The **constraint satisfaction problem** of a structure `B`, its *template*,
asks of a structure `A` over the same vocabulary whether there is a
homomorphism `A → B` (`DescriptiveComplexity.CSP`): the elements of `A` are
the variables, its tuples the constraints, and `B` says which values each
relation allows. 3-colorability is `CSP(K₃)`, 3SAT is the CSP of the Boolean
structure with one relation per clause type, and so on
([Feder and Vardi 1998][feder1998computational]).

## Primitive-positive formulas and interpretations

A **primitive-positive (pp) formula** is an existentially quantified
conjunction of atoms (`DescriptiveComplexity.PPFormula`). Here atoms are
relational only: equality atoms are left out, the reduction having no means of
identifying two variables of an instance.

A structure `B'` **pp-interprets** `B`
(`DescriptiveComplexity.PPInterpretation`) when, for some dimension `d`, a
pp formula picks out a set of `d`-tuples of `B'`, a surjection maps them
onto `B`, and every relation of `B` is the image of the set that a pp formula
defines on these tuples. The textbook notion also asks the kernel of the
surjection to be pp-definable; that is not needed for the reduction, so it is
not asked. With `d = 1`, the domain all of `B'` and the identity map, this is
**pp-definability**: every relation of `B` is pp-definable in `B'`, the
relational clone of `B` being contained in that of `B'`
([Jeavons 1998][jeavons1998algebraic]).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Constraint satisfaction problems -/

section CSP

variable {L : Language.{0, 0}} [L.IsRelational]

/-- **The constraint satisfaction problem of the template `B`**: is there a
homomorphism from the instance to `B`? -/
def CSP (B : Type) [L.Structure B] : DecisionProblem L where
  Holds A _ := Nonempty (A →[L] B)
  iso_invariant e := ⟨fun ⟨f⟩ => ⟨f.comp e.symm.toHom⟩, fun ⟨f⟩ => ⟨f.comp e.toHom⟩⟩

theorem csp_apply (B : Type) [L.Structure B] (A : Type) [L.Structure A] :
    CSP (L := L) B A ↔ Nonempty (A →[L] B) :=
  Iff.rfl

end CSP

/-! ### Primitive-positive formulas -/

/-- A **primitive-positive formula** with free variables `α`: some
existentially quantified variables, and for each relation symbol a list of
atoms, their arguments being free or quantified variables. Finitely many
symbols carry atoms, so the conjunction is finite. -/
structure PPFormula (L : Language.{0, 0}) (α : Type) where
  /-- The number of existentially quantified variables. -/
  e : ℕ
  /-- The atoms, symbol by symbol. -/
  atoms : ∀ {n : ℕ}, L.Relations n → List (Fin n → α ⊕ Fin e)
  /-- Finitely many symbols carry atoms. -/
  finite : {R : Σ n, L.Relations n | atoms R.2 ≠ []}.Finite

namespace PPFormula

variable {L : Language.{0, 0}} {α : Type}

/-- The conjunction of the atoms, at a valuation of all the variables. -/
def Body (φ : PPFormula L α) {M : Type} [L.Structure M] (v : α → M) (w : Fin φ.e → M) : Prop :=
  ∀ {n : ℕ} (R : L.Relations n), ∀ args ∈ φ.atoms R, RelMap R fun j => Sum.elim v w (args j)

/-- A pp formula holds at a valuation of its free variables when some values
of the quantified ones satisfy every atom. -/
def Realize (φ : PPFormula L α) {M : Type} [L.Structure M] (v : α → M) : Prop :=
  ∃ w : Fin φ.e → M, φ.Body v w

/-- The formula with no atom, true everywhere. -/
def top : PPFormula L α where
  e := 0
  atoms _ := []
  finite := by simp

theorem realize_top {M : Type} [L.Structure M] (v : α → M) : (top : PPFormula L α).Realize v :=
  ⟨Fin.elim0, fun _ _ h => absurd h List.not_mem_nil⟩

/-- Renaming the free variables. -/
def relabel {β : Type} (g : α → β) (φ : PPFormula L α) : PPFormula L β where
  e := φ.e
  atoms R := (φ.atoms R).map fun args j => Sum.map g id (args j)
  finite := φ.finite.subset fun R hR => by simpa using hR

theorem realize_relabel {β : Type} (g : α → β) (φ : PPFormula L α) {M : Type} [L.Structure M]
    (v : β → M) : (φ.relabel g).Realize v ↔ φ.Realize (v ∘ g) := by
  have key : ∀ {n : ℕ} (args : Fin n → α ⊕ Fin φ.e) (w : Fin φ.e → M),
      (fun j => Sum.elim v w (Sum.map g id (args j))) = fun j => Sum.elim (v ∘ g) w (args j) :=
    fun args w => funext fun j => by rcases args j with a | z <;> rfl
  refine exists_congr fun w => ⟨fun h n R args hargs => ?_, fun h n R args hargs => ?_⟩
  · exact (congrArg (RelMap R) (key args w)).mp (h R _ (List.mem_map_of_mem hargs))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hargs
    exact (congrArg (RelMap R) (key a w)).mpr (h R a ha)

end PPFormula

/-! ### Primitive-positive interpretations -/

/-- **`B'` pp-interprets `B`**: `d`-tuples of `B'` satisfying a pp formula are
mapped onto `B`, and each relation of `B` is the image of a pp-definable
relation on them. -/
structure PPInterpretation {L L' : Language.{0, 0}} (B : Type) [L.Structure B]
    (B' : Type) [L'.Structure B'] where
  /-- The dimension. -/
  d : ℕ
  /-- The tuples standing for elements of `B`. -/
  dom : PPFormula L' (Fin d)
  /-- For each relation of `B`, the formula defining it on tuples of tuples. -/
  rel : ∀ {n : ℕ}, L.Relations n → PPFormula L' (Fin n × Fin d)
  /-- The map onto `B`. -/
  map : {x : Fin d → B' // dom.Realize x} → B
  /-- It is onto. -/
  map_surjective : Function.Surjective map
  /-- Each relation of `B` is the image of the relation its formula defines. -/
  rel_iff : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → {x : Fin d → B' // dom.Realize x}),
    (rel R).Realize (fun p => (x p.1).val p.2) ↔ RelMap R fun j => map (x j)

/-- **pp-definability**: when, up to a bijection `B' ≃ B`, every relation of
`B` is defined in `B'` by a pp formula, `B'` pp-interprets `B` in dimension
one. -/
def PPInterpretation.ofDefinable {L L' : Language.{0, 0}} {B B' : Type} [L.Structure B]
    [L'.Structure B'] (e : B' ≃ B) (φ : ∀ {n : ℕ}, L.Relations n → PPFormula L' (Fin n))
    (hφ : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → B'), (φ R).Realize x ↔ RelMap R (e ∘ x)) :
    PPInterpretation (L := L) (L' := L') B B' where
  d := 1
  dom := PPFormula.top
  rel R := (φ R).relabel fun j => (j, 0)
  map x := e (x.val 0)
  map_surjective b := ⟨⟨fun _ => e.symm b, PPFormula.realize_top _⟩, by simp⟩
  rel_iff R x := by
    rw [PPFormula.realize_relabel]
    exact hφ R _

end DescriptiveComplexity
