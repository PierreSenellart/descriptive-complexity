/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Polymorphisms, and the pp-definitions they give

An operation `f : (ι → B) → B` **preserves** a relation when applying it
coordinatewise to tuples of the relation gives a tuple of the relation
(`DescriptiveComplexity.Preserves`); it is a **polymorphism** of a template
when it preserves all its relations (`DescriptiveComplexity.IsPolymorphism`).
Projections are polymorphisms, and polymorphisms compose
(`DescriptiveComplexity.IsPolymorphism.comp`): they form a clone.

`DescriptiveComplexity.exists_ppFormula_of_preserves` is the half of the
Galois connection between polymorphisms and pp-definability that hardness
proofs use ([Geiger 1968][geiger1968closed]): a relation `R` that every polymorphism
of a finite template `B` preserves is pp-definable in `B`. The pp formula is
the *indicator instance* of `R`: one variable per function from the tuples of
`R` to `B`, and every constraint of `B` that holds coordinatewise. Its
solutions are the polymorphisms of `B` with as many arguments as `R` has
tuples, and the free variables are the columns of `R`, on which such a
polymorphism takes a tuple of `R`; the projections show every tuple of `R`
is reached. Since pp formulas have no equality atoms here, two columns of `R`
must not coincide, i.e., no two coordinates of `R` are equal in every tuple.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

section Polymorphism

variable {L : Language.{0, 0}} {B : Type} [L.Structure B]

/-- The operation `f` **preserves** the relation `R`: applied coordinatewise
to tuples of `R`, it gives a tuple of `R`. -/
def Preserves {ι α : Type} (f : (ι → B) → B) (R : (α → B) → Prop) : Prop :=
  ∀ rows : ι → α → B, (∀ i, R (rows i)) → R fun j => f fun i => rows i j

variable (B) in
/-- The operation `f` is a **polymorphism** of the template `B`: it preserves
every relation of `B`. -/
def IsPolymorphism {ι : Type} (f : (ι → B) → B) : Prop :=
  ∀ (n : ℕ) (R : L.Relations n), Preserves f (RelMap R)

/-- Projections are polymorphisms. -/
theorem isPolymorphism_proj {ι : Type} (i : ι) :
    IsPolymorphism (L := L) B fun x : ι → B => x i :=
  fun _ _ _ h => h i

/-- Polymorphisms compose. -/
theorem IsPolymorphism.comp {ι κ : Type} {f : (κ → B) → B} (hf : IsPolymorphism (L := L) B f)
    {g : κ → (ι → B) → B} (hg : ∀ k, IsPolymorphism (L := L) B (g k)) :
    IsPolymorphism (L := L) B fun x => f fun k => g k x :=
  fun n R rows hrows => hf n R (fun k j => g k fun i => rows i j) fun k => hg k n R rows hrows

/-- Renaming and identifying arguments keeps a polymorphism. -/
theorem IsPolymorphism.minor {ι κ : Type} {f : (κ → B) → B} (hf : IsPolymorphism (L := L) B f)
    (p : κ → ι) : IsPolymorphism (L := L) B fun x : ι → B => f (x ∘ p) :=
  hf.comp fun k => isPolymorphism_proj (p k)

end Polymorphism

/-! ### The indicator instance of a relation -/

namespace Indicator

variable {L : Language.{0, 0}} {B : Type} [L.Structure B] [Finite B] {α : Type} [Finite α]
  (R : (α → B) → Prop)

/-- The tuples of `R`, indexing the arguments of the polymorphisms. -/
abbrev Row := {t : α → B // R t}

/-- The column of a coordinate. -/
def col (j : α) : Row R → B := fun t => t.val j

/-- The variables of the indicator instance that are not columns, quantified. -/
abbrev Ex := {v : Row R → B // v ∉ Set.range (col R)}

instance : Finite (Row R → B) := Pi.finite

open Classical in
/-- A variable of the indicator instance, as a free variable when it is a
column, as a quantified one otherwise. -/
noncomputable def var (v : Row R → B) : α ⊕ Fin (Nat.card (Ex R)) :=
  if h : v ∈ Set.range (col R) then Sum.inl h.choose
  else Sum.inr (Finite.equivFin (Ex R) ⟨v, h⟩)

theorem var_col (hcol : Function.Injective (col R)) (j : α) : var R (col R j) = Sum.inl j := by
  have h : col R j ∈ Set.range (col R) := ⟨j, rfl⟩
  simp only [var, h, ↓reduceDIte]
  exact congrArg Sum.inl (hcol h.choose_spec)

open Classical in
/-- **The indicator instance of `R`**, a pp formula: every constraint of `B`
holding coordinatewise among the functions from the tuples of `R` to `B`. -/
noncomputable def formula [Finite (Σ n, L.Relations n)] : PPFormula L α where
  e := Nat.card (Ex R)
  atoms {n} S := (Set.toFinite {a : Fin n → Row R → B | ∀ t, RelMap S fun j => a j t}).toFinset
    |>.toList.map fun a j => var R (a j)
  finite := Set.toFinite _

theorem mem_atoms [Finite (Σ n, L.Relations n)] {n : ℕ} (S : L.Relations n)
    (args : Fin n → α ⊕ Fin (Nat.card (Ex R))) :
    args ∈ (formula (L := L) R).atoms S ↔
      ∃ a : Fin n → Row R → B, (∀ t, RelMap S fun j => a j t) ∧ (fun j => var R (a j)) = args := by
  change args ∈ List.map _ _ ↔ _
  rw [List.mem_map]
  simp only [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The value of a variable of the indicator instance at the projection on a
tuple `t`. -/
theorem elim_var_proj (t : Row R) (v : Row R → B) :
    Sum.elim t.val (fun z => ((Finite.equivFin (Ex R)).symm z).val t) (var R v) = v t := by
  classical
  by_cases h : v ∈ Set.range (col R)
  · simp only [var, h, ↓reduceDIte, Sum.elim_inl]
    exact congrFun h.choose_spec t
  · simp only [var, h, ↓reduceDIte, Sum.elim_inr, Equiv.symm_apply_apply]

end Indicator

open Indicator in
/-- **A relation preserved by the polymorphisms of a finite template is
pp-definable in it**, provided no two of its coordinates agree on every tuple
(pp formulas have no equality atoms). Only the polymorphisms with one argument
per tuple of the relation are needed. -/
theorem exists_ppFormula_of_preserves {L : Language.{0, 0}} [Finite (Σ n, L.Relations n)]
    {B : Type} [L.Structure B] [Finite B] {α : Type} [Finite α] (R : (α → B) → Prop)
    (hcol : ∀ j j' : α, (∀ t, R t → t j = t j') → j = j')
    (hpol : ∀ f : ({t : α → B // R t} → B) → B, IsPolymorphism (L := L) B f → Preserves f R) :
    ∃ φ : PPFormula L α, ∀ x, φ.Realize x ↔ R x := by
  have hinj : Function.Injective (col R) := fun j j' h =>
    hcol j j' fun t ht => congrFun h ⟨t, ht⟩
  refine ⟨formula (L := L) R, fun x => ⟨fun ⟨w, hw⟩ => ?_, fun hx => ?_⟩⟩
  · let f : (Row R → B) → B := fun v => Sum.elim x w (var R v)
    have hf : IsPolymorphism (L := L) B f := fun _ S rows hrows =>
      hw S _ ((mem_atoms R S _).mpr ⟨fun j t => rows t j, hrows, rfl⟩)
    have := hpol f hf (fun t => t.val) fun t => t.property
    convert this using 1
    funext j
    change x j = Sum.elim x w (var R (col R j))
    rw [var_col R hinj]
    rfl
  · refine ⟨fun z => ((Finite.equivFin (Ex R)).symm z).val ⟨x, hx⟩, fun S args hargs => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (mem_atoms R S args).mp hargs
    convert ha ⟨x, hx⟩ using 1
    funext j
    exact elim_var_proj R ⟨x, hx⟩ (a j)

end DescriptiveComplexity
