/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Syntax
public import DescriptiveComplexity.SecondOrderNew
import Mathlib.Tactic.FinCases
import all DescriptiveComplexity.SecondOrderNew

/-!
# Writing the kernel of an `∃SO[new]` definition

The syntax every `∃SO[new]` membership proof starts with, for an arbitrary
base vocabulary `L` and a single existential block `B`: the vocabulary of the
kernel (`DescriptiveComplexity.NewKernel.kLang`), the structure it is read in
(`DescriptiveComplexity.NewKernel.kStr`), the atoms of the instance and of
the mark of the original elements, and the **guarded quantifiers**.

The extended universe `A ⊕ Fin m` has two sorts, the elements of the instance
and the invented values, and a kernel quantifies over one of them at a time:
`DescriptiveComplexity.NewKernel.exOldF` / `allOldF` range over the instance
and `exNewF` / `allNewF` over the invented values. Their realization lemmas
turn a quantifier of the logic into a quantifier of Lean over `A` or over
`Fin m`, which is what lets the realization of a whole kernel be one `simp`.

A variable is named by its distance from its binder
(`DescriptiveComplexity.NewKernel.vr0`, `vr1`…), each guarded quantifier
adding one `Unit` summand to the type of variables.

The atoms of the relation variables are not here: their arities are those of
the block at hand, so each membership proof states them, in two lines each.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace NewKernel

open FirstOrder

open Language Structure

/-- The vocabulary a kernel is written in. -/
abbrev kLang (L : Language.{0, 0}) (B : SOBlock) : Language := soLang (newLang L) [B]

variable {L : Language.{0, 0}} [L.IsRelational] {B : SOBlock}

/-- A relation symbol of the instance, in the kernel's vocabulary. -/
abbrev instSym (B : SOBlock) {n : ℕ} (R : L.Relations n) : (kLang L B).Relations n :=
  Sum.inl (Sum.inl R)

/-- The symbol marking the original elements. -/
abbrev oldSym (L : Language.{0, 0}) (B : SOBlock) : (kLang L B).Relations 1 :=
  Sum.inl (Sum.inr Language.oldSym)

/-! ### The extended universe -/

section Structures

variable {A : Type} [L.Structure A] {m : ℕ}

/-- The vocabulary of the instance, read on the extended universe. -/
noncomputable scoped instance extInst : L.Structure (A ⊕ Fin m) := extBase L A m

/-- The structure a kernel is read in: the extended structure together with
an assignment of the relation variables. -/
@[instance_reducible]
noncomputable def kStr (ρ : B.Assignment (A ⊕ Fin m)) : (kLang L B).Structure (A ⊕ Fin m) :=
  @sumStructure (newLang L) B.lang (A ⊕ Fin m) (extStructure L A m) (B.structure ρ)

theorem relMap_inl {k : ℕ} (R : L.Relations k) (y : Fin k → A) :
    RelMap (L := L) (M := A ⊕ Fin m) R (fun i => Sum.inl (y i)) ↔ RelMap R y := by
  constructor
  · rintro ⟨y', hy', h⟩
    have hyy : y = y' := funext fun i => Sum.inl_injective (hy' i)
    rw [hyy]
    exact h
  · exact fun h => ⟨y, fun _ => rfl, h⟩

@[simp]
theorem relMap_inl₁ (R : L.Relations 1) (a : A) :
    RelMap (L := L) (M := A ⊕ Fin m) R ![Sum.inl a] ↔ RelMap R ![a] := by
  have h : (![Sum.inl a] : Fin 1 → A ⊕ Fin m) = fun i => Sum.inl (![a] i) := by
    funext i; fin_cases i; rfl
  rw [h, relMap_inl]

@[simp]
theorem relMap_inl₂ (R : L.Relations 2) (a b : A) :
    RelMap (L := L) (M := A ⊕ Fin m) R ![Sum.inl a, Sum.inl b] ↔ RelMap R ![a, b] := by
  have h : (![Sum.inl a, Sum.inl b] : Fin 2 → A ⊕ Fin m) = fun i => Sum.inl (![a, b] i) := by
    funext i; fin_cases i <;> rfl
  rw [h, relMap_inl]

@[simp]
theorem relMap_inl₃ (R : L.Relations 3) (a b c : A) :
    RelMap (L := L) (M := A ⊕ Fin m) R ![Sum.inl a, Sum.inl b, Sum.inl c] ↔
      RelMap R ![a, b, c] := by
  have h : (![Sum.inl a, Sum.inl b, Sum.inl c] : Fin 3 → A ⊕ Fin m) =
      fun i => Sum.inl (![a, b, c] i) := by
    funext i; fin_cases i <;> rfl
  rw [h, relMap_inl]

variable {ρ : B.Assignment (A ⊕ Fin m)} {γ : Type}

/-! ### Atomic formulas -/

/-- An atom of a unary relation of the instance. -/
noncomputable def instF₁ (B : SOBlock) (R : L.Relations 1) (x : γ) : (kLang L B).Formula γ :=
  (instSym B R).formula₁ (Term.var x)

/-- An atom of a binary relation of the instance. -/
noncomputable def instF₂ (B : SOBlock) (R : L.Relations 2) (x y : γ) : (kLang L B).Formula γ :=
  (instSym B R).formula₂ (Term.var x) (Term.var y)

/-- An atom of a ternary relation of the instance. -/
noncomputable def instF₃ (B : SOBlock) (R : L.Relations 3) (x y z : γ) :
    (kLang L B).Formula γ :=
  (instSym B R).formula ![Term.var x, Term.var y, Term.var z]

/-- `x` is an original element. -/
noncomputable def oldF (L : Language.{0, 0}) (B : SOBlock) (x : γ) : (kLang L B).Formula γ :=
  (oldSym L B).formula₁ (Term.var x)

/-- Equality of two variables. -/
noncomputable def eqF (L : Language.{0, 0}) (B : SOBlock) (x y : γ) : (kLang L B).Formula γ :=
  (Term.var x).equal (Term.var y)

@[simp]
theorem realize_instF₁ (R : L.Relations 1) (x : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (instF₁ B R x) v ↔
      RelMap (L := L) R ![v x] := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  rw [instF₁, Formula.realize_rel₁]
  exact Iff.rfl

@[simp]
theorem realize_instF₂ (R : L.Relations 2) (x y : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (instF₂ B R x y) v ↔
      RelMap (L := L) R ![v x, v y] := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  rw [instF₂, Formula.realize_rel₂]
  exact Iff.rfl

@[simp]
theorem realize_instF₃ (R : L.Relations 3) (x y z : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (instF₃ B R x y z) v ↔
      RelMap (L := L) R ![v x, v y, v z] := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  rw [instF₃, realize_rel₃]
  exact Iff.rfl

@[simp]
theorem realize_oldF (x : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (oldF L B x) v ↔ IsOld (v x) := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  rw [oldF, Formula.realize_rel₁]
  exact Iff.rfl

@[simp]
theorem realize_eqF (x y : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (eqF L B x y) v ↔ v x = v y := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  rw [eqF, Formula.realize_equal]
  exact Iff.rfl

/-! ### Guarded quantifiers -/

/-- A variable of the enclosing scope, seen from inside one guarded
quantifier. -/
abbrev up {γ : Type} (x : γ) : γ ⊕ Unit := Sum.inl x

/-- The variable bound by the innermost guarded quantifier. -/
abbrev vr0 {γ : Type} : γ ⊕ Unit := Sum.inr ()

/-- The variable bound one quantifier out. -/
abbrev vr1 {γ : Type} : (γ ⊕ Unit) ⊕ Unit := up vr0

/-- The variable bound two quantifiers out. -/
abbrev vr2 {γ : Type} : ((γ ⊕ Unit) ⊕ Unit) ⊕ Unit := up vr1

/-- The variable bound three quantifiers out. -/
abbrev vr3 {γ : Type} : (((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit := up vr2

/-- The variable bound four quantifiers out. -/
abbrev vr4 {γ : Type} : ((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit := up vr3

/-- The variable bound five quantifiers out. -/
abbrev vr5 {γ : Type} : (((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit := up vr4

/-- The variable bound six quantifiers out. -/
abbrev vr6 {γ : Type} : ((((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit := up vr5

/-- The variable bound seven quantifiers out. -/
abbrev vr7 {γ : Type} :
    (((((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit :=
  up vr6

/-- The variable bound eight quantifiers out. -/
abbrev vr8 {γ : Type} :
    ((((((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit :=
  up vr7

/-- The variable bound nine quantifiers out. -/
abbrev vr9 {γ : Type} :
    (((((((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit :=
  up vr8

/-- The variable bound ten quantifiers out. -/
abbrev vr10 {γ : Type} :
    ((((((((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕
      Unit) ⊕ Unit :=
  up vr9

/-- The variable bound eleven quantifiers out. -/
abbrev vr11 {γ : Type} :
    (((((((((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕
      Unit) ⊕ Unit :=
  up vr10

/-- The variable bound twelve quantifiers out. -/
abbrev vr12 {γ : Type} :
    ((((((((((((γ ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕
      Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit :=
  up vr11

/-- `∃ x, old x ∧ φ`: a quantifier over the elements of the instance. -/
noncomputable def exOldF (φ : (kLang L B).Formula (γ ⊕ Unit)) : (kLang L B).Formula γ :=
  Formula.iExs Unit (oldF L B vr0 ⊓ φ)

/-- `∀ x, old x → φ`: a quantifier over the elements of the instance. -/
noncomputable def allOldF (φ : (kLang L B).Formula (γ ⊕ Unit)) : (kLang L B).Formula γ :=
  Formula.iAlls Unit (oldF L B vr0 ⟹ φ)

/-- `∃ d, ¬old d ∧ φ`: a quantifier over the invented values. -/
noncomputable def exNewF (φ : (kLang L B).Formula (γ ⊕ Unit)) : (kLang L B).Formula γ :=
  Formula.iExs Unit (∼(oldF L B vr0) ⊓ φ)

/-- `∀ d, ¬old d → φ`: a quantifier over the invented values. -/
noncomputable def allNewF (φ : (kLang L B).Formula (γ ⊕ Unit)) : (kLang L B).Formula γ :=
  Formula.iAlls Unit (∼(oldF L B vr0) ⟹ φ)

omit [L.IsRelational] [L.Structure A] in
theorem exists_inr_of_not_isOld {x : A ⊕ Fin m} (h : ¬IsOld x) : ∃ j : Fin m, x = Sum.inr j := by
  cases x with
  | inl a => exact absurd (isOld_inl a) h
  | inr j => exact ⟨j, rfl⟩

@[simp]
theorem realize_exOldF (φ : (kLang L B).Formula (γ ⊕ Unit)) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (exOldF φ) v ↔
      ∃ a : A, @Formula.Realize (kLang L B) _ (kStr ρ) (γ ⊕ Unit) φ
        (Sum.elim v fun _ => Sum.inl a) := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  simp only [exOldF, Formula.realize_iExs, Formula.realize_inf, realize_oldF, Sum.elim_inr]
  constructor
  · rintro ⟨i, hi, hφ⟩
    obtain ⟨a, ha⟩ := isOld_iff.mp hi
    have hie : i = fun _ => Sum.inl a := funext fun u => by cases u; exact ha
    subst hie
    exact ⟨a, hφ⟩
  · rintro ⟨a, hφ⟩
    exact ⟨fun _ => Sum.inl a, isOld_inl a, hφ⟩

@[simp]
theorem realize_allOldF (φ : (kLang L B).Formula (γ ⊕ Unit)) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (allOldF φ) v ↔
      ∀ a : A, @Formula.Realize (kLang L B) _ (kStr ρ) (γ ⊕ Unit) φ
        (Sum.elim v fun _ => Sum.inl a) := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  simp only [allOldF, Formula.realize_iAlls, Formula.realize_imp, realize_oldF, Sum.elim_inr]
  constructor
  · exact fun h a => h (fun _ => Sum.inl a) (isOld_inl a)
  · intro h i hi
    obtain ⟨a, ha⟩ := isOld_iff.mp hi
    have hie : i = fun _ => Sum.inl a := funext fun u => by cases u; exact ha
    rw [hie]
    exact h a

@[simp]
theorem realize_exNewF (φ : (kLang L B).Formula (γ ⊕ Unit)) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (exNewF φ) v ↔
      ∃ j : Fin m, @Formula.Realize (kLang L B) _ (kStr ρ) (γ ⊕ Unit) φ
        (Sum.elim v fun _ => Sum.inr j) := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  simp only [exNewF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_not,
    realize_oldF, Sum.elim_inr]
  constructor
  · rintro ⟨i, hi, hφ⟩
    obtain ⟨j, hj⟩ := exists_inr_of_not_isOld hi
    have hie : i = fun _ => Sum.inr j := funext fun u => by cases u; exact hj
    subst hie
    exact ⟨j, hφ⟩
  · rintro ⟨j, hφ⟩
    exact ⟨fun _ => Sum.inr j, not_isOld_inr j, hφ⟩

@[simp]
theorem realize_allNewF (φ : (kLang L B).Formula (γ ⊕ Unit)) (v : γ → A ⊕ Fin m) :
    @Formula.Realize (kLang L B) _ (kStr ρ) γ (allNewF φ) v ↔
      ∀ j : Fin m, @Formula.Realize (kLang L B) _ (kStr ρ) (γ ⊕ Unit) φ
        (Sum.elim v fun _ => Sum.inr j) := by
  let : (kLang L B).Structure (A ⊕ Fin m) := kStr ρ
  simp only [allNewF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
    realize_oldF, Sum.elim_inr]
  constructor
  · exact fun h j => h (fun _ => Sum.inr j) (not_isOld_inr j)
  · intro h i hi
    obtain ⟨j, hj⟩ := exists_inr_of_not_isOld hi
    have hie : i = fun _ => Sum.inr j := funext fun u => by cases u; exact hj
    rw [hie]
    exact h j

end Structures

end NewKernel

end DescriptiveComplexity
