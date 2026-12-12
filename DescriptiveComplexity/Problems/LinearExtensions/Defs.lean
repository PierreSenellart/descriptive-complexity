/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
public import DescriptiveComplexity.Problems.Hamilton.Defs
public import DescriptiveComplexity.Counting.Class
import all DescriptiveComplexity.Counting.SharpP
import Mathlib.Tactic.FinCases

/-!
# Counting linear extensions

A **linear extension** of a binary relation `R` is a strict linear order of
the universe that contains `R`. When `R` is a partial order these are its
linear extensions in the usual sense; when `R` has a cycle there is none, so
no promise on the input is needed.

* `DescriptiveComplexity.SharpLinearExtensions` is the number of linear
  extensions of the arc relation of a digraph, the problem
  [Brightwell and Winkler 1991][brightwell1991counting] proved `#P`-complete.
* `DescriptiveComplexity.SharpHeightTwoLinearExtensions` is the same number
  for the relations of **height two**, those with no two consecutive arcs, and
  `0` for the others.

Both are in `#P` (`DescriptiveComplexity.sharpLinearExtensions_mem_sharpP`,
`DescriptiveComplexity.sharpHeightTwoLinearExtensions_mem_sharpP`): the order
is a guessed binary relation, checked first-order.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

section LinExt

variable {A : Type}

/-- **`F` is a linear extension of the relation `R`**: a strict linear order
containing `R`. -/
def IsLinExt (R F : A → A → Prop) : Prop :=
  (∀ x, ¬F x x) ∧ (∀ x y z, F x y → F y z → F x z) ∧ (∀ x y, F x y ∨ F y x ∨ x = y) ∧
    ∀ x y, R x y → F x y

/-- A relation has **height two** when no two of its arcs are consecutive. -/
def HeightTwo (R : A → A → Prop) : Prop :=
  ∀ x y z, R x y → ¬R y z

end LinExt

/-! ### The kernels -/

section Kernel

open SOBlock

/-- The existential block of the `Σ₁` definition: the linear order, guessed as
a binary relation. -/
fo_block linExtGuessBlock over Language.digraph dg into linExtSOLang with lx where
  /-- The guessed order: `lt x y` when `x` comes before `y`. -/
  lt : 2

/-- The guessed order, as an atom. -/
def lxLtF {α : Type} (x y : α) : linExtSOLang.Formula α :=
  fo%[x, y] lxLtSym(x, y)

/-- The first-order kernel: the guessed relation is irreflexive, transitive
and total, and contains the arcs. -/
noncomputable def linExtKernel : linExtSOLang.Sentence :=
  (fo% ∀ x, ¬ lxLtF⟨x, x⟩) ⊓ ((fo% ∀ x y z, lxLtF⟨x, y⟩ ∧ lxLtF⟨y, z⟩ → lxLtF⟨x, z⟩) ⊓
    ((fo% ∀ x y, lxLtF⟨x, y⟩ ∨ lxLtF⟨y, x⟩ ∨ x ≐ y) ⊓
      (fo% ∀ x y, lxArcSym(x, y) → lxLtF⟨x, y⟩)))

/-- The kernel for the relations of height two: no two arcs are consecutive,
and the guessed relation is a linear extension. -/
noncomputable def heightTwoLinExtKernel : linExtSOLang.Sentence :=
  (fo% ∀ x y z, lxArcSym(x, y) → ¬ lxArcSym(y, z)) ⊓ linExtKernel

variable {A : Type} [Language.digraph.Structure A]

/-- Realization of the kernel under an assignment of the guessed order. -/
private theorem realize_linExtKernel (ρ : linExtGuessBlock.Assignment A) :
    (@Sentence.Realize linExtSOLang A
        (@sumStructure _ _ A _ (linExtGuessBlock.structure ρ)) linExtKernel) ↔
      IsLinExt (fun x y : A => DGArc x y) fun x y : A => ρ .lt ![x, y] := by
  let := linExtGuessBlock.structure ρ
  have hsub : ∀ w : Fin 2 → A, RelMap (L := linExtSOLang) (M := A) lxLtSym w ↔ ρ .lt w :=
    fun _ => Iff.rfl
  rw [linExtKernel]
  simp only [lxLtF, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_equal,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, hsub, Language.relMap_sumInl]
  simp only [IsLinExt, DGArc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun x => h1 fun _ => x, fun x y z hxy hyz => h2 ![x, y, z] ⟨hxy, hyz⟩,
      fun x y => h3 ![x, y], fun x y => h4 ![x, y]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i => h1 (i 0), fun i hi => h2 (i 0) (i 1) (i 2) hi.1 hi.2,
      fun i => h3 (i 0) (i 1), fun i => h4 (i 0) (i 1)⟩

/-- Realization of the kernel for the relations of height two. -/
private theorem realize_heightTwoLinExtKernel (ρ : linExtGuessBlock.Assignment A) :
    (@Sentence.Realize linExtSOLang A
        (@sumStructure _ _ A _ (linExtGuessBlock.structure ρ)) heightTwoLinExtKernel) ↔
      HeightTwo (fun x y : A => DGArc x y) ∧
        IsLinExt (fun x y : A => DGArc x y) fun x y : A => ρ .lt ![x, y] := by
  have h := realize_linExtKernel ρ
  let := linExtGuessBlock.structure ρ
  rw [heightTwoLinExtKernel, Sentence.Realize, Formula.realize_inf]
  refine and_congr ?_ h
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Language.relMap_sumInl]
  simp only [HeightTwo, DGArc]
  exact ⟨fun h x y z => h ![x, y, z], fun h i => h (i 0) (i 1) (i 2)⟩

/-- A binary relation, as an assignment of the block guessing the order. -/
def linExtAssignEquiv (A : Type) : linExtGuessBlock.Assignment A ≃ (A → A → Prop) where
  toFun ρ := fun x y => ρ .lt ![x, y]
  invFun F := fun i => match i with
    | .lt => fun w : Fin 2 → A => F (w 0) (w 1)
  left_inv ρ := by
    funext i
    cases i
    refine funext fun (w : Fin 2 → A) => ?_
    exact congrArg (ρ .lt) (funext fun k => by fin_cases k <;> rfl)
  right_inv _ := rfl

/-- The number of linear extensions is the number of witnesses of the kernel. -/
theorem card_isLinExt_eq_witnessCount (A : Type) [Language.digraph.Structure A] :
    Nat.card {F : A → A → Prop // IsLinExt (fun x y : A => DGArc x y) F} =
      witnessCount linExtGuessBlock linExtKernel A :=
  Nat.card_congr (Equiv.subtypeEquiv (linExtAssignEquiv A) fun F => by
    rw [realize_linExtKernel]
    rfl).symm

/-- The number of linear extensions of a relation of height two, and `0` for
the others, is the number of witnesses of the kernel. -/
theorem card_heightTwo_isLinExt_eq_witnessCount (A : Type) [Language.digraph.Structure A] :
    Nat.card {F : A → A → Prop //
        HeightTwo (fun x y : A => DGArc x y) ∧ IsLinExt (fun x y : A => DGArc x y) F} =
      witnessCount linExtGuessBlock heightTwoLinExtKernel A :=
  Nat.card_congr (Equiv.subtypeEquiv (linExtAssignEquiv A) fun F => by
    rw [realize_heightTwoLinExtKernel]
    rfl).symm

end Kernel

/-! ### The problems -/

/-- **Counting linear extensions**: the number of strict linear orders of the
universe containing the arcs of a digraph. -/
noncomputable def SharpLinearExtensions : CountingProblem Language.digraph where
  Count := fun A inst =>
    Nat.card {F : A → A → Prop // IsLinExt (fun x y : A => @DGArc A inst x y) F}
  iso_invariant := fun {A B} _ _ e => by
    rw [card_isLinExt_eq_witnessCount A, card_isLinExt_eq_witnessCount B]
    exact witnessCount_iso linExtGuessBlock linExtKernel e

/-- **Counting linear extensions in height two**: the number of linear
extensions of a digraph with no two consecutive arcs, and `0` for the other
digraphs. -/
noncomputable def SharpHeightTwoLinearExtensions : CountingProblem Language.digraph where
  Count := fun A inst =>
    Nat.card {F : A → A → Prop // HeightTwo (fun x y : A => @DGArc A inst x y) ∧
      IsLinExt (fun x y : A => @DGArc A inst x y) F}
  iso_invariant := fun {A B} _ _ e => by
    rw [card_heightTwo_isLinExt_eq_witnessCount A, card_heightTwo_isLinExt_eq_witnessCount B]
    exact witnessCount_iso linExtGuessBlock heightTwoLinExtKernel e

/-- **Counting linear extensions is in `#P`.** -/
theorem sharpLinearExtensions_mem_sharpP : SharpLinearExtensions ∈ SharpP :=
  sharpPDefinable_congr (fun A _ _ => (card_isLinExt_eq_witnessCount A).symm)
    (sharpPDefinable_ofKernel linExtGuessBlock linExtKernel)

/-- **Counting linear extensions in height two is in `#P`.** -/
theorem sharpHeightTwoLinearExtensions_mem_sharpP :
    SharpHeightTwoLinearExtensions ∈ SharpP :=
  sharpPDefinable_congr (fun A _ _ => (card_heightTwo_isLinExt_eq_witnessCount A).symm)
    (sharpPDefinable_ofKernel linExtGuessBlock heightTwoLinExtKernel)

end DescriptiveComplexity
