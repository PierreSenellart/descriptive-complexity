/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
import Mathlib.Tactic.FinCases
public import DescriptiveComplexity.Problems.CliqueFamily.CountingBipartite
import all DescriptiveComplexity.Counting.SharpP

/-!
# #Matchings: counting the matchings of a bipartite graph

A **matching** of a bipartite graph (`FirstOrder.Language.bipGraph`) is a set
of edges, each from a left vertex to a right vertex, no two of which share an
end (`DescriptiveComplexity.IsBipMatching`).
`DescriptiveComplexity.SharpBipMatchings` is the number of matchings, of any
size. It is in `#P` (`DescriptiveComplexity.sharpBipMatchings_mem_sharpP`):
the matching is a guessed binary relation, checked first-order.

Counting the *perfect* matchings is counting the cycle covers of a digraph
(`DescriptiveComplexity.SharpCycleCover`), the permanent. That counting all
the matchings is as hard is due to
[Valiant 1979][valiant1979enumeration]; its proof here, by interpolation, is
in `DescriptiveComplexity.Problems.Matchings.FromCycleCover`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-- **`M` is a matching**: every pair of `M` is an edge from a left vertex to
a right vertex, and no two pairs share an end. -/
def IsBipMatching {V : Type} (left : V → Prop) (edge : V → V → Prop) (M : V → V → Prop) :
    Prop :=
  (∀ x y, M x y → left x ∧ ¬left y ∧ edge x y) ∧ (∀ x y z, M x y → M x z → y = z) ∧
    ∀ x y z, M x z → M y z → x = y

/-- **Matchings transport along a bijection** respecting the sides and the
edges. -/
theorem card_isBipMatching_congr {V V' : Type} {left : V → Prop} {edge : V → V → Prop}
    {left' : V' → Prop} {edge' : V' → V' → Prop} (E : V ≃ V')
    (hl : ∀ x, left x ↔ left' (E x)) (he : ∀ x y, edge x y ↔ edge' (E x) (E y)) :
    Nat.card {M : V → V → Prop // IsBipMatching left edge M} =
      Nat.card {M : V' → V' → Prop // IsBipMatching left' edge' M} := by
  refine Nat.card_congr
    { toFun := fun M => ⟨fun a b => M.val (E.symm a) (E.symm b), ?_⟩
      invFun := fun M => ⟨fun a b => M.val (E a) (E b), ?_⟩
      left_inv := fun M => Subtype.ext (by simp)
      right_inv := fun M => Subtype.ext (by simp) }
  · obtain ⟨h1, h2, h3⟩ := M.property
    refine ⟨fun x y h => ?_, fun x y z hy hz => E.symm.injective (h2 _ _ _ hy hz),
      fun x y z hx hy => E.symm.injective (h3 _ _ _ hx hy)⟩
    obtain ⟨a, b, c⟩ := h1 _ _ h
    rw [hl, E.apply_symm_apply] at a
    rw [hl, E.apply_symm_apply] at b
    rw [he, E.apply_symm_apply, E.apply_symm_apply] at c
    exact ⟨a, b, c⟩
  · obtain ⟨h1, h2, h3⟩ := M.property
    refine ⟨fun x y h => ?_, fun x y z hy hz => E.injective (h2 _ _ _ hy hz),
      fun x y z hx hy => E.injective (h3 _ _ _ hx hy)⟩
    obtain ⟨a, b, c⟩ := h1 _ _ h
    exact ⟨(hl x).mpr a, fun h' => b ((hl y).mp h'), (he x y).mpr c⟩

/-! ### The kernel -/

section Kernel

open SOBlock

/-- The existential block of the `Σ₁` definition: the matching, guessed as a
binary relation. -/
fo_block matchGuessBlock over Language.bipGraph bg into matchSOLang with mt where
  /-- The guessed matching: `mat x y` when the matching uses the edge from
  `x` to `y`. -/
  mat : 2

/-- The guessed matching, as an atom. -/
def bipMatF {α : Type} (x y : α) : matchSOLang.Formula α :=
  fo%[x, y] mtMatSym(x, y)

/-- The first-order kernel: the guessed relation is made of edges from the
left to the right, and no two of its pairs share an end. -/
noncomputable def matchingKernel : matchSOLang.Sentence :=
  (fo% ∀ x y, bipMatF⟨x, y⟩ → mtLeftSym(x) ∧ ¬ mtLeftSym(y) ∧ mtEdgeSym(x, y)) ⊓
    ((fo% ∀ x y z, bipMatF⟨x, y⟩ ∧ bipMatF⟨x, z⟩ → y ≐ z) ⊓
      (fo% ∀ x y z, bipMatF⟨x, z⟩ ∧ bipMatF⟨y, z⟩ → x ≐ y))

variable {A : Type} [Language.bipGraph.Structure A]

/-- Realization of the kernel under an assignment of the guessed matching. -/
private theorem realize_matchingKernel (ρ : matchGuessBlock.Assignment A) :
    (@Sentence.Realize matchSOLang A
        (@sumStructure _ _ A _ (matchGuessBlock.structure ρ)) matchingKernel) ↔
      IsBipMatching (fun x : A => BGLeft x) (fun x y : A => BGEdge x y)
        fun x y : A => ρ .mat ![x, y] := by
  let := matchGuessBlock.structure ρ
  have hsub : ∀ w : Fin 2 → A, RelMap (L := matchSOLang) (M := A) mtMatSym w ↔ ρ .mat w :=
    fun _ => Iff.rfl
  have hl : ∀ w : Fin 1 → A, RelMap (L := matchSOLang) (M := A) mtLeftSym w ↔ BGLeft (w 0) :=
    fun w => iff_of_eq (congrArg (RelMap bgLeft)
      (funext fun j => by fin_cases j; rfl))
  rw [matchingKernel]
  simp only [bipMatF, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_equal, Formula.realize_rel₂, Formula.realize_rel₁,
    Formula.realize_not, Term.realize_var, Sum.elim_inr, hsub,
    Language.relMap_sumInl, hl]
  simp only [IsBipMatching, BGEdge]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x y h => h1 ![x, y] h, fun x y z hy hz => h2 ![x, y, z] ⟨hy, hz⟩,
      fun x y z hx hy => h3 ![x, y, z] ⟨hx, hy⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i h => h1 (i 0) (i 1) h, fun i h => h2 (i 0) (i 1) (i 2) h.1 h.2,
      fun i h => h3 (i 0) (i 1) (i 2) h.1 h.2⟩

/-- A binary relation, as an assignment of the block guessing the matching. -/
def matchAssignEquiv (A : Type) : matchGuessBlock.Assignment A ≃ (A → A → Prop) where
  toFun ρ := fun x y => ρ .mat ![x, y]
  invFun F := fun i => match i with
    | .mat => fun w : Fin 2 → A => F (w 0) (w 1)
  left_inv ρ := by
    funext i
    cases i
    refine funext fun (w : Fin 2 → A) => ?_
    exact congrArg (ρ .mat) (funext fun k => by fin_cases k <;> rfl)
  right_inv _ := rfl

/-- The number of matchings is the number of witnesses of the kernel. -/
theorem card_isBipMatching_eq_witnessCount (A : Type) [Language.bipGraph.Structure A] :
    Nat.card {M : A → A → Prop //
        IsBipMatching (fun x : A => BGLeft x) (fun x y : A => BGEdge x y) M} =
      witnessCount matchGuessBlock matchingKernel A :=
  Nat.card_congr (Equiv.subtypeEquiv (matchAssignEquiv A) fun M => by
    rw [realize_matchingKernel]
    rfl).symm

end Kernel

/-! ### The problem -/

/-- **#Matchings**: the number of matchings of a bipartite graph. -/
noncomputable def SharpBipMatchings : CountingProblem Language.bipGraph where
  Count := fun A inst =>
    Nat.card {M : A → A → Prop //
      IsBipMatching (fun x : A => @BGLeft A inst x) (fun x y : A => @BGEdge A inst x y) M}
  iso_invariant := fun {A B} _ _ e => by
    rw [card_isBipMatching_eq_witnessCount A, card_isBipMatching_eq_witnessCount B]
    exact witnessCount_iso matchGuessBlock matchingKernel e

theorem sharpBipMatchings_apply (A : Type) [Language.bipGraph.Structure A] :
    SharpBipMatchings A = Nat.card {M : A → A → Prop //
      IsBipMatching (fun x : A => BGLeft x) (fun x y : A => BGEdge x y) M} :=
  rfl

/-- **#Matchings is in `#P`.** -/
theorem sharpBipMatchings_mem_sharpP : SharpBipMatchings ∈ SharpP :=
  sharpPDefinable_congr (fun A _ _ => (card_isBipMatching_eq_witnessCount A).symm)
    (sharpPDefinable_ofKernel matchGuessBlock matchingKernel)

end DescriptiveComplexity
