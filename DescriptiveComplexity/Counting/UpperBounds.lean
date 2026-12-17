/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.DecisionClasses
public import DescriptiveComplexity.Problems.MarkCount
public import DescriptiveComplexity.Exponential.Gate
import all DescriptiveComplexity.Counting.KernelPair
import all DescriptiveComplexity.Exponential.Copies
import all DescriptiveComplexity.Exponential.Expansion

/-!
# The decision classes defined by counting are inside PSPACE

`PP ⊆ PSPACE`, `C₌P ⊆ PSPACE`, `⊕P ⊆ PSPACE`, and `Mod_k P ⊆ PSPACE`
(`DescriptiveComplexity.PP_subset_PSPACE`,
`DescriptiveComplexity.CeqP_subset_PSPACE`,
`DescriptiveComplexity.parityP_subset_PSPACE`,
`DescriptiveComplexity.modP_subset_PSPACE`), by one argument for the four.

## Witnesses are the marked points of an expansion

A problem of `DescriptiveComplexity.countClass S R` holds when `R` relates the
numbers of witnesses of two kernels. The witnesses of a kernel are assignments
of its block, and assignments of a block are the points of an exponential
expansion. So `DescriptiveComplexity.countExp` takes as points the assignments
of the two blocks together, and marks a point the first way when the first
kernel holds of its first half and its second half is empty, the second way
symmetrically. The points marked each way are then, bijectively, the witnesses
of each kernel (`DescriptiveComplexity.ncard_fstMarked_countExp`,
`DescriptiveComplexity.ncard_sndMarked_countExp`), and the problem is
`DescriptiveComplexity.markCount R` read over the expansion
(`DescriptiveComplexity.CountDefinable.expDefinable`).

Hence a class defined by counting sits one exponential above whatever class
compares two marked subsets the same way
(`DescriptiveComplexity.countClass_subset_exp`). For the four classes that
comparison is in LOGSPACE (`DescriptiveComplexity.Problems.MarkCount`), and
nondeterministic logarithmic space over an expansion is inside PSPACE
(`DescriptiveComplexity.NL_exp_subset_PSPACE`).

The side condition `S` of a class plays no role: the bound holds of the problems
defined by `R` alone.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### The expansion whose marked points are the witnesses -/

section Expansion

variable {L : Language.{0, 0}}
variable (B : SOBlock) (φ : ((L.sum Language.order).sum B.lang).Sentence)
variable (B' : SOBlock) (φ' : ((L.sum Language.order).sum B'.lang).Sentence)

/-- **The expansion whose marked points are the witnesses of two kernels**:
a point is an assignment of the two blocks together, it is marked the first
way when the first kernel holds of its first half and its second half is
empty, and the second way symmetrically. -/
noncomputable def countExp : ExpExpansion L where
  Tag := Unit
  B := SOBlock.cons B B'
  E := Language.twoMarks
  dom _ := ⊤
  relSentence {n} r _ :=
    match n, r with
    | _, .fst => ((SOBlock.cons B B').oneLHom (L.sum Language.order)).onSentence
        (liftFst B B' φ ⊓ liftSnd B B' (emptyBlockS B'))
    | _, .snd => ((SOBlock.cons B B').oneLHom (L.sum Language.order)).onSentence
        (liftSnd B B' φ' ⊓ liftFst B B' (emptyBlockS B))
  dom_nonempty := by
    intro A _ _ _ _
    refine ⟨(), (SOBlock.cons B B').emptyAssign A, ?_⟩
    let := (SOBlock.cons B B').structure₁ (L := L.sum Language.order)
      ((SOBlock.cons B B').emptyAssign A)
    exact Formula.realize_top.mpr trivial

variable (A : Type) [L.Structure A] [LinearOrder A]

/-- The expanded structure of `DescriptiveComplexity.countExp`, at the
vocabulary of two markings. -/
noncomputable instance countExpStructure :
    Language.twoMarks.Structure ((countExp B φ B' φ').Map A) :=
  (countExp B φ B' φ').mapStructure A

variable {A}

private theorem domHolds_countExp (p : (countExp B φ B' φ').Point A) :
    ExpExpansion.DomHolds p := by
  let := (countExp B φ B' φ').B.structure₁ (L := L.sum Language.order) p.2
  exact Formula.realize_top.mpr trivial

/-- The first kernel holds of the first half, and the second half is empty. -/
private theorem realize_fstKernel (σ : (SOBlock.cons B B').Assignment A) :
    @Sentence.Realize _ A ((SOBlock.cons B B').structure₁ (L := L.sum Language.order) σ)
        (liftFst B B' φ ⊓ liftSnd B B' (emptyBlockS B')) ↔
      @Sentence.Realize _ A
          (B.structure₁ (L := L.sum Language.order) fun i => σ (Sum.inl i)) φ ∧
        ∀ (j : B'.ι) (t : Fin (B'.arity j) → A), ¬σ (Sum.inr j) t := by
  obtain ⟨⟨ρ, μ⟩, rfl⟩ := (SOBlock.consAssignEquiv B B' A).symm.surjective σ
  let := (SOBlock.cons B B').structure₁ (L := L.sum Language.order) (consAssign ρ μ)
  exact Formula.realize_inf.trans (and_congr (realize_liftFst B B' φ ρ μ)
    ((realize_liftSnd B B' _ ρ μ).trans (realize_emptyBlockS B' μ)))

/-- The second kernel holds of the second half, and the first half is empty. -/
private theorem realize_sndKernel (σ : (SOBlock.cons B B').Assignment A) :
    @Sentence.Realize _ A ((SOBlock.cons B B').structure₁ (L := L.sum Language.order) σ)
        (liftSnd B B' φ' ⊓ liftFst B B' (emptyBlockS B)) ↔
      @Sentence.Realize _ A
          (B'.structure₁ (L := L.sum Language.order) fun j => σ (Sum.inr j)) φ' ∧
        ∀ (i : B.ι) (t : Fin (B.arity i) → A), ¬σ (Sum.inl i) t := by
  obtain ⟨⟨ρ, μ⟩, rfl⟩ := (SOBlock.consAssignEquiv B B' A).symm.surjective σ
  let := (SOBlock.cons B B').structure₁ (L := L.sum Language.order) (consAssign ρ μ)
  exact Formula.realize_inf.trans (and_congr (realize_liftSnd B B' φ' ρ μ)
    ((realize_liftFst B B' _ ρ μ).trans (realize_emptyBlockS B ρ)))

private theorem mem_fstMarked_countExp (x : (countExp B φ B' φ').Map A) :
    x ∈ FstMarked ((countExp B φ B' φ').Map A) ↔
      @Sentence.Realize _ A
          (B.structure₁ (L := L.sum Language.order) fun i => x.val.2 (Sum.inl i)) φ ∧
        ∀ (j : B'.ι) (t : Fin (B'.arity j) → A), ¬x.val.2 (Sum.inr j) t :=
  (SOBlock.realize_oneLHom (L := L.sum Language.order) (SOBlock.cons B B')
    (fun i => ((![x] : Fin 1 → (countExp B φ B' φ').Map A) i).val.2) _).trans
    (realize_fstKernel B φ B' x.val.2)

private theorem mem_sndMarked_countExp (x : (countExp B φ B' φ').Map A) :
    x ∈ SndMarked ((countExp B φ B' φ').Map A) ↔
      @Sentence.Realize _ A
          (B'.structure₁ (L := L.sum Language.order) fun j => x.val.2 (Sum.inr j)) φ' ∧
        ∀ (i : B.ι) (t : Fin (B.arity i) → A), ¬x.val.2 (Sum.inl i) t :=
  (SOBlock.realize_oneLHom (L := L.sum Language.order) (SOBlock.cons B B')
    (fun i => ((![x] : Fin 1 → (countExp B φ B' φ').Map A) i).val.2) _).trans
    (realize_sndKernel B B' φ' x.val.2)

/-- The points marked the first way are the witnesses of the first kernel. -/
private noncomputable def fstMarkedEquiv :
    FstMarked ((countExp B φ B' φ').Map A) ≃ Witness (L := L.sum Language.order) B φ A where
  toFun x := ⟨fun i => x.val.val.2 (Sum.inl i),
    ((mem_fstMarked_countExp B φ B' φ' x.val).mp x.property).1⟩
  invFun w := ⟨⟨((), consAssign w.val (B'.emptyAssign A)), domHolds_countExp B φ B' φ' _⟩,
    (mem_fstMarked_countExp B φ B' φ' _).mpr ⟨w.property, fun _ _ h => h⟩⟩
  left_inv x := by
    refine Subtype.ext (ExpExpansion.map_ext rfl (funext fun idx => ?_))
    rcases idx with i | j
    · rfl
    · exact funext fun t => propext
        ⟨fun h => h.elim, fun h => ((mem_fstMarked_countExp B φ B' φ' x.val).mp x.property).2 j t h⟩
  right_inv _ := rfl

/-- The points marked the second way are the witnesses of the second
kernel. -/
private noncomputable def sndMarkedEquiv :
    SndMarked ((countExp B φ B' φ').Map A) ≃ Witness (L := L.sum Language.order) B' φ' A where
  toFun x := ⟨fun j => x.val.val.2 (Sum.inr j),
    ((mem_sndMarked_countExp B φ B' φ' x.val).mp x.property).1⟩
  invFun w := ⟨⟨((), consAssign (B.emptyAssign A) w.val), domHolds_countExp B φ B' φ' _⟩,
    (mem_sndMarked_countExp B φ B' φ' _).mpr ⟨w.property, fun _ _ h => h⟩⟩
  left_inv x := by
    refine Subtype.ext (ExpExpansion.map_ext rfl (funext fun idx => ?_))
    rcases idx with i | j
    · exact funext fun t => propext
        ⟨fun h => h.elim, fun h => ((mem_sndMarked_countExp B φ B' φ' x.val).mp x.property).2 i t h⟩
    · rfl
  right_inv _ := rfl

/-- **The first marked subset of the expansion has as many points as the first
kernel has witnesses.** -/
theorem ncard_fstMarked_countExp :
    (FstMarked ((countExp B φ B' φ').Map A)).ncard = witnessCount B φ A := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (fstMarkedEquiv B φ B' φ')

/-- **The second marked subset of the expansion has as many points as the
second kernel has witnesses.** -/
theorem ncard_sndMarked_countExp :
    (SndMarked ((countExp B φ B' φ').Map A)).ncard = witnessCount B' φ' A := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (sndMarkedEquiv B φ B' φ')

end Expansion

/-! ### The bound -/

section Bound

variable {L : Language.{0, 0}} [L.IsRelational] {S R : ℕ → ℕ → Prop} {C : ComplexityClass}

/-- **A problem defined by a relation between two witness counts is that
relation between two marked subsets, over an exponential expansion.** -/
theorem CountDefinable.expDefinable {P : DecisionProblem L} (hR : markCount R ∈ C)
    (h : CountDefinable S R P) : ExpDefinable C P := by
  obtain ⟨B, φ, B', φ', hφ⟩ := h
  refine ⟨countExp B φ B' φ', markCount R, hR, fun A _ _ _ _ => ?_⟩
  refine (hφ A).2.trans ?_
  rw [← ncard_fstMarked_countExp B φ B' φ', ← ncard_sndMarked_countExp B φ B' φ']
  exact Iff.rfl

end Bound

/-- **A class defined by counting is one exponential above the class that
compares two marked subsets the same way.** -/
theorem countClass_subset_exp {S R : ℕ → ℕ → Prop} {C : ComplexityClass}
    (hR : markCount R ∈ C) : countClass S R ⊆ C.exp :=
  fun _ _ _ h => CountDefinable.expDefinable hR h

/-- **A class defined by counting is inside PSPACE as soon as its comparison
of two marked subsets is in LOGSPACE.** -/
theorem countClass_subset_PSPACE {S R : ℕ → ℕ → Prop} (hR : markCount R ∈ LOGSPACE) :
    countClass S R ⊆ PSPACE :=
  fun _ _ _ h => NL_exp_subset_PSPACE (countClass_subset_exp (LOGSPACE_subset_NL hR) h)

/-- **`PP ⊆ PSPACE`.** -/
theorem PP_subset_PSPACE : PP ⊆ PSPACE :=
  countClass_subset_PSPACE markCount_gt_mem_LOGSPACE

/-- **`C₌P ⊆ PSPACE`.** -/
theorem CeqP_subset_PSPACE : CeqP ⊆ PSPACE :=
  countClass_subset_PSPACE markCount_eq_mem_LOGSPACE

/-- **`⊕P ⊆ PSPACE`.** -/
theorem parityP_subset_PSPACE : ParityP ⊆ PSPACE :=
  countClass_subset_PSPACE markCount_odd_mem_LOGSPACE

/-- **`Mod_k P ⊆ PSPACE`**, for every `k`. -/
theorem modP_subset_PSPACE (k : ℕ) : ModP k ⊆ PSPACE :=
  countClass_subset_PSPACE (markCount_mod_mem_LOGSPACE k)

end DescriptiveComplexity
