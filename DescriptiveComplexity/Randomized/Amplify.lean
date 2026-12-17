/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.Inclusions
public import DescriptiveComplexity.SecondOrderHornBoolean
public import DescriptiveComplexity.SecondOrderNewMeansB

/-!
# Two independent runs, and `RP ⊆ BPP`

Running a randomized definition twice, on two independent assignments of its
block, and accepting when either run accepts, squares the number of
rejecting assignments (`DescriptiveComplexity.acceptCount_compl_twice`). The
two runs are one problem over the block doubled
(`DescriptiveComplexity.SOBlock.cons B B`), the union of the problem read on
either half (`DescriptiveComplexity.DecisionProblem.twice`), so the class has
to be closed under union, which PTIME is
(`DescriptiveComplexity.sup_mem_PTIME`).

With one-sided error, a rejection probability of at most one half becomes at
most one quarter, below the one third of bounded error: `R·𝒞 ⊆ BP·𝒞`
(`DescriptiveComplexity.ComplexityClass.oneSided_subset_boundedError`), hence
`RP ⊆ BPP` and `coRP ⊆ BPP`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Reading a block as one half of the doubled block -/

section Halves

variable (L : Language.{0, 0}) (B : SOBlock)

/-- The block, read as the left half of the doubled block. -/
def halfLeft : L.sum B.lang →ᴸ L.sum (SOBlock.cons B B).lang where
  onFunction := fun {_} f =>
    match f with
    | Sum.inl f => Sum.inl f
    | Sum.inr f => isEmptyElim f
  onRelation := fun {_} r =>
    match r with
    | Sum.inl r => Sum.inl r
    | Sum.inr r => Sum.inr ⟨Sum.inl r.val, r.property⟩

/-- The block, read as the right half of the doubled block. -/
def halfRight : L.sum B.lang →ᴸ L.sum (SOBlock.cons B B).lang where
  onFunction := fun {_} f =>
    match f with
    | Sum.inl f => Sum.inl f
    | Sum.inr f => isEmptyElim f
  onRelation := fun {_} r =>
    match r with
    | Sum.inl r => Sum.inl r
    | Sum.inr r => Sum.inr ⟨Sum.inr r.val, r.property⟩

variable {L B} {A : Type} (instL : L.Structure A) (ρ μ : B.Assignment A)

theorem halfLeft_isExpansionOn :
    @LHom.IsExpansionOn _ _ (halfLeft L B) A
      (@sumStructure L B.lang A instL (B.structure ρ))
      (@sumStructure L (SOBlock.cons B B).lang A instL
        ((SOBlock.cons B B).structure (consAssign ρ μ))) := by
  let := instL
  let := B.structure ρ
  let := (SOBlock.cons B B).structure (consAssign ρ μ)
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with f | f
    · rfl
    · exact isEmptyElim f
  · intro n r x
    rcases r with r | r <;> rfl

theorem halfRight_isExpansionOn :
    @LHom.IsExpansionOn _ _ (halfRight L B) A
      (@sumStructure L B.lang A instL (B.structure μ))
      (@sumStructure L (SOBlock.cons B B).lang A instL
        ((SOBlock.cons B B).structure (consAssign ρ μ))) := by
  let := instL
  let := B.structure μ
  let := (SOBlock.cons B B).structure (consAssign ρ μ)
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with f | f
    · rfl
    · exact isEmptyElim f
  · intro n r x
    rcases r with r | r <;> rfl

end Halves

/-! ### Two runs -/

section Twice

variable {L : Language.{0, 0}} [L.IsRelational] {B : SOBlock}

/-- **Two independent runs** of a problem over the expansion by a block: the
problem over the expansion by the doubled block that accepts when the problem
accepts on either half. -/
def DecisionProblem.twice (Q : DecisionProblem (L.sum B.lang)) :
    DecisionProblem (L.sum (SOBlock.cons B B).lang) :=
  Q.reduct (halfLeft L B) ⊔ Q.reduct (halfRight L B)

theorem DecisionProblem.twice_iff (Q : DecisionProblem (L.sum B.lang)) (A : Type)
    [instL : L.Structure A] (ρ μ : B.Assignment A) :
    @DecisionProblem.Holds _ _ Q.twice A
        (@sumStructure L _ A instL ((SOBlock.cons B B).structure (consAssign ρ μ))) ↔
      @DecisionProblem.Holds _ _ Q A (@sumStructure L B.lang A instL (B.structure ρ)) ∨
        @DecisionProblem.Holds _ _ Q A (@sumStructure L B.lang A instL (B.structure μ)) := by
  let := (SOBlock.cons B B).structure (consAssign ρ μ)
  refine or_congr ?_ ?_
  · let := B.structure ρ
    have := halfLeft_isExpansionOn instL ρ μ
    exact DecisionProblem.reduct_iff _ Q A
  · let := B.structure μ
    have := halfRight_isExpansionOn instL ρ μ
    exact DecisionProblem.reduct_iff _ Q A

/-- Two runs stay in a class closed under union. -/
theorem DecisionProblem.twice_mem {C : ComplexityClass}
    (hC : ∀ {L₀ : Language.{0, 0}} [L₀.IsRelational] {P P' : DecisionProblem L₀},
      P ∈ C → P' ∈ C → P ⊔ P' ∈ C)
    {Q : DecisionProblem (L.sum B.lang)} (hQ : Q ∈ C) : Q.twice ∈ C :=
  hC (DecisionProblem.reduct_mem _ hQ) (DecisionProblem.reduct_mem _ hQ)

/-- The doubled block has the square of the number of assignments. -/
theorem card_assignment_cons (B : SOBlock) (A : Type) :
    Nat.card ((SOBlock.cons B B).Assignment A) = Nat.card (B.Assignment A) ^ 2 := by
  rw [Nat.card_congr (consAssignEquiv B B A), Nat.card_prod, sq]

/-- **Two runs square the number of rejecting assignments.** -/
theorem acceptCount_compl_twice (Q : DecisionProblem (L.sum B.lang)) (A : Type)
    [instL : L.Structure A] :
    acceptCount (SOBlock.cons B B) Q.twiceᶜ A = acceptCount B Qᶜ A ^ 2 := by
  rw [acceptCount, acceptCount, sq, ← Nat.card_prod]
  refine (Nat.card_congr ?_).symm
  refine (Equiv.subtypeProdEquivProd.symm.trans (Equiv.subtypeEquiv (consAssignEquiv B B A).symm
    fun p => ?_))
  change (¬ _ ∧ ¬ _) ↔ ¬ _
  rw [← not_or]
  exact not_congr (Q.twice_iff A p.1 p.2).symm

end Twice

/-! ### One-sided error inside bounded error -/

section Subset

/-- **`R·𝒞 ⊆ BP·𝒞` for a class closed under union**: two runs bring the
rejection probability of a yes-instance from at most one half to at most one
quarter, and keep that of a no-instance at one. -/
theorem ComplexityClass.oneSided_subset_boundedError {C : ComplexityClass}
    (hC : ∀ {L₀ : Language.{0, 0}} [L₀.IsRelational] {P P' : DecisionProblem L₀},
      P ∈ C → P' ∈ C → P ⊔ P' ∈ C) :
    C.oneSided ⊆ C.boundedError := by
  rintro L _ P ⟨B, Q, hQ, hφ⟩
  refine ⟨SOBlock.cons B B, Q.twice, Q.twice_mem hC hQ, fun A _ _ _ _ => ?_⟩
  obtain ⟨hS, hR⟩ := hφ A
  have h1 := acceptCount_compl B Q A
  have h2 := acceptCount_compl (SOBlock.cons B B) Q.twice A
  rw [acceptCount_compl_twice, card_assignment_cons] at h2
  have hpos := card_assignment_pos B A
  rw [hR, card_assignment_cons]
  -- the counts of the original run: `c` accepting, `r` rejecting, `t` in all
  generalize acceptCount B Q A = c at *
  generalize acceptCount B Qᶜ A = r at *
  generalize Nat.card (B.Assignment A) = t at *
  generalize acceptCount (SOBlock.cons B B) Q.twice A = c₂ at *
  have hsq : r ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have htpos : 0 < t ^ 2 := by positivity
  rcases hS with hc | hc
  · -- no accepting run: two runs accept nothing either
    have hr : r = t := by omega
    subst hr
    refine ⟨Or.inl (by omega), ?_⟩
    simp only [hc, ne_eq, not_true_eq_false, false_iff, not_le]
    omega
  · -- at most half the runs reject: at most a quarter of the pairs do
    have h4 : 4 * r ^ 2 ≤ t ^ 2 := by
      have : 2 * r ≤ t := by omega
      calc 4 * r ^ 2 = (2 * r) ^ 2 := by ring
        _ ≤ t ^ 2 := Nat.pow_le_pow_left this 2
    have hcpos : c ≠ 0 := by omega
    exact ⟨Or.inr (by omega), iff_of_true hcpos (by omega)⟩

/-- **RP ⊆ BPP**. -/
theorem RP_subset_BPP : RP ⊆ BPP :=
  ComplexityClass.oneSided_subset_boundedError sup_mem_PTIME

/-- **coRP ⊆ BPP**: BPP is closed under complement. -/
theorem coRP_subset_BPP : coRP ⊆ BPP := by
  intro L _ P hP
  exact compl_mem_BPP_iff.mp (RP_subset_BPP hP)

end Subset

end DescriptiveComplexity
