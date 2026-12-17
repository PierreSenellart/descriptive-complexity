/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.Defs
public import DescriptiveComplexity.Problems.HornSat
public import DescriptiveComplexity.FixedPointHorn
import all DescriptiveComplexity.SecondOrderMerge

/-!
# Inclusions of the randomized classes

The inclusions that hold by construction:

* `𝒞 ⊆ R·𝒞` and `𝒞 ⊆ BP·𝒞` for every class `𝒞`, with a block that has no
  variable, so that its one assignment is accepted or not
  (`DescriptiveComplexity.ComplexityClass.subset_oneSided`,
  `DescriptiveComplexity.ComplexityClass.subset_boundedError`); hence
  `PTIME ⊆ ZPP ⊆ RP` and `PTIME ⊆ BPP`.
* `R·𝒞 ⊆ NP` whenever `𝒞 ⊆ NP`
  (`DescriptiveComplexity.ComplexityClass.oneSided_subset_NP`): an accepted
  assignment is a certificate, guessed in one block with the certificate of
  its acceptance; hence `RP ⊆ NP` and `coRP ⊆ coNP`.
* `BP·𝒞` is closed under complement when `𝒞` is
  (`DescriptiveComplexity.ComplexityClass.compl_mem_boundedError`): the
  rejecting assignments are counted by the complement of the problem; hence
  BPP is closed under complement.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Counting assignments -/

section Count

variable {L : Language.{0, 0}} [L.IsRelational]

/-- A block has at least one assignment. -/
theorem card_assignment_pos (B : SOBlock) (A : Type) [Finite A] :
    0 < Nat.card (B.Assignment A) :=
  Nat.card_pos_iff.mpr ⟨⟨fun _ _ => True⟩, inferInstance⟩

/-- The acceptance count of the complement is the number of rejecting
assignments. -/
theorem acceptCount_compl (B : SOBlock) (Q : DecisionProblem (L.sum B.lang)) (A : Type)
    [L.Structure A] [Finite A] :
    acceptCount B Qᶜ A + acceptCount B Q A = Nat.card (B.Assignment A) := by
  classical
  rw [add_comm, acceptCount, acceptCount, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

open Classical in
/-- When acceptance does not depend on the assignment, the acceptance count is
all assignments or none. -/
theorem acceptCount_of_forall (B : SOBlock) (Q : DecisionProblem (L.sum B.lang)) (A : Type)
    [inst : L.Structure A] (p : Prop)
    (h : ∀ ρ : B.Assignment A,
      @DecisionProblem.Holds _ _ Q A (@sumStructure L B.lang A inst (B.structure ρ)) ↔ p) :
    acceptCount B Q A = if p then Nat.card (B.Assignment A) else 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    rw [acceptCount]
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun ρ => (h ρ).trans
      (iff_true_intro hp)).trans (Equiv.subtypeUnivEquiv fun _ => trivial))
  · simp only [hp, ↓reduceIte]
    rw [acceptCount, Nat.card_eq_zero]
    exact Or.inl ⟨fun ρ => hp ((h ρ.val).mp ρ.property)⟩

end Count

/-! ### Reading a problem in an expanded vocabulary -/

section Reduct

variable {L L₁ : Language.{0, 0}} [L.IsRelational] [L₁.IsRelational]

/-- A problem read in an expanded vocabulary, ignoring the new symbols. -/
def DecisionProblem.reduct (Φ : L →ᴸ L₁) (P : DecisionProblem L) : DecisionProblem L₁ :=
  P.pullback ((FOInterpretation.refl L).liftSource Φ)

theorem DecisionProblem.reduct_iff (Φ : L →ᴸ L₁) (P : DecisionProblem L) (A : Type)
    [L.Structure A] [L₁.Structure A] [Φ.IsExpansionOn A] : P.reduct Φ A ↔ P A :=
  P.iso_invariant ((FOInterpretation.reflLEquiv L A).comp
    ((FOInterpretation.refl L).liftSourceLEquiv Φ A))

/-- A problem read in an expanded vocabulary stays in its class. -/
theorem DecisionProblem.reduct_mem (Φ : L →ᴸ L₁) {P : DecisionProblem L} {C : ComplexityClass}
    (hP : P ∈ C) : P.reduct Φ ∈ C :=
  C.mem_of_foReduction (P.pullbackReduction _) hP

end Reduct

/-! ### A class inside its randomized versions -/

section Subset

variable {L : Language.{0, 0}} [L.IsRelational]

/-- The problem of a class read over the ordered expansion by the block
without variables, as the problem of a randomized definition. -/
private theorem probDefinable_of_mem {S R : ℕ → ℕ → Prop} {C : ComplexityClass}
    {P : DecisionProblem L} (hP : P ∈ C) (hS : S 0 1 ∧ S 1 1)
    (hR : ¬ R 0 1 ∧ R 1 1) : ProbDefinable S R C P := by
  classical
  refine ⟨SOBlock.trivial, (P.reduct LHom.sumInl).reduct LHom.sumInl,
    DecisionProblem.reduct_mem _ (DecisionProblem.reduct_mem _ hP), ?_⟩
  intro A _ _ _ _
  have hone : Nat.card (SOBlock.trivial.Assignment A) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun _ _ => funext fun i => (i : Empty).elim⟩, ⟨fun i => (i : Empty).elim⟩⟩
  rw [acceptCount_of_forall _ _ A (P A) fun ρ => by
      let := SOBlock.trivial.structure ρ
      exact (DecisionProblem.reduct_iff _ _ A).trans (DecisionProblem.reduct_iff _ P A), hone]
  by_cases hp : P A
  · simp only [hp, ↓reduceIte]
    exact ⟨hS.2, iff_of_true trivial hR.2⟩
  · simp only [hp, ↓reduceIte]
    exact ⟨hS.1, iff_of_false not_false hR.1⟩

/-- **`𝒞 ⊆ R·𝒞`**. -/
theorem ComplexityClass.subset_oneSided (C : ComplexityClass) : C ⊆ C.oneSided :=
  fun _ _ P hP => (mem_oneSided_iff P).mpr <|
    probDefinable_of_mem hP ⟨Or.inl rfl, Or.inr (by norm_num)⟩ ⟨fun h => h rfl, one_ne_zero⟩

/-- **`𝒞 ⊆ BP·𝒞`**. -/
theorem ComplexityClass.subset_boundedError (C : ComplexityClass) : C ⊆ C.boundedError :=
  fun _ _ P hP => (mem_boundedError_iff P).mpr <|
    probDefinable_of_mem hP ⟨Or.inl (by norm_num), Or.inr (by norm_num)⟩
      ⟨by norm_num, by norm_num⟩

/-- The randomized classes are monotone in the underlying class. -/
theorem probClass_mono {S R : ℕ → ℕ → Prop} {C C' : ComplexityClass} (h : C ⊆ C') :
    probClass S R C ⊆ probClass S R C' := by
  rintro L _ P ⟨B, Q, hQ, hφ⟩
  exact ⟨B, Q, h hQ, hφ⟩

/-- **PTIME ⊆ RP**. -/
theorem PTIME_subset_RP : PTIME ⊆ RP :=
  PTIME.subset_oneSided

/-- **PTIME ⊆ BPP**. -/
theorem PTIME_subset_BPP : PTIME ⊆ BPP :=
  PTIME.subset_boundedError

/-- **PTIME ⊆ coRP**: PTIME is closed under complement. -/
theorem PTIME_subset_coRP : PTIME ⊆ coRP := by
  intro L _ P hP
  have hc : Pᶜ ∈ PTIME := by
    have : P ∈ PiP 0 := by rw [piP_zero_eq]; exact hP
    exact this
  exact PTIME_subset_RP hc

/-- **PTIME ⊆ ZPP**. -/
theorem PTIME_subset_ZPP : PTIME ⊆ ZPP :=
  fun _ _ _ hP => ⟨PTIME_subset_RP hP, PTIME_subset_coRP hP⟩

/-- **ZPP ⊆ RP**. -/
theorem ZPP_subset_RP : ZPP ⊆ RP :=
  fun _ _ _ hP => hP.1

/-- **ZPP ⊆ coRP**. -/
theorem ZPP_subset_coRP : ZPP ⊆ coRP :=
  fun _ _ _ hP => hP.2

end Subset

/-! ### One-sided error inside NP -/

section NP

variable {L : Language.{0, 0}} [L.IsRelational]

/-- **`R·𝒞 ⊆ NP` when `𝒞 ⊆ NP`**: an instance is accepted exactly when some
assignment is, and an accepted assignment together with the certificate of
its acceptance is an NP certificate, guessed as one block; the order the
problem reads is guessed too (`DescriptiveComplexity.sigmaSODefinable_of_orderPull`). -/
theorem ComplexityClass.oneSided_subset_NP {C : ComplexityClass} (hC : C ⊆ NP) :
    C.oneSided ⊆ NP := by
  rintro L _ P ⟨B, Q, hQ, hφ⟩
  obtain ⟨Bs, hlen, φ, hQφ⟩ := hC hQ
  match Bs, hlen, φ, hQφ with
  | [B'], _, φ, hQφ =>
  refine sigmaSODefinable_of_orderPull (k := 0) [SOBlock.cons B B'] rfl
    ((mergeStep (L.sum Language.order) B B').onSentence φ) ?_
  -- acceptance of one assignment, as the realization of the merged kernel
  have key : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (ρ : B.Assignment A),
      @DecisionProblem.Holds _ _ Q A
          (@sumStructure (L.sum Language.order) B.lang A _ (B.structure ρ)) ↔
        ∃ ρ' : B'.Assignment A,
          @Sentence.Realize _ A
            (@sumStructure (L.sum Language.order) (SOBlock.cons B B').lang A _
              ((SOBlock.cons B B').structure (consAssign ρ ρ')))
            ((mergeStep (L.sum Language.order) B B').onSentence φ) := by
    intro A _ _ _ _ ρ
    let := B.structure ρ
    rw [hQφ A]
    refine exists_congr fun ρ' => ?_
    let := B'.structure ρ'
    let := (SOBlock.cons B B').structure (consAssign ρ ρ')
    have := mergeStep_isExpansionOn (L.sum Language.order) (sumOrderStructure L A) B B' ρ ρ'
    exact (LHom.realize_onSentence A (mergeStep (L.sum Language.order) B B') φ).symm
  intro A _ _ _
  constructor
  · intro hp
    let := finiteLinearOrder A
    obtain ⟨-, hiff⟩ := hφ A
    obtain ⟨⟨ρ, hρ⟩, -⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (hiff.mp hp))
    obtain ⟨ρ', hρ'⟩ := (key A ρ).mp hρ
    exact ⟨finiteLinearOrder A, consAssign ρ ρ', hρ'⟩
  · rintro ⟨lo, μ, hμ⟩
    let := lo
    obtain ⟨-, hiff⟩ := hφ A
    refine hiff.mpr (Nat.pos_iff_ne_zero.mp (Nat.card_pos_iff.mpr
      ⟨⟨⟨fun i => μ (Sum.inl i), (key A _).mpr ⟨fun i => μ (Sum.inr i), ?_⟩⟩⟩, inferInstance⟩))
    rw [consAssign_split]
    exact hμ

/-- **RP ⊆ NP**. -/
theorem RP_subset_NP : RP ⊆ NP :=
  ComplexityClass.oneSided_subset_NP PTIME_subset_NP

/-- **coRP ⊆ coNP**. -/
theorem coRP_subset_coNP : coRP ⊆ coNP := by
  intro L _ P hP
  rw [mem_piP_iff]
  exact RP_subset_NP hP

end NP

/-! ### Two-sided error and complement -/

section Compl

variable {L : Language.{0, 0}} [L.IsRelational]

/-- **`BP·𝒞` is closed under complement when `𝒞` is**: the complement of the
problem counts the rejecting assignments, and the two thresholds exchange. -/
theorem ComplexityClass.compl_mem_boundedError {C : ComplexityClass}
    (hC : ∀ {L₀ : Language.{0, 0}} [L₀.IsRelational] {Q : DecisionProblem L₀}, Q ∈ C → Qᶜ ∈ C)
    {P : DecisionProblem L} (hP : P ∈ C.boundedError) : Pᶜ ∈ C.boundedError := by
  obtain ⟨B, Q, hQ, hφ⟩ := hP
  refine ⟨B, Qᶜ, hC hQ, fun A _ _ _ _ => ?_⟩
  obtain ⟨hS, hR⟩ := hφ A
  have hsum := acceptCount_compl B Q A
  have hpos := card_assignment_pos B A
  change _ ∧ (¬ P A ↔ _)
  rw [hR]
  constructor <;> omega

/-- **BPP is closed under complement.** -/
theorem compl_mem_BPP {P : DecisionProblem L} (hP : P ∈ BPP) : Pᶜ ∈ BPP :=
  ComplexityClass.compl_mem_boundedError (fun {_ _ Q} hQ => by
    have : Q ∈ PiP 0 := by rw [piP_zero_eq]; exact hQ
    rw [mem_piP_iff] at this
    exact this) hP

/-- A problem is in BPP exactly when its complement is. -/
theorem compl_mem_BPP_iff {P : DecisionProblem L} : Pᶜ ∈ BPP ↔ P ∈ BPP :=
  ⟨fun h => by simpa using compl_mem_BPP h, compl_mem_BPP⟩

end Compl

end DescriptiveComplexity
