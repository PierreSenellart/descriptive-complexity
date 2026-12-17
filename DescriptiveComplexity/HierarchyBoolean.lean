/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.SecondOrderHornBoolean
public import DescriptiveComplexity.Difference
import DescriptiveComplexity.Problems.HornSat
import DescriptiveComplexity.SecondOrderBlockHom
import all DescriptiveComplexity.SecondOrderBlockHom

/-!
# The levels of the polynomial hierarchy are closed under intersection and union

Two second-order definitions with the same number of alternations run side by side: the `i`-th
blocks of the two prefixes are merged into one (`DescriptiveComplexity.SOBlock.cons`), and the
kernel is the conjunction of the two kernels, each reading its own half. A pair of relations
quantified existentially splits across a conjunction because the two halves are independent, and one
quantified universally because `∀` commutes with `∧`; so the same merged sentence works for both
polarities, and `Σₖ`- and `Πₖ`-definability are closed under intersection together
(`DescriptiveComplexity.SigmaSODefinable.inf`, `DescriptiveComplexity.PiSODefinable.inf`). Union
follows by the duality of the two.

On classes, this gives `DescriptiveComplexity.inf_mem_sigmaP`,
`DescriptiveComplexity.sup_mem_sigmaP`, `DescriptiveComplexity.inf_mem_piP`, and
`DescriptiveComplexity.sup_mem_piP`, at every level: level 0 is polynomial time, for which this is
`DescriptiveComplexity.inf_mem_PTIME` and `DescriptiveComplexity.sup_mem_PTIME`. NP and coNP are the
case `k = 1`. The union of the levels, `DescriptiveComplexity.PH`, inherits both closures.

DP is closed under intersection (`DescriptiveComplexity.inf_mem_DP`), its definition being itself a
conjunction. Nothing is claimed about its unions.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Two quantifier prefixes side by side -/

/-- Two kernels under prefixes of the same length, over two languages mapped into a common one, are
conjoined by a single kernel under the prefix of the merged blocks, whatever the polarity. -/
private theorem exists_merged_kernel :
    ∀ (Bs Cs : List SOBlock), Bs.length = Cs.length →
      ∀ (L₁ L₂ L : Language.{0, 0}) (Φ₁ : L₁ →ᴸ L) (Φ₂ : L₂ →ᴸ L)
        (φ : (soLang L₁ Bs).Sentence) (ψ : (soLang L₂ Cs).Sentence),
        ∃ Ds : List SOBlock, Ds.length = Bs.length ∧ ∃ χ : (soLang L Ds).Sentence,
          ∀ (A : Type) (inst₁ : L₁.Structure A) (inst₂ : L₂.Structure A) (inst : L.Structure A),
            @LHom.IsExpansionOn L₁ L Φ₁ A inst₁ inst → @LHom.IsExpansionOn L₂ L Φ₂ A inst₂ inst →
            ∀ pol : Bool, @SORealize L A inst Ds χ pol ↔
              @SORealize L₁ A inst₁ Bs φ pol ∧ @SORealize L₂ A inst₂ Cs ψ pol := by
  intro Bs
  induction Bs with
  | nil =>
    intro Cs hlen L₁ L₂ L Φ₁ Φ₂ φ ψ
    obtain rfl : Cs = [] := List.length_eq_zero_iff.mp hlen.symm
    refine ⟨[], rfl, (Φ₁.onSentence φ ⊓ Φ₂.onSentence ψ : L.Sentence), ?_⟩
    intro A inst₁ inst₂ inst h₁ h₂ pol
    refine Iff.trans (Sentence.realize_inf (L := L) (M := A)) ?_
    exact and_congr (Φ₁.realize_onSentence A φ) (Φ₂.realize_onSentence A ψ)
  | cons B Bs ih =>
    intro Cs hlen L₁ L₂ L Φ₁ Φ₂ φ ψ
    obtain _ | ⟨C, Cs⟩ := Cs
    · exact absurd hlen (by simp)
    let D := SOBlock.cons B C
    obtain ⟨Ds, hDs, χ, hχ⟩ := ih Cs (by simpa using hlen) (L₁.sum B.lang) (L₂.sum C.lang)
      (L.sum D.lang)
      (Φ₁.sumMap (SOBlock.homLHom (B := B) (B' := D) Sum.inl fun _ => rfl))
      (Φ₂.sumMap (SOBlock.homLHom (B := C) (B' := D) Sum.inr fun _ => rfl)) φ ψ
    refine ⟨D :: Ds, by simp [hDs], χ, ?_⟩
    intro A inst₁ inst₂ inst h₁ h₂ pol
    have key : ∀ (ρ : B.Assignment A) (μ : C.Assignment A) (pol : Bool),
        @SORealize (L.sum D.lang) A
            (@sumStructure L D.lang A inst (D.structure (consAssign ρ μ))) Ds χ pol ↔
          @SORealize (L₁.sum B.lang) A (@sumStructure L₁ B.lang A inst₁ (B.structure ρ)) Bs φ pol ∧
            @SORealize (L₂.sum C.lang) A
              (@sumStructure L₂ C.lang A inst₂ (C.structure μ)) Cs ψ pol := by
      intro ρ μ pol
      let := B.structure ρ
      let := C.structure μ
      let := D.structure (consAssign ρ μ)
      have e₁ : (SOBlock.homLHom (B := B) (B' := D) Sum.inl fun _ => rfl).IsExpansionOn A :=
        SOBlock.homLHom_isExpansionOn (B := B) (B' := D) Sum.inl (fun _ => rfl) (consAssign ρ μ)
      have e₂ : (SOBlock.homLHom (B := C) (B' := D) Sum.inr fun _ => rfl).IsExpansionOn A :=
        SOBlock.homLHom_isExpansionOn (B := C) (B' := D) Sum.inr (fun _ => rfl) (consAssign ρ μ)
      exact hχ A _ _ _ inferInstance inferInstance pol
    cases pol with
    | true =>
      constructor
      · rintro ⟨ν, hν⟩
        rw [← consAssign_split ν] at hν
        have h := (key _ _ false).mp hν
        exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
      · rintro ⟨⟨ρ, hρ⟩, ⟨μ, hμ⟩⟩
        exact ⟨consAssign ρ μ, (key ρ μ false).mpr ⟨hρ, hμ⟩⟩
    | false =>
      constructor
      · intro h
        exact ⟨fun ρ => ((key ρ (Classical.arbitrary _) true).mp (h _)).1,
          fun μ => ((key (Classical.arbitrary _) μ true).mp (h _)).2⟩
      · rintro ⟨h, h'⟩ ν
        rw [← consAssign_split ν]
        exact (key _ _ true).mpr ⟨h _, h' _⟩

/-! ### Closure of definability -/

variable {L : Language.{0, 0}} [L.IsRelational] {k : ℕ} {P Q : DecisionProblem L}

/-- **`Σₖ`-definability is closed under intersection.** -/
theorem SigmaSODefinable.inf (hP : SigmaSODefinable k P) (hQ : SigmaSODefinable k Q) :
    SigmaSODefinable k (P ⊓ Q) := by
  obtain ⟨Bs, hBs, φ, hφ⟩ := hP
  obtain ⟨Cs, hCs, ψ, hψ⟩ := hQ
  obtain ⟨Ds, hDs, χ, hχ⟩ := exists_merged_kernel Bs Cs (hBs.trans hCs.symm) L L L
    (LHom.id L) (LHom.id L) φ ψ
  refine ⟨Ds, hDs.trans hBs, χ, ?_⟩
  intro A inst _ _
  exact (and_congr (hφ A) (hψ A)).trans
    (hχ A inst inst inst inferInstance inferInstance true).symm

/-- **`Πₖ`-definability is closed under intersection.** -/
theorem PiSODefinable.inf (hP : PiSODefinable k P) (hQ : PiSODefinable k Q) :
    PiSODefinable k (P ⊓ Q) := by
  obtain ⟨Bs, hBs, φ, hφ⟩ := hP
  obtain ⟨Cs, hCs, ψ, hψ⟩ := hQ
  obtain ⟨Ds, hDs, χ, hχ⟩ := exists_merged_kernel Bs Cs (hBs.trans hCs.symm) L L L
    (LHom.id L) (LHom.id L) φ ψ
  refine ⟨Ds, hDs.trans hBs, χ, ?_⟩
  intro A inst _ _
  exact (and_congr (hφ A) (hψ A)).trans
    (hχ A inst inst inst inferInstance inferInstance false).symm

/-- The complement of an intersection of complements is the union. -/
private theorem compl_inf_compl_holds (P Q : DecisionProblem L) (A : Type) [L.Structure A] :
    (Pᶜ ⊓ Qᶜ)ᶜ A ↔ (P ⊔ Q) A := by
  change ¬ (¬ P A ∧ ¬ Q A) ↔ P A ∨ Q A
  tauto

/-- The complement of a union is the intersection of the complements. -/
private theorem compl_sup_holds (P Q : DecisionProblem L) (A : Type) [L.Structure A] :
    (Pᶜ ⊓ Qᶜ) A ↔ (P ⊔ Q)ᶜ A := by
  change (¬ P A ∧ ¬ Q A) ↔ ¬ (P A ∨ Q A)
  tauto

/-- **`Σₖ`-definability is closed under union**, by duality with
`DescriptiveComplexity.PiSODefinable.inf`. -/
theorem SigmaSODefinable.sup (hP : SigmaSODefinable k P) (hQ : SigmaSODefinable k Q) :
    SigmaSODefinable k (P ⊔ Q) := by
  have hP' : PiSODefinable k Pᶜ :=
    (piSODefinable_iff_compl k _).mpr (by rwa [DecisionProblem.compl_compl])
  have hQ' : PiSODefinable k Qᶜ :=
    (piSODefinable_iff_compl k _).mpr (by rwa [DecisionProblem.compl_compl])
  exact (sigmaSODefinable_congr (fun A _ _ => compl_inf_compl_holds P Q A) k).mp
    ((piSODefinable_iff_compl k _).mp (hP'.inf hQ'))

/-- **`Πₖ`-definability is closed under union**, by duality with
`DescriptiveComplexity.SigmaSODefinable.inf`. -/
theorem PiSODefinable.sup (hP : PiSODefinable k P) (hQ : PiSODefinable k Q) :
    PiSODefinable k (P ⊔ Q) :=
  (piSODefinable_iff_compl k _).mpr
    ((sigmaSODefinable_congr (fun A _ _ => compl_sup_holds P Q A) k).mp
      (((piSODefinable_iff_compl k P).mp hP).inf ((piSODefinable_iff_compl k Q).mp hQ)))

/-! ### Closure of the classes -/

/-- **`Σₖᵖ` is closed under intersection**, at every level. -/
theorem inf_mem_sigmaP (hP : P ∈ SigmaP k) (hQ : Q ∈ SigmaP k) : P ⊓ Q ∈ SigmaP k := by
  cases k with
  | zero => exact inf_mem_PTIME hP hQ
  | succ k => exact SigmaSODefinable.inf hP hQ

/-- **`Σₖᵖ` is closed under union**, at every level. -/
theorem sup_mem_sigmaP (hP : P ∈ SigmaP k) (hQ : Q ∈ SigmaP k) : P ⊔ Q ∈ SigmaP k := by
  cases k with
  | zero => exact sup_mem_PTIME hP hQ
  | succ k => exact SigmaSODefinable.sup hP hQ

/-- **`Πₖᵖ` is closed under intersection**, at every level. -/
theorem inf_mem_piP (hP : P ∈ PiP k) (hQ : Q ∈ PiP k) : P ⊓ Q ∈ PiP k := by
  cases k with
  | zero =>
    rw [piP_zero_eq] at hP hQ ⊢
    exact inf_mem_PTIME hP hQ
  | succ k => exact PiSODefinable.inf hP hQ

/-- **`Πₖᵖ` is closed under union**, at every level. -/
theorem sup_mem_piP (hP : P ∈ PiP k) (hQ : Q ∈ PiP k) : P ⊔ Q ∈ PiP k := by
  cases k with
  | zero =>
    rw [piP_zero_eq] at hP hQ ⊢
    exact sup_mem_PTIME hP hQ
  | succ k => exact PiSODefinable.sup hP hQ

/-- **NP is closed under intersection.** -/
theorem inf_mem_NP (hP : P ∈ NP) (hQ : Q ∈ NP) : P ⊓ Q ∈ NP := inf_mem_sigmaP hP hQ

/-- **NP is closed under union.** -/
theorem sup_mem_NP (hP : P ∈ NP) (hQ : Q ∈ NP) : P ⊔ Q ∈ NP := sup_mem_sigmaP hP hQ

/-- **coNP is closed under intersection.** -/
theorem inf_mem_coNP (hP : P ∈ coNP) (hQ : Q ∈ coNP) : P ⊓ Q ∈ coNP := inf_mem_piP hP hQ

/-- **coNP is closed under union.** -/
theorem sup_mem_coNP (hP : P ∈ coNP) (hQ : Q ∈ coNP) : P ⊔ Q ∈ coNP := sup_mem_piP hP hQ

/-- **PH is closed under intersection**: the two problems are in a common level. -/
theorem inf_mem_PH (hP : P ∈ PH) (hQ : Q ∈ PH) : P ⊓ Q ∈ PH := by
  obtain ⟨j, hj⟩ := hP
  obtain ⟨l, hl⟩ := hQ
  exact ⟨max j l, inf_mem_sigmaP (sigmaP_mono (le_max_left j l) hj)
    (sigmaP_mono (le_max_right j l) hl)⟩

/-- **PH is closed under union.** -/
theorem sup_mem_PH (hP : P ∈ PH) (hQ : Q ∈ PH) : P ⊔ Q ∈ PH := by
  obtain ⟨j, hj⟩ := hP
  obtain ⟨l, hl⟩ := hQ
  exact ⟨max j l, sup_mem_sigmaP (sigmaP_mono (le_max_left j l) hj)
    (sigmaP_mono (le_max_right j l) hl)⟩

/-- **DP is closed under intersection**: conjoin the two NP conditions, and the two coNP ones. -/
theorem inf_mem_DP (hP : P ∈ DP) (hQ : Q ∈ DP) : P ⊓ Q ∈ DP := by
  obtain ⟨S, T, hS, hT, hST⟩ := hP
  obtain ⟨S', T', hS', hT', hST'⟩ := hQ
  refine ⟨S ⊓ S', T ⊓ T', hS.inf hS', hT.inf hT', ?_⟩
  intro A _ _ _
  exact (and_congr (hST A) (hST' A)).trans and_and_and_comm

end DescriptiveComplexity
