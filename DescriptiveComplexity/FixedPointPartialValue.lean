/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.FixedPointPartial
import all DescriptiveComplexity.FixedPointStep

/-!
# The value of a partial fixed point, transported

`DescriptiveComplexity.StepDef.pfpValue` – the stable stage of a partial
iteration, or the empty assignment when there is none – along the three ways a
structure changes: an isomorphism
(`DescriptiveComplexity.StepDef.pfpValue_map`), an interpretation
(`DescriptiveComplexity.StepDef.pfpValue_pull`), and an enlargement of the
vocabulary (`DescriptiveComplexity.StepDef.onLHom`,
`DescriptiveComplexity.StepDef.pfpValue_onLHom`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Function

open Language Structure

namespace StepDef

variable {L : Language.{0, 0}} (d : StepDef L)

/-- The value of a converging partial iteration is any of its stable
stages. -/
theorem pfpValue_eq_of_isFixedPt (A : Type) [L.Structure A] {n : ℕ}
    (hn : IsFixedPt d.next (d.partStage A n)) : d.pfpValue A = d.partStage A n := by
  have h : d.PFPConverges A := ⟨n, hn⟩
  rw [pfpValue, dite_eq_left h]
  exact d.partStage_eq_of_isFixedPt h.choose_spec hn

/-- The value of a diverging partial iteration is the empty assignment. -/
theorem pfpValue_eq_of_not_converges (A : Type) [L.Structure A] (h : ¬d.PFPConverges A) :
    d.pfpValue A = d.B.botAssign A := by
  rw [pfpValue, dite_eq_right h]

/-- **The value of a partial iteration transports along an isomorphism.** -/
theorem pfpValue_map {M N : Type} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    d.pfpValue N = d.B.mapAssign e.toEquiv (d.pfpValue M) := by
  by_cases h : d.PFPConverges M
  · obtain ⟨n, hn⟩ := h
    have hn' : IsFixedPt d.next (d.partStage N n) := by
      rw [d.partStage_map e n]
      exact (d.isFixedPt_next_map_iff e _).mpr hn
    rw [d.pfpValue_eq_of_isFixedPt N hn', d.pfpValue_eq_of_isFixedPt M hn, d.partStage_map e n]
  · have h' : ¬d.PFPConverges N := by
      rintro ⟨n, hn⟩
      rw [d.partStage_map e n] at hn
      exact h ⟨n, (d.isFixedPt_next_map_iff e _).mp hn⟩
    rw [d.pfpValue_eq_of_not_converges N h', d.pfpValue_eq_of_not_converges M h]
    rfl

variable {L₁ L₂ : Language.{0, 0}} [L₂.IsRelational] {Tag : Type} [Finite Tag] {dm : ℕ}

/-- **The value of the pulled partial iteration is the pullback of the
original value.** -/
theorem pfpValue_pull (I : FOInterpretation L₁ L₂ Tag dm) (dd : StepDef L₂) (A : Type)
    [L₁.Structure A] :
    (dd.pull I).pfpValue A = dd.B.pullAssign (dd.pfpValue (I.Map A)) := by
  by_cases h : dd.PFPConverges (I.Map A)
  · obtain ⟨n, hn⟩ := h
    have hn' : IsFixedPt (dd.pull I).next ((dd.pull I).partStage A n) := by
      rw [StepDef.partStage_pull I dd A n]
      exact (StepDef.isFixedPt_next_pull_iff I dd _).mpr hn
    rw [(dd.pull I).pfpValue_eq_of_isFixedPt A hn', dd.pfpValue_eq_of_isFixedPt (I.Map A) hn,
      StepDef.partStage_pull I dd A n]
  · have h' : ¬(dd.pull I).PFPConverges A := by
      rintro ⟨n, hn⟩
      rw [StepDef.partStage_pull I dd A n] at hn
      exact h ⟨n, (StepDef.isFixedPt_next_pull_iff I dd _).mp hn⟩
    rw [(dd.pull I).pfpValue_eq_of_not_converges A h',
      dd.pfpValue_eq_of_not_converges (I.Map A) h]
    rfl

end StepDef

namespace StepDef

variable {L L' : Language.{0, 0}}

/-! ### An induction read in a larger vocabulary -/

/-- An induction read in a larger vocabulary. -/
def onLHom (Φ : L →ᴸ L') (d : StepDef L) : StepDef L' where
  B := d.B
  step := fun i => (LHom.sumMap Φ (LHom.id d.B.lang)).onFormula (d.step i)
  out := (LHom.sumMap Φ (LHom.id d.B.lang)).onSentence d.out

variable (Φ : L →ᴸ L') (d : StepDef L) {A : Type}

theorem next_onLHom (iA : L.Structure A) (iA' : L'.Structure A) (h : Φ.IsExpansionOn A)
    (ρ : d.B.Assignment A) :
    @next L' (d.onLHom Φ) A iA' ρ = @next L d A iA ρ := by
  funext i x
  let := d.B.structure ρ
  change @Formula.Realize _ A (@sumStructure L' d.B.lang A iA' (d.B.structure ρ)) _
      ((LHom.sumMap Φ (LHom.id d.B.lang)).onFormula (d.step i)) x =
    @Formula.Realize _ A (@sumStructure L d.B.lang A iA (d.B.structure ρ)) _ (d.step i) x
  exact propext (LHom.realize_onFormula (LHom.sumMap Φ (LHom.id d.B.lang)) (d.step i))

theorem partStage_onLHom (iA : L.Structure A) (iA' : L'.Structure A) (h : Φ.IsExpansionOn A)
    (n : ℕ) : @partStage L' (d.onLHom Φ) A iA' n = @partStage L d A iA n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(d.onLHom Φ).partStage_succ, d.partStage_succ, ih]
    exact next_onLHom Φ d iA iA' h _

theorem pfpConverges_onLHom (iA : L.Structure A) (iA' : L'.Structure A)
    (h : Φ.IsExpansionOn A) :
    @PFPConverges L' (d.onLHom Φ) A iA' ↔ @PFPConverges L d A iA := by
  refine exists_congr fun n => ?_
  rw [partStage_onLHom Φ d iA iA' h n]
  exact ⟨fun h' => (next_onLHom Φ d iA iA' h _).symm.trans h',
    fun h' => (next_onLHom Φ d iA iA' h _).trans h'⟩

theorem pfpHolds_onLHom (iA : L.Structure A) (iA' : L'.Structure A) (h : Φ.IsExpansionOn A) :
    @PFPHolds L' (d.onLHom Φ) A iA' ↔ @PFPHolds L d A iA := by
  refine exists_congr fun n => ?_
  rw [partStage_onLHom Φ d iA iA' h n]
  refine and_congr ⟨fun h' => (next_onLHom Φ d iA iA' h _).symm.trans h',
    fun h' => (next_onLHom Φ d iA iA' h _).trans h'⟩ ?_
  let := d.B.structure (@partStage L d A iA n)
  change @Sentence.Realize _ A (@sumStructure L' d.B.lang A iA' _)
      ((LHom.sumMap Φ (LHom.id d.B.lang)).onSentence d.out) ↔
    @Sentence.Realize _ A (@sumStructure L d.B.lang A iA _) d.out
  exact (LHom.sumMap Φ (LHom.id d.B.lang)).realize_onSentence A d.out

theorem pfpValue_onLHom (iA : L.Structure A) (iA' : L'.Structure A) (h : Φ.IsExpansionOn A) :
    @pfpValue L' (d.onLHom Φ) A iA' = @pfpValue L d A iA := by
  by_cases hc : @PFPConverges L d A iA
  · obtain ⟨n, hn⟩ := hc
    have hn' : IsFixedPt (@next L' (d.onLHom Φ) A iA') (@partStage L' (d.onLHom Φ) A iA' n) := by
      rw [partStage_onLHom Φ d iA iA' h n]
      exact (next_onLHom Φ d iA iA' h _).trans hn
    rw [(d.onLHom Φ).pfpValue_eq_of_isFixedPt A hn', d.pfpValue_eq_of_isFixedPt A hn,
      partStage_onLHom Φ d iA iA' h n]
  · have hc' : ¬@PFPConverges L' (d.onLHom Φ) A iA' :=
      fun h' => hc ((pfpConverges_onLHom Φ d iA iA' h).mp h')
    rw [(d.onLHom Φ).pfpValue_eq_of_not_converges A hc', d.pfpValue_eq_of_not_converges A hc]
    rfl

end StepDef

end DescriptiveComplexity
