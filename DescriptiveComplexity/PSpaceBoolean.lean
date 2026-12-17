/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.FixedPointPartialMachine
public import DescriptiveComplexity.FixedPointPartialValue
public import DescriptiveComplexity.PSpaceCompl
public import DescriptiveComplexity.SecondOrderMerge
public import DescriptiveComplexity.Decoding
import all DescriptiveComplexity.FixedPointStep
import all DescriptiveComplexity.PSpace
import all DescriptiveComplexity.PSpaceCompl

/-!
# PSPACE is closed under intersection and union

Closure under complement is `PSPACE = coPSPACE`
(`DescriptiveComplexity.PSPACE_eq_coPSPACE`); this file adds the intersection,
and with it the union.

The intersection is proved on the fixed-point side of the capture theorem
FO(≤, PFP) = PSPACE, where it is a product: two inductions run side by side
on the merged block (`DescriptiveComplexity.StepDef.prod`), each reading its
own half. A stage that is stable for one induction stays stable, so the later
of two stable stages is stable for both
(`DescriptiveComplexity.StepDef.pfpHolds_prod`).

The closure properties are stated pointwise
(`DescriptiveComplexity.mem_PSPACE_of_and`,
`DescriptiveComplexity.mem_PSPACE_of_or`,
`DescriptiveComplexity.mem_PSPACE_of_not`): a problem that is, on finite
structures, the conjunction of two problems of PSPACE is in PSPACE.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Function

open Language Structure

/-! ### Two blocks side by side -/

/-- The left block of a merged block, as a vocabulary. -/
def SOBlock.consInl (L : Language.{0, 0}) (B M : SOBlock) :
    L.sum B.lang →ᴸ L.sum (SOBlock.cons B M).lang :=
  LHom.sumMap (LHom.id L) ⟨fun {_} f => isEmptyElim f, fun {_} r => ⟨Sum.inl r.val, r.property⟩⟩

/-- The right block of a merged block, as a vocabulary. -/
def SOBlock.consInr (L : Language.{0, 0}) (B M : SOBlock) :
    L.sum M.lang →ᴸ L.sum (SOBlock.cons B M).lang :=
  LHom.sumMap (LHom.id L) ⟨fun {_} f => isEmptyElim f, fun {_} r => ⟨Sum.inr r.val, r.property⟩⟩

section Cons

variable {L : Language.{0, 0}} {A : Type} (instL : L.Structure A) {B M : SOBlock}

private theorem consInl_isExpansionOn (ρ : B.Assignment A) (μ : M.Assignment A) :
    @LHom.IsExpansionOn _ _ (SOBlock.consInl L B M) A
      (@sumStructure L B.lang A instL (B.structure ρ))
      (@sumStructure L (SOBlock.cons B M).lang A instL
        ((SOBlock.cons B M).structure (consAssign ρ μ))) := by
  let := B.structure ρ
  let := (SOBlock.cons B M).structure (consAssign ρ μ)
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with f | f
    · rfl
    · exact isEmptyElim f
  · intro n r x
    rcases r with r | r <;> rfl

private theorem consInr_isExpansionOn (ρ : B.Assignment A) (μ : M.Assignment A) :
    @LHom.IsExpansionOn _ _ (SOBlock.consInr L B M) A
      (@sumStructure L M.lang A instL (M.structure μ))
      (@sumStructure L (SOBlock.cons B M).lang A instL
        ((SOBlock.cons B M).structure (consAssign ρ μ))) := by
  let := M.structure μ
  let := (SOBlock.cons B M).structure (consAssign ρ μ)
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with f | f
    · rfl
    · exact isEmptyElim f
  · intro n r x
    rcases r with r | r <;> rfl

theorem consAssign_inj {ρ ρ' : B.Assignment A} {μ μ' : M.Assignment A} :
    consAssign ρ μ = consAssign ρ' μ' ↔ ρ = ρ' ∧ μ = μ' :=
  ⟨fun h => ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩,
    fun h => by rw [h.1, h.2]⟩

end Cons

namespace StepDef

variable {L : Language.{0, 0}} (d₁ d₂ : StepDef L)

/-- **Two inductions run side by side**, on the merged block; the output is
the conjunction of the two outputs. -/
def prod : StepDef L where
  B := SOBlock.cons d₁.B d₂.B
  step := fun i =>
    match i with
    | Sum.inl i => (SOBlock.consInl L d₁.B d₂.B).onFormula (d₁.step i)
    | Sum.inr i => (SOBlock.consInr L d₁.B d₂.B).onFormula (d₂.step i)
  out := (SOBlock.consInl L d₁.B d₂.B).onSentence d₁.out ⊓
    (SOBlock.consInr L d₁.B d₂.B).onSentence d₂.out

variable {A : Type} [instL : L.Structure A]

private theorem next_prod (ρ : d₁.B.Assignment A) (μ : d₂.B.Assignment A) :
    (d₁.prod d₂).next (consAssign ρ μ) = consAssign (d₁.next ρ) (d₂.next μ) := by
  funext i x
  let := d₁.B.structure ρ
  let := d₂.B.structure μ
  let := (SOBlock.cons d₁.B d₂.B).structure (consAssign ρ μ)
  have := consInl_isExpansionOn instL ρ μ
  have := consInr_isExpansionOn instL ρ μ
  rcases i with i | i
  · change @Formula.Realize _ A (@sumStructure L (SOBlock.cons d₁.B d₂.B).lang A instL
        ((SOBlock.cons d₁.B d₂.B).structure (consAssign ρ μ))) _
        ((SOBlock.consInl L d₁.B d₂.B).onFormula (d₁.step i)) x =
      @Formula.Realize _ A (@sumStructure L d₁.B.lang A instL (d₁.B.structure ρ)) _
        (d₁.step i) x
    exact propext (LHom.realize_onFormula _ _)
  · change @Formula.Realize _ A (@sumStructure L (SOBlock.cons d₁.B d₂.B).lang A instL
        ((SOBlock.cons d₁.B d₂.B).structure (consAssign ρ μ))) _
        ((SOBlock.consInr L d₁.B d₂.B).onFormula (d₂.step i)) x =
      @Formula.Realize _ A (@sumStructure L d₂.B.lang A instL (d₂.B.structure μ)) _
        (d₂.step i) x
    exact propext (LHom.realize_onFormula _ _)

variable (A) in
private theorem partStage_prod (n : ℕ) :
    (d₁.prod d₂).partStage A n = consAssign (d₁.partStage A n) (d₂.partStage A n) := by
  induction n with
  | zero =>
    funext i
    rcases i with i | i <;> rfl
  | succ n ih => rw [(d₁.prod d₂).partStage_succ, ih, next_prod, d₁.partStage_succ,
      d₂.partStage_succ]

private theorem isFixedPt_prod (ρ : d₁.B.Assignment A) (μ : d₂.B.Assignment A) :
    IsFixedPt (d₁.prod d₂).next (consAssign ρ μ) ↔ IsFixedPt d₁.next ρ ∧ IsFixedPt d₂.next μ := by
  constructor
  · intro h
    have h' : consAssign (d₁.next ρ) (d₂.next μ) = consAssign ρ μ :=
      (next_prod d₁ d₂ ρ μ).symm.trans h
    exact consAssign_inj.mp h'
  · intro h
    exact (next_prod d₁ d₂ ρ μ).trans (consAssign_inj.mpr h)

private theorem realize_out_prod (ρ : d₁.B.Assignment A) (μ : d₂.B.Assignment A) :
    @Sentence.Realize _ A ((d₁.prod d₂).B.structure₁ (L := L) (consAssign ρ μ)) (d₁.prod d₂).out ↔
      @Sentence.Realize _ A (d₁.B.structure₁ (L := L) ρ) d₁.out ∧
        @Sentence.Realize _ A (d₂.B.structure₁ (L := L) μ) d₂.out := by
  refine Iff.trans (@Formula.realize_inf _ A
    (@sumStructure L (SOBlock.cons d₁.B d₂.B).lang A instL
        ((SOBlock.cons d₁.B d₂.B).structure (consAssign ρ μ))) _ _ _ _) (and_congr ?_ ?_)
  · exact @LHom.realize_onSentence _ _ A
      (@sumStructure L d₁.B.lang A instL (d₁.B.structure ρ))
      (@sumStructure L (SOBlock.cons d₁.B d₂.B).lang A instL
        ((SOBlock.cons d₁.B d₂.B).structure (consAssign ρ μ)))
      (SOBlock.consInl L d₁.B d₂.B) (consInl_isExpansionOn instL ρ μ) d₁.out
  · exact @LHom.realize_onSentence _ _ A
      (@sumStructure L d₂.B.lang A instL (d₂.B.structure μ))
      (@sumStructure L (SOBlock.cons d₁.B d₂.B).lang A instL
        ((SOBlock.cons d₁.B d₂.B).structure (consAssign ρ μ)))
      (SOBlock.consInr L d₁.B d₂.B) (consInr_isExpansionOn instL ρ μ) d₂.out

variable (A) in
/-- **Two inductions side by side hold exactly when each does**: a stage that
is stable for one stays so, hence the later of two stable stages is stable for
both. -/
theorem pfpHolds_prod : (d₁.prod d₂).PFPHolds A ↔ d₁.PFPHolds A ∧ d₂.PFPHolds A := by
  constructor
  · rintro ⟨n, hn, hout⟩
    rw [partStage_prod] at hn hout
    have hfix := (isFixedPt_prod d₁ d₂ _ _).mp hn
    have ho := (realize_out_prod d₁ d₂ _ _).mp hout
    exact ⟨⟨n, hfix.1, ho.1⟩, ⟨n, hfix.2, ho.2⟩⟩
  · rintro ⟨⟨n₁, hn₁, ho₁⟩, ⟨n₂, hn₂, ho₂⟩⟩
    have e₁ : d₁.partStage A (max n₁ n₂) = d₁.partStage A n₁ :=
      iterate_eq_of_isFixedPt hn₁ (le_max_left _ _)
    have e₂ : d₂.partStage A (max n₁ n₂) = d₂.partStage A n₂ :=
      iterate_eq_of_isFixedPt hn₂ (le_max_right _ _)
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · rw [partStage_prod, e₁, e₂]
      exact (isFixedPt_prod d₁ d₂ _ _).mpr ⟨hn₁, hn₂⟩
    · rw [partStage_prod, e₁, e₂]
      exact (realize_out_prod d₁ d₂ _ _).mpr ⟨ho₁, ho₂⟩

end StepDef

/-! ### The closure properties -/

section Closure

variable {L : Language.{0, 0}} [L.IsRelational] {P Q R : DecisionProblem L}

/-- **FO(≤, PFP) is closed under intersection.** -/
theorem PFPDefinable.inf (hP : PFPDefinable P) (hQ : PFPDefinable Q) : PFPDefinable (P ⊓ Q) := by
  obtain ⟨d₁, h₁⟩ := hP
  obtain ⟨d₂, h₂⟩ := hQ
  exact ⟨d₁.prod d₂, fun A _ _ _ _ =>
    (and_congr (h₁ A) (h₂ A)).trans (StepDef.pfpHolds_prod d₁ d₂ A).symm⟩

/-- **PSPACE is closed under intersection.** -/
theorem mem_PSPACE_of_and (hP : P ∈ PSPACE) (hQ : Q ∈ PSPACE)
    (h : ∀ (A : Type) [L.Structure A] [Finite A], R A ↔ P A ∧ Q A) : R ∈ PSPACE :=
  (sotcDefinable_congr h).mpr ((pfpDefinable_iff_mem_PSPACE _).mp
    (((pfpDefinable_iff_mem_PSPACE P).mpr hP).inf ((pfpDefinable_iff_mem_PSPACE Q).mpr hQ)))

/-- **PSPACE is closed under union**, being closed under intersection and
complement. -/
theorem mem_PSPACE_of_or (hP : P ∈ PSPACE) (hQ : Q ∈ PSPACE)
    (h : ∀ (A : Type) [L.Structure A] [Finite A], R A ↔ P A ∨ Q A) : R ∈ PSPACE := by
  refine (mem_PSPACE_compl_iff R).mp (mem_PSPACE_of_and (P := Pᶜ) (Q := Qᶜ)
    ((mem_PSPACE_compl_iff P).mpr hP) ((mem_PSPACE_compl_iff Q).mpr hQ) fun A _ _ => ?_)
  exact (not_congr (h A)).trans not_or

/-- PSPACE is closed under complement, pointwise. -/
theorem mem_PSPACE_of_not (hP : P ∈ PSPACE)
    (h : ∀ (A : Type) [L.Structure A] [Finite A], R A ↔ ¬P A) : R ∈ PSPACE :=
  (sotcDefinable_congr h).mpr ((mem_PSPACE_compl_iff P).mpr hP)

end Closure

end DescriptiveComplexity
