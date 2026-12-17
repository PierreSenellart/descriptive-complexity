/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.QuantitativePull
public import DescriptiveComplexity.Counting.SharpP
public import DescriptiveComplexity.Counting.Class
public import DescriptiveComplexity.FixedPointPartialValue
import all DescriptiveComplexity.Counting.Quantitative
import all DescriptiveComplexity.SecondOrderPull
import all DescriptiveComplexity.Counting.Class

/-!
# FPSPACE: quantitative second-order logic over a partial fixed point

The counting counterpart of PSPACE, defined as the library defines FP: by a
quantitative logic and no machine. [Arenas, Muñoz, Riveros
2020][arenas2020descriptive] (Section 4) show that QSO(PFP) – sums and
products, first- and second-order, of formulas of partial fixed-point logic –
captures FPSPACE over ordered structures, the functions computable in
polynomial space, with outputs of up to exponentially many digits. A
second-order product is what reaches such values: a product over the subsets
of the universe of the constant `2` is `2 ^ 2 ^ n`.

## The logic

* `DescriptiveComplexity.QSOTerm`: closed terms built by sums, products,
  second-order sums `ΣX̄` and second-order products `ΠX̄` from the closed terms
  of quantitative first-order logic (`DescriptiveComplexity.QTerm`). The
  first-order sums and products are those of the leaves; the second-order
  binders stand outside them. This is the shape of the terms the capture
  proof builds, and it keeps a term closed, so that pulling one back through
  an interpretation enumerates no tags above the leaves.
* `DescriptiveComplexity.QPFPDef`: a simultaneous first-order induction over
  the ordered expansion (`DescriptiveComplexity.StepDef`), read partially, and
  a term over the expansion by its relation variables. Its value is the term
  read at the value of the iteration
  (`DescriptiveComplexity.StepDef.pfpValue`): the stable stage if there is
  one, the empty assignment otherwise.
* `DescriptiveComplexity.FPSPACEDefinable` and the class
  `DescriptiveComplexity.FPSPACE`.

## What is proved

* **Closure under ordered parsimonious reductions**
  (`DescriptiveComplexity.FPSPACEDefinable.of_orderedParsimonious`): the
  induction is pulled back stage by stage
  (`DescriptiveComplexity.StepDef.pfpValue_pull`), and the term by
  `DescriptiveComplexity.QSOTerm.pull`, a second-order sum over a block
  becoming one over the pulled block, whose assignments correspond bijectively
  (`DescriptiveComplexity.SOBlock.pullAssignEquiv`).
* **`#P ⊆ FPSPACE`** (`DescriptiveComplexity.sharpP_subset_FPSPACE`): a witness
  count is one second-order sum
  (`DescriptiveComplexity.QSOTerm.eval_sosum_ind`), over an induction with no
  variable. With `FP ⊆ #P`, FP is inside FPSPACE as well
  (`DescriptiveComplexity.FP_subset_FPSPACE`). The closure of `#P` under
  truth-table reductions is inside FPSPACE too
  (`DescriptiveComplexity.sharpP_truthTableClosure_subset_FPSPACE`, in
  `DescriptiveComplexity.Counting.CertifiedClosure`).

PSPACE is the nonzero problems of FPSPACE
(`DescriptiveComplexity.mem_PSPACE_iff_exists_FPSPACE_support`, in
`DescriptiveComplexity.Counting.FPSPACESupport`).

Not formalized: the capture theorem, there being no machine here; and the
fragment QFO(PFP),
with first-order sums and products only, which captures the functions of
FPSPACE with polynomially many digits.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Terms with second-order sums and products -/

/-- **A closed term with second-order sums and products**: sums and products
over the assignments of a block of relation variables, of sums and products of
closed terms of quantitative first-order logic. -/
inductive QSOTerm : Language.{0, 0} → Type 1
  /-- A closed first-order term. -/
  | fo {L : Language.{0, 0}} (t : QTerm L Empty) : QSOTerm L
  /-- A sum. -/
  | add {L : Language.{0, 0}} (s t : QSOTerm L) : QSOTerm L
  /-- A product. -/
  | mul {L : Language.{0, 0}} (s t : QSOTerm L) : QSOTerm L
  /-- `ΣX̄. t`: the sum over the assignments of a block. -/
  | sosum {L : Language.{0, 0}} (B : SOBlock) (t : QSOTerm (L.sum B.lang)) : QSOTerm L
  /-- `ΠX̄. t`: the product over the assignments of a block. -/
  | soprod {L : Language.{0, 0}} (B : SOBlock) (t : QSOTerm (L.sum B.lang)) : QSOTerm L

namespace QSOTerm

/-- The value of a term in a structure. -/
noncomputable def eval : ∀ {L : Language.{0, 0}}, QSOTerm L → ∀ (A : Type) [L.Structure A], ℕ
  | _, fo t, A, _ => t.value A
  | _, add s t, A, _ => s.eval A + t.eval A
  | _, mul s t, A, _ => s.eval A * t.eval A
  | L, sosum B t, A, inst =>
      ∑ᶠ ρ : B.Assignment A, @eval (L.sum B.lang) t A (@sumStructure L _ A inst (B.structure ρ))
  | L, soprod B t, A, inst =>
      ∏ᶠ ρ : B.Assignment A, @eval (L.sum B.lang) t A (@sumStructure L _ A inst (B.structure ρ))

/-- **The value of a term is isomorphism-invariant.** -/
theorem eval_equiv : ∀ {L : Language.{0, 0}} (t : QSOTerm L) {A B : Type}
    (iA : L.Structure A) (iB : L.Structure B) (_ : @Language.Equiv L A B iA iB),
    @eval L t A iA = @eval L t B iB
  | _, fo t, A, B, iA, iB, e => by
    have h := QTerm.eval_equiv e t (default : Empty → A)
    exact h.symm.trans (congrArg (t.eval (A := B)) (Subsingleton.elim _ _))
  | _, add s t, _, _, iA, iB, e => by
    rw [eval, eval, eval_equiv s iA iB e, eval_equiv t iA iB e]
  | _, mul s t, _, _, iA, iB, e => by
    rw [eval, eval, eval_equiv s iA iB e, eval_equiv t iA iB e]
  | L, sosum Bk t, A, B, iA, iB, e => by
    rw [eval, eval]
    refine (finsum_congr fun ρ => eval_equiv t _ _ (Bk.extendEquiv e ρ)).trans ?_
    exact finsum_comp_equiv (Bk.mapAssignEquiv e.toEquiv)
      (f := fun ρ' => @eval (L.sum Bk.lang) t B (@sumStructure L _ B iB (Bk.structure ρ')))
  | L, soprod Bk t, A, B, iA, iB, e => by
    rw [eval, eval]
    refine (finprod_congr fun ρ => eval_equiv t _ _ (Bk.extendEquiv e ρ)).trans ?_
    exact finprod_comp_equiv (Bk.mapAssignEquiv e.toEquiv)
      (f := fun ρ' => @eval (L.sum Bk.lang) t B (@sumStructure L _ B iB (Bk.structure ρ')))

/-- Reading a term in a larger vocabulary. -/
def onTerm : ∀ {L L' : Language.{0, 0}}, (L →ᴸ L') → QSOTerm L → QSOTerm L'
  | _, _, Φ, fo t => fo (t.onTerm Φ)
  | _, _, Φ, add s t => add (s.onTerm Φ) (t.onTerm Φ)
  | _, _, Φ, mul s t => mul (s.onTerm Φ) (t.onTerm Φ)
  | _, _, Φ, sosum B t => sosum B (t.onTerm (LHom.sumMap Φ (LHom.id B.lang)))
  | _, _, Φ, soprod B t => soprod B (t.onTerm (LHom.sumMap Φ (LHom.id B.lang)))

theorem eval_onTerm : ∀ {L L' : Language.{0, 0}} (Φ : L →ᴸ L') (t : QSOTerm L) {A : Type}
    (iA : L.Structure A) (iA' : L'.Structure A) (_ : Φ.IsExpansionOn A),
    @eval L' (t.onTerm Φ) A iA' = @eval L t A iA
  | _, _, Φ, fo t, A, iA, iA', h => QTerm.eval_onTerm Φ t (default : Empty → A)
  | _, _, Φ, add s t, _, iA, iA', h => by
    rw [onTerm, eval, eval, eval_onTerm Φ s iA iA' h, eval_onTerm Φ t iA iA' h]
  | _, _, Φ, mul s t, _, iA, iA', h => by
    rw [onTerm, eval, eval, eval_onTerm Φ s iA iA' h, eval_onTerm Φ t iA iA' h]
  | L, L', Φ, sosum B t, A, iA, iA', h => by
    rw [onTerm, eval, eval]
    refine finsum_congr fun ρ => ?_
    let := B.structure ρ
    exact eval_onTerm (LHom.sumMap Φ (LHom.id B.lang)) t _ _ inferInstance
  | L, L', Φ, soprod B t, A, iA, iA', h => by
    rw [onTerm, eval, eval]
    refine finprod_congr fun ρ => ?_
    let := B.structure ρ
    exact eval_onTerm (LHom.sumMap Φ (LHom.id B.lang)) t _ _ inferInstance

open Classical in
/-- **A witness count is a second-order sum**: of the term worth `1` where the
kernel holds. -/
theorem eval_sosum_ind {L : Language.{0, 0}} (B : SOBlock) (φ : (L.sum B.lang).Sentence)
    (A : Type) [L.Structure A] [Finite A] :
    (sosum B (fo (.ind φ))).eval A = witnessCount B φ A := by
  let : Fintype (B.Assignment A) := Fintype.ofFinite _
  rw [eval, witnessCount, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [eval, QTerm.value, QTerm.eval]
  exact (Finset.card_filter _ _).symm

section Pull

variable {Tag : Type} [Finite Tag] {d : ℕ}

/-- **The pullback of a term through an interpretation**: a first-order term
is pulled back as such, and a second-order sum or product becomes one over the
pulled block. -/
noncomputable def pull : ∀ {L₂ : Language.{0, 0}} [L₂.IsRelational], QSOTerm L₂ →
    ∀ {L₁ : Language.{0, 0}}, FOInterpretation L₁ L₂ Tag d → QSOTerm L₁
  | _, _, fo t, _, I => fo ((t.pull I Empty.elim).relabel fun p : Empty × Fin d => p.1)
  | _, _, add s t, _, I => add (s.pull I) (t.pull I)
  | _, _, mul s t, _, I => mul (s.pull I) (t.pull I)
  | _, _, sosum B t, _, I => sosum (B.pull Tag d) (t.pull (I.extendSO B))
  | _, _, soprod B t, _, I => soprod (B.pull Tag d) (t.pull (I.extendSO B))

/-- **A pulled-back term has, in the source structure, the value of the term
in the interpreted structure.** -/
theorem eval_pull : ∀ {L₂ : Language.{0, 0}} [L₂.IsRelational] (t : QSOTerm L₂)
    {L₁ : Language.{0, 0}} (I : FOInterpretation L₁ L₂ Tag d) {A : Type} [Finite A]
    (iA : L₁.Structure A),
    @eval L₁ (t.pull I) A iA = @eval L₂ t (I.Map A) (I.mapStructure A)
  | _, _, fo t, _, I, A, _, iA => by
    rw [pull, eval, eval, QTerm.value, QTerm.value, QTerm.eval_relabel, QTerm.eval_pull]
    exact congrArg (t.eval (A := I.Map A)) (Subsingleton.elim _ _)
  | _, _, add s t, _, I, _, _, iA => by
    rw [pull, eval, eval, eval_pull s I iA, eval_pull t I iA]
  | _, _, mul s t, _, I, _, _, iA => by
    rw [pull, eval, eval, eval_pull s I iA, eval_pull t I iA]
  | L₂, _, sosum B t, L₁, I, A, _, iA => by
    rw [pull, eval, eval]
    refine Eq.trans ?_ (finsum_comp_equiv (B.pullAssignEquiv Tag d A).symm
      (f := fun ρ : B.Assignment (Tag × (Fin d → A)) => @eval (L₂.sum B.lang) t (I.Map A)
        (@sumStructure L₂ _ (I.Map A) (I.mapStructure A) (B.structure ρ))))
    refine finsum_congr fun σ => ?_
    refine (eval_pull t (I.extendSO B) _).trans ?_
    have hσ : B.pullAssign (B.mergeAssign σ) = σ := B.pullAssign_mergeAssign σ
    have e := I.extendSOEquiv B A (B.mergeAssign σ)
    rw [hσ] at e
    exact eval_equiv t _ _ e
  | L₂, _, soprod B t, L₁, I, A, _, iA => by
    rw [pull, eval, eval]
    refine Eq.trans ?_ (finprod_comp_equiv (B.pullAssignEquiv Tag d A).symm
      (f := fun ρ : B.Assignment (Tag × (Fin d → A)) => @eval (L₂.sum B.lang) t (I.Map A)
        (@sumStructure L₂ _ (I.Map A) (I.mapStructure A) (B.structure ρ))))
    refine finprod_congr fun σ => ?_
    refine (eval_pull t (I.extendSO B) _).trans ?_
    have hσ : B.pullAssign (B.mergeAssign σ) = σ := B.pullAssign_mergeAssign σ
    have e := I.extendSOEquiv B A (B.mergeAssign σ)
    rw [hσ] at e
    exact eval_equiv t _ _ e

end Pull

end QSOTerm

/-! ### Definitions, and the class -/

/-- **A definition in QSO(PFP)**: a simultaneous first-order induction over
the ordered expansion, read partially, and a term with second-order sums and
products over the expansion by its relation variables. The output sentence of
the induction is not read. -/
structure QPFPDef (L : Language.{0, 0}) : Type 1 where
  /-- The induction. -/
  step : StepDef (L.sum Language.order)
  /-- The quantitative output. -/
  out : QSOTerm ((L.sum Language.order).sum step.B.lang)

/-- The value of a definition on an ordered structure: the output, read at the
value of the partial iteration. -/
noncomputable def QPFPDef.value {L : Language.{0, 0}} (d : QPFPDef L) (A : Type)
    [L.Structure A] [LinearOrder A] : ℕ :=
  @QSOTerm.eval ((L.sum Language.order).sum d.step.B.lang) d.out A
    (@sumStructure _ _ A _ (d.step.B.structure (d.step.pfpValue A)))

section Definable

variable {L : Language.{0, 0}} [L.IsRelational]

/-- A counting problem is **in FPSPACE** when, on nonempty finite structures,
it is the value of a definition in QSO(PFP), whatever the linear order
([Arenas, Muñoz, Riveros 2020][arenas2020descriptive], Section 4). -/
def FPSPACEDefinable (C : CountingProblem L) : Prop :=
  ∃ d : QPFPDef L, ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
    C A = d.value A

theorem fpspaceDefinable_congr {C C' : CountingProblem L}
    (h : ∀ (A : Type) [L.Structure A] [Finite A], C A = C' A) (hC : FPSPACEDefinable C) :
    FPSPACEDefinable C' := by
  obtain ⟨d, hd⟩ := hC
  exact ⟨d, fun A _ _ _ _ => (h A).symm.trans (hd A)⟩

variable {L' : Language.{0, 0}} [L'.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L'}

/-- **FPSPACE is closed under ordered parsimonious reductions**: the induction
and the term are both pulled back through the interpretation. -/
theorem FPSPACEDefinable.of_orderedParsimonious (f : C ≤ᵖ[≤] D) (h : FPSPACEDefinable D) :
    FPSPACEDefinable C := by
  obtain ⟨d, hd⟩ := h
  let := f.tagFinite
  let := f.tagNonempty
  let : LinearOrder f.Tag := finiteLinearOrder f.Tag
  refine ⟨⟨d.step.pull f.toInterpretation.ordExtend,
    d.out.pull (f.toInterpretation.ordExtend.extendSO d.step.B)⟩, ?_⟩
  intro A _ _ _ _
  let := f.toInterpretation.mapLinearOrder A
  have := f.toInterpretation.map_finite A
  have := f.toInterpretation.map_nonempty A
  refine (f.correct A).trans ((hd (f.toInterpretation.Map A)).trans ?_)
  rw [QPFPDef.value, QPFPDef.value,
    d.step.pfpValue_map (f.toInterpretation.ordExtendLEquiv A)]
  change _ = @QSOTerm.eval _ (d.out.pull (f.toInterpretation.ordExtend.extendSO d.step.B)) A
    (@sumStructure _ _ A _ ((d.step.B.pull f.Tag f.dim).structure
      ((d.step.pull f.toInterpretation.ordExtend).pfpValue A)))
  rw [StepDef.pfpValue_pull f.toInterpretation.ordExtend d.step A]
  refine Eq.symm ((QSOTerm.eval_pull d.out
    (f.toInterpretation.ordExtend.extendSO d.step.B) _).trans ?_)
  exact (QSOTerm.eval_equiv d.out _ _ (f.toInterpretation.ordExtend.extendSOEquiv d.step.B A
      (d.step.pfpValue (f.toInterpretation.ordExtend.Map A)))).trans
    (QSOTerm.eval_equiv d.out _ _ (d.step.B.extendEquiv
      (f.toInterpretation.ordExtendLEquiv A)
      (d.step.pfpValue (f.toInterpretation.ordExtend.Map A))))

end Definable

/-- **The class FPSPACE** of the counting problems definable in QSO(PFP). -/
noncomputable def FPSPACE : CountingClass :=
  .ofMem (fun C => FPSPACEDefinable C)
    (fun f h => h.of_orderedParsimonious f)
    (fun h => ⟨fpspaceDefinable_congr h, fpspaceDefinable_congr fun A _ _ => (h A).symm⟩)

/-- **A problem of `#P` is definable in QSO(PFP)**: by one second-order sum,
over an induction with no variable. -/
theorem SharpPDefinable.fpspaceDefinable {L : Language.{0, 0}} [L.IsRelational]
    {C : CountingProblem L} (h : SharpPDefinable C) : FPSPACEDefinable C := by
  obtain ⟨B, φ, hφ⟩ := h
  refine ⟨⟨⟨SOBlock.trivial, fun i => (i : Empty).elim, ⊤⟩,
    (QSOTerm.sosum B (.fo (.ind φ))).onTerm LHom.sumInl⟩, fun A _ _ _ _ => ?_⟩
  rw [hφ A, QPFPDef.value]
  refine Eq.symm ((QSOTerm.eval_onTerm LHom.sumInl _ _ _ inferInstance).trans ?_)
  exact QSOTerm.eval_sosum_ind B φ A

/-- **`#P ⊆ FPSPACE`.** -/
theorem sharpP_subset_FPSPACE : SharpP ⊆ FPSPACE :=
  fun _ _ C h => ((mem_sharpP_iff C).mp h).fpspaceDefinable

end DescriptiveComplexity
