/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.CertifiedSharpP
public import DescriptiveComplexity.FixedPointReduction
public import DescriptiveComplexity.FixedPointReductionComposition
public import DescriptiveComplexity.SecondOrderRelPull
import all DescriptiveComplexity.Counting.Digits.NormalForm
import all DescriptiveComplexity.Counting.FPSPACESupport
import all DescriptiveComplexity.PSpaceCompl
import all DescriptiveComplexity.FixedPoint
import all DescriptiveComplexity.Counting.Quantitative

/-!
# Certified problems are closed under truth-table reductions

**The theorem**: a problem truth-table reducible to a problem of `#P` is
certified, hence in FPSPACE
(`DescriptiveComplexity.sharpP_truthTableClosure_subset_FPSPACE`).

## The construction

A truth-table reduction is a chain of rounds of queries and of relativized
parsimonious reductions (`DescriptiveComplexity.TruthTableReducible`), and the
certified problems are closed under both.

* **A round of queries** (`DescriptiveComplexity.CertDef.ofTruthTableStep`):
  the certificate of the source holds, for every query family, the target's
  certificate block pulled back through the query, with the parameters as
  further arguments (`DescriptiveComplexity.stepBlock`). The check asks, at
  every tuple of parameters, the target's check at the composite of the query
  with a *slice* reading the pulled variables at the marked parameters
  (`DescriptiveComplexity.stepK`, `DescriptiveComplexity.stepChk`); it is in
  PSPACE because PSPACE is closed under "for every tuple of parameters"
  (`DescriptiveComplexity.DecisionProblem.forallParams_mem_PSPACE`, by
  `DescriptiveComplexity.StepDef.decideParamAll`) and under finite
  conjunctions. The output is the post-processing of the round, read on the
  digits of the target's output at the composites
  (`DescriptiveComplexity.stepOut`), a definition in QFO(LFP) by
  `DescriptiveComplexity.exists_qlfpDef_of_ans`.
* **A parsimonious step** (`DescriptiveComplexity.CertDef.ofRelParsimonious`):
  the same with no parameters and no post-processing.

In both, the composite at an instance is the query's instance with the
target's certificate read off the source's
(`DescriptiveComplexity.stepKEquiv`, `DescriptiveComplexity.parsKEquiv`), and
the source's certificate is the target's, transferred to the base
(`DescriptiveComplexity.stepCert`, `DescriptiveComplexity.parsCert`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

open Function (IsFixedPt)

variable {L : Language.{0, 0}} [L.IsRelational]

/-! ### Every tuple of parameters -/

section Forall

variable {k : ℕ}

/-- An isomorphism of ordered structures, extended by the marks of a tuple and
of its image. -/
def paramEquiv {M N : Type} {iM : (L.sum Language.order).Structure M}
    {iN : (L.sum Language.order).Structure N} (e : @Language.Equiv (L.sum Language.order) M N iM iN)
    (c : Fin k → M) :
    @Language.Equiv (paramVocab L k) M N
      (@sumStructure (L.sum Language.order) (paramLang k) M iM (paramStructure c))
      (@sumStructure (L.sum Language.order) (paramLang k) N iN (paramStructure fun j => e (c j))) :=
  letI := iM
  letI := iN
  letI := @sumStructure (L.sum Language.order) (paramLang k) M iM (paramStructure c)
  letI := @sumStructure (L.sum Language.order) (paramLang k) N iN
    (paramStructure fun j => e (c j))
  { toEquiv := e.toEquiv
    map_fun' := fun {_} f _ => isEmptyElim f
    map_rel' := fun {n} r x => by
      rcases r with r | r
      · exact e.map_rel r x
      · cases r with
        | mark j => exact e.injective.eq_iff }

/-- A problem over the marked vocabulary, transported along an isomorphism of
the ordered base. -/
theorem holds_paramEquiv (Q : DecisionProblem (paramVocab L k)) {M N : Type}
    {iM : (L.sum Language.order).Structure M} {iN : (L.sum Language.order).Structure N}
    (e : @Language.Equiv (L.sum Language.order) M N iM iN) (c : Fin k → M) :
    @DecisionProblem.Holds _ _ Q M
        (@sumStructure (L.sum Language.order) (paramLang k) M iM (paramStructure c)) ↔
      @DecisionProblem.Holds _ _ Q N
        (@sumStructure (L.sum Language.order) (paramLang k) N iN
          (paramStructure fun j => e (c j))) :=
  @DecisionProblem.iso_invariant _ _ Q M N
    (@sumStructure (L.sum Language.order) (paramLang k) M iM (paramStructure c))
    (@sumStructure (L.sum Language.order) (paramLang k) N iN (paramStructure fun j => e (c j)))
    (paramEquiv e c)

/-- **The problem "the order symbol is a linear order, and `Q` holds at every
tuple of parameters".** -/
def DecisionProblem.forallParams (Q : DecisionProblem (paramVocab L k)) :
    DecisionProblem (L.sum Language.order) where
  Holds A inst := IsLinOrd (@ordSymRel L A inst) ∧
    ∀ c : Fin k → A, @DecisionProblem.Holds _ _ Q A
      (@sumStructure (L.sum Language.order) (paramLang k) A inst (paramStructure c))
  iso_invariant := fun {M N} iM iN e => by
    have hle : ∀ a b : M, @ordSymRel L M iM a b ↔ @ordSymRel L N iN (e a) (e b) := by
      intro a b
      have h := e.map_rel (ordLeSym L) ![a, b]
      exact h.symm.trans (iff_of_eq (congrArg (@RelMap _ N iN 2 (ordLeSym L))
        (funext fun i => by fin_cases i <;> rfl)))
    refine and_congr ⟨IsLinOrd.of_equiv e.toEquiv hle,
      IsLinOrd.of_equiv e.toEquiv.symm fun a b => ?_⟩ ⟨fun h c => ?_, fun h c => ?_⟩
    · have := hle (e.symm a) (e.symm b)
      simp only [Language.Equiv.apply_symm_apply] at this
      exact this.symm
    · have := (holds_paramEquiv Q e (fun j => e.symm (c j))).mp (h _)
      refine (iff_of_eq (congrArg (fun c' => @DecisionProblem.Holds _ _ Q N
        (@sumStructure (L.sum Language.order) (paramLang k) N iN (paramStructure c')))
        (funext fun j => (e.apply_symm_apply (c j))))).mp this
    · exact (holds_paramEquiv Q e c).mpr (h _)

/-- The identity, as an isomorphism between a structure over the ordered
vocabulary and the ordered structure of its order symbol, when that is a
linear order. -/
def ordSymEquiv (A : Type) (inst : (L.sum Language.order).Structure A)
    (h : IsLinOrd (@ordSymRel L A inst)) :
    letI : LinearOrder A := h.toLinearOrder
    @Language.Equiv (L.sum Language.order) A A inst
      (@sumOrderStructure L A ((LHom.sumInl : L →ᴸ L.sum Language.order).reduct A) _) :=
  letI : LinearOrder A := h.toLinearOrder
  @Language.Equiv.mk (L.sum Language.order) A A inst
    (@sumOrderStructure L A ((LHom.sumInl : L →ᴸ L.sum Language.order).reduct A) _)
    (Equiv.refl A) (fun {_} f _ => isEmptyElim f) fun {n} r x => by
      rcases r with r | r
      · exact Iff.rfl
      · cases r
        have hx : x = ![x 0, x 1] := by
          funext i
          fin_cases i <;> rfl
        change (x 0 ≤ x 1) ↔ @RelMap _ A inst 2 (ordLeSym L) x
        rw [hx]
        exact Iff.rfl

/-- **"For every tuple of parameters" keeps a problem in PSPACE**: the
decided composite of the problem and its complement is run at every tuple at
once, the order being read from the order symbol. -/
theorem DecisionProblem.forallParams_mem_PSPACE {Q : DecisionProblem (paramVocab L k)}
    (hQ : Q ∈ PSPACE) : Q.forallParams ∈ PSPACE := by
  obtain ⟨dQ, hdQ⟩ := pfpDefinable_of_mem_PSPACE hQ
  obtain ⟨dQ', hdQ'⟩ := pfpDefinable_of_mem_PSPACE ((mem_PSPACE_compl_iff _).mpr hQ)
  refine mem_PSPACE_of_pfpDefinable ⟨(dQ.decideParamAll dQ').onLHom LHom.sumInl,
    fun A inst _ _ _ => ?_⟩
  rw [StepDef.pfpHolds_onLHom _ _ inst (sumOrderStructure (L.sum Language.order) A)
    (@LHom.sumInl_isExpansionOn _ _ A inst (orderStructure (M := A)))]
  by_cases hlin : IsLinOrd (@ordSymRel L A inst)
  · let ord : LinearOrder A := hlin.toLinearOrder
    let instL : L.Structure A := (LHom.sumInl : L →ᴸ L.sum Language.order).reduct A
    have hiso := @StepDef.pfpHolds_iso _ (dQ.decideParamAll dQ') A A inst
      (@sumOrderStructure L A instL _) (ordSymEquiv A inst hlin)
    rw [hiso]
    have hdec : StepDef.ParamDecides dQ dQ' A fun c =>
        @DecisionProblem.Holds _ _ Q A (paramVocabStructure c) :=
      ⟨fun c => (@hdQ A (paramVocabStructure (L := L) c) _ _ _).symm,
        fun c => (@hdQ' A (paramVocabStructure (L := L) c) _ _ _).symm⟩
    rw [StepDef.decideParamAll_pfpHolds hdec]
    refine ⟨fun h c => ?_, fun h => ⟨hlin, fun c => ?_⟩⟩
    · exact (holds_paramEquiv Q (ordSymEquiv A inst hlin) c).mp (h.2 c)
    · exact (holds_paramEquiv Q (ordSymEquiv A inst hlin) c).mpr (h c)
  · refine ⟨fun h => absurd h.1 hlin, fun h => ?_⟩
    exfalso
    obtain ⟨n, -, ho⟩ := h
    refine hlin ((realize_ordLinS A).mp ?_)
    let σ := (dQ.decideParamAll dQ').partStage A n
    let := (decBlock dQ.B dQ'.B k).structure₁ (L := L.sum Language.order) σ
    have h1 := Formula.realize_inf.mp ho
    exact (@LHom.realize_onSentence _ _ A inst _ LHom.sumInl
      (@LHom.sumInl_isExpansionOn _ _ A inst ((decBlock dQ.B dQ'.B k).structure σ)) _).mp h1.1

end Forall

/-! ### Finitely many problems at once -/

section Finite

/-- The conjunction of a family of problems. -/
def DecisionProblem.piAll {ι : Type} (P : ι → DecisionProblem L) : DecisionProblem L where
  Holds A inst := ∀ i, @DecisionProblem.Holds _ _ (P i) A inst
  iso_invariant := fun e => forall_congr' fun i => (P i).iso_invariant e

/-- The conjunction of the problems of a list. -/
def DecisionProblem.listAll {ι : Type} (P : ι → DecisionProblem L) (l : List ι) :
    DecisionProblem L where
  Holds A inst := ∀ i ∈ l, @DecisionProblem.Holds _ _ (P i) A inst
  iso_invariant := fun e => forall_congr' fun i => forall_congr' fun _ => (P i).iso_invariant e

theorem DecisionProblem.listAll_mem_PSPACE {ι : Type} (P : ι → DecisionProblem L)
    (h : ∀ i, P i ∈ PSPACE) : ∀ l : List ι, DecisionProblem.listAll P l ∈ PSPACE
  | [] => by
    refine (sotcDefinable_congr fun A _ _ => ?_).mp (ofSentence_mem_PSPACE (L := L) ⊤)
    exact ⟨fun _ i hi => absurd hi (List.not_mem_nil), fun _ => Formula.realize_top.mpr trivial⟩
  | i :: l => mem_PSPACE_of_and (h i) (DecisionProblem.listAll_mem_PSPACE P h l) fun A _ _ =>
      List.forall_mem_cons

/-- **A finite conjunction of problems of PSPACE is in PSPACE.** -/
theorem DecisionProblem.piAll_mem_PSPACE {ι : Type} [Finite ι] (P : ι → DecisionProblem L)
    (h : ∀ i, P i ∈ PSPACE) : DecisionProblem.piAll P ∈ PSPACE := by
  let := Fintype.ofFinite ι
  refine (sotcDefinable_congr fun A _ _ => ?_).mp
    (DecisionProblem.listAll_mem_PSPACE P h Finset.univ.toList)
  exact ⟨fun h' i => h' i (Finset.mem_toList.mpr (Finset.mem_univ i)), fun h' i _ => h' i⟩

end Finite

/-! ### The ordered certificate vocabulary, the order outermost -/

section OrdToCert

variable (L) (B : SOBlock)

/-- The certificate vocabulary with the order outermost, read in the
certificate vocabulary. -/
def ordToCert : (L.sum B.lang).sum Language.order →ᴸ certVocab L B where
  onFunction := fun {_} f => isEmptyElim f
  onRelation := fun {_} r =>
    match r with
    | Sum.inl (Sum.inl s) => Sum.inl (Sum.inl s)
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr r => Sum.inl (Sum.inr r)

variable {L B}

/-- The structure of the order-outermost vocabulary at an ordered instance with
a certificate. -/
@[instance_reducible]
def ordCertInst {A : Type} [L.Structure A] [LinearOrder A] (σ : B.Assignment A) :
    ((L.sum B.lang).sum Language.order).Structure A :=
  @sumOrderStructure (L.sum B.lang) A (B.structure₁ (L := L) σ) _

theorem ordToCert_isExpansionOn {A : Type} [L.Structure A] [LinearOrder A] (σ : B.Assignment A) :
    @LHom.IsExpansionOn _ _ (ordToCert L B) A (ordCertInst σ) (certInst σ) :=
  @LHom.IsExpansionOn.mk _ _ (ordToCert L B) A (ordCertInst σ) (certInst σ)
    (fun {_} f _ => isEmptyElim f) fun {n} r x => by
      rcases r with (r | r) | r <;> rfl

end OrdToCert

/-! ### A definition in QFO(LFP), its base read in a larger vocabulary -/

section LiftBase

variable {L₁ L₂ X : Language.{0, 0}}

/-- A definition over a base expanded by `X`, the base read in a larger
vocabulary. -/
noncomputable def QLFPDef.liftBase (Φ : L₁ →ᴸ L₂) (q : QLFPDef (L₁.sum X)) :
    QLFPDef (L₂.sum X) where
  B := q.B
  k := q.k
  rules := q.rules.map (HornClause.onLang
    (LHom.sumMap (LHom.sumMap Φ (LHom.id X)) (LHom.id Language.order)))
  out := q.out.onLHom (LHom.sumMap
    (LHom.sumMap (LHom.sumMap Φ (LHom.id X)) (LHom.id Language.order)) (LHom.id q.B.lang))

/-- The value of the lifted definition. -/
theorem QLFPDef.value_liftBase (Φ : L₁ →ᴸ L₂) (q : QLFPDef (L₁.sum X)) {A : Type}
    (i₁ : L₁.Structure A) [i₂ : L₂.Structure A] [X.Structure A] [LinearOrder A]
    (hexp : @LHom.IsExpansionOn _ _ Φ A i₁ i₂) :
    (q.liftBase Φ).value A = @QLFPDef.value _ q A (@sumStructure L₁ X A i₁ _) _ := by
  let := i₁
  let := hexp
  have hl : @lfpAssign _ q.B q.k A _ (q.rules.map (HornClause.onLang
      (LHom.sumMap (LHom.sumMap Φ (LHom.id X)) (LHom.id Language.order)))) =
      lfpAssign q.rules :=
    lfpAssign_onLang (LHom.sumMap (LHom.sumMap Φ (LHom.id X)) (LHom.id Language.order)) q.rules
  change @QTerm.eval _ A (@sumStructure _ _ A _ (q.B.structure (@lfpAssign _ q.B q.k A _
    (q.rules.map (HornClause.onLang
      (LHom.sumMap (LHom.sumMap Φ (LHom.id X)) (LHom.id Language.order))))))) _
    (q.out.onLHom (LHom.sumMap
      (LHom.sumMap (LHom.sumMap Φ (LHom.id X)) (LHom.id Language.order)) (LHom.id q.B.lang)))
    default = @QTerm.eval _ A (@sumStructure _ _ A (@sumOrderStructure (L₁.sum X) A
      (@sumStructure L₁ X A i₁ _) _) (q.B.structure (lfpAssign q.rules))) _ q.out default
  rw [hl]
  let := q.B.structure (lfpAssign (A := A) q.rules)
  exact QTerm.eval_onLHom _ q.out default

end LiftBase

/-! ### The value of a definition, read along the order symbol -/

section SymValue

variable {B : SOBlock} (q : QLFPDef (L.sum B.lang))

/-- The value of a definition at an explicit structure of its ordered
vocabulary. -/
noncomputable def QLFPDef.valueAt {A : Type} (S : ((L.sum B.lang).sum Language.order).Structure A) :
    ℕ :=
  @QTerm.eval _ A (@sumStructure _ _ A S (q.B.structure (@lfpAssign _ _ _ A S q.rules))) _
    q.out default

omit [L.IsRelational] in
theorem QLFPDef.value_eq_valueAt {A : Type} [L.Structure A] [B.lang.Structure A]
    [LinearOrder A] : q.value A = q.valueAt (sumOrderStructure (L.sum B.lang) A) :=
  rfl

/-- The isomorphism of the reducts along a vocabulary map. -/
def reductEquiv' {F F' : Language.{0, 0}} (φ : F →ᴸ F') {M N : Type} [F'.Structure M]
    [F'.Structure N] (e : M ≃[F'] N) :
    @Language.Equiv F M N (φ.reduct M) (φ.reduct N) :=
  @Language.Equiv.mk F M N (φ.reduct M) (φ.reduct N) e.toEquiv
    (fun {_} f x => e.map_fun (φ.onFunction f) x) fun {_} r x => e.map_rel (φ.onRelation r) x

omit [L.IsRelational] in
/-- The value at a structure is isomorphism-invariant. -/
theorem QLFPDef.valueAt_equiv {M N : Type} {SM : ((L.sum B.lang).sum Language.order).Structure M}
    {SN : ((L.sum B.lang).sum Language.order).Structure N}
    (e : @Language.Equiv ((L.sum B.lang).sum Language.order) M N SM SN) :
    q.valueAt SM = q.valueAt SN := by
  unfold QLFPDef.valueAt
  let := SM
  let := SN
  rw [lfpAssign_map e q.rules]
  have h := @QTerm.eval_equiv _ M N
    (@sumStructure _ _ M SM (q.B.structure (lfpAssign (A := M) q.rules)))
    (@sumStructure _ _ N SN (q.B.structure (q.B.mapAssign e.toEquiv (lfpAssign (A := M) q.rules))))
    (q.B.extendEquiv' e (lfpAssign (A := M) q.rules)) Empty q.out default
  exact h.symm.trans (congrArg _ (Subsingleton.elim _ _))

/-- **The value of a definition read along the order symbol**, as a counting
problem over the certificate vocabulary. -/
noncomputable def QLFPDef.symProblem : CountingProblem (certVocab L B) where
  Count A inst := q.valueAt (@LHom.reduct _ _ (ordToCert L B) A inst)
  iso_invariant := fun {M N} iM iN e => by
    let := iM
    let := iN
    exact q.valueAt_equiv (reductEquiv' (ordToCert L B) e)

/-- At an ordered instance with a certificate, the problem reads the value. -/
theorem QLFPDef.symProblem_apply {A : Type} [L.Structure A] [LinearOrder A] (σ : B.Assignment A) :
    @CountingProblem.Count _ _ q.symProblem A (certInst σ) =
      @QLFPDef.value _ q A (B.structure₁ (L := L) σ) _ := by
  change q.valueAt (@LHom.reduct _ _ (ordToCert L B) A (certInst σ)) = q.valueAt (ordCertInst σ)
  exact q.valueAt_equiv (@Language.Equiv.mk _ A A (@LHom.reduct _ _ (ordToCert L B) A (certInst σ))
    (ordCertInst σ) (Equiv.refl A) (fun {_} f _ => isEmptyElim f) fun {n} r x => by
      rcases r with (r | r) | r <;> exact Iff.rfl)

/-- The vocabulary map substituting the order symbol for the order of the
expansion. -/
def ordToCertExp (B : SOBlock) :
    (L.sum B.lang).sum Language.order →ᴸ (certVocab L B).sum Language.order :=
  LHom.sumInl.comp (ordToCert L B)

/-- **The problem reading a definition along the order symbol is in FP.** -/
theorem QLFPDef.symProblem_mem_FP : q.symProblem ∈ FP := by
  refine ⟨⟨q.B, q.k, q.rules.map (HornClause.onLang (ordToCertExp (L := L) B)),
    q.out.onLHom (LHom.sumMap (ordToCertExp (L := L) B) (LHom.id q.B.lang))⟩,
    fun A inst _ _ _ => ?_⟩
  let S' := sumOrderStructure (certVocab L B) A
  let S : ((L.sum B.lang).sum Language.order).Structure A := @LHom.reduct _ _ (ordToCert L B) A inst
  have hexp : @LHom.IsExpansionOn _ _ (ordToCertExp (L := L) B) A S S' :=
    @LHom.IsExpansionOn.mk _ _ (ordToCertExp (L := L) B) A S S' (fun {_} f _ => isEmptyElim f)
      fun {_} _ _ => rfl
  have hl : @lfpAssign _ q.B q.k A S' (q.rules.map (HornClause.onLang (ordToCertExp (L := L) B))) =
      @lfpAssign _ q.B q.k A S q.rules :=
    @lfpAssign_onLang _ _ _ _ A S S' (ordToCertExp (L := L) B) hexp q.rules
  change q.valueAt S = @QTerm.eval _ A (@sumStructure _ _ A S' (q.B.structure
    (@lfpAssign _ q.B q.k A S' (q.rules.map (HornClause.onLang (ordToCertExp (L := L) B)))))) _
    (q.out.onLHom (LHom.sumMap (ordToCertExp (L := L) B) (LHom.id q.B.lang))) default
  rw [hl]
  unfold QLFPDef.valueAt
  let := S
  let := q.B.structure (@lfpAssign _ q.B q.k A S q.rules)
  let := hexp
  exact (QTerm.eval_onLHom (LHom.sumMap (ordToCertExp (L := L) B) (LHom.id q.B.lang)) q.out
    default).symm

end SymValue

/-! ### A problem read through a relativized interpretation -/

/-- A decision problem, read through a relativized interpretation. -/
def DecisionProblem.pullRel {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {Tag : Type} {dm : ℕ} (Q : DecisionProblem L₂) (I : RelFOInterpretation L₁ L₂ Tag dm) :
    DecisionProblem L₁ where
  Holds A _ := Q (I.MapRel A)
  iso_invariant := fun e => Q.iso_invariant (I.mapRelLEquiv e)

/-! ### A round of queries, certified -/

section Step

variable {L'' : Language.{0, 0}} [L''.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L''} (s : TruthTableStep C D) (cd : CertDef D)

attribute [local instance] TruthTableStep.tagFinite TruthTableStep.ιFinite

/-- The certificate block of the source: for each query family, the
certificate block of the target pulled back through the query, each variable
taking the parameters as further arguments. -/
def stepBlock : SOBlock where
  ι := Σ i : s.ι, (cd.B.pull (s.Tag i) (s.dim i)).ι
  arity := fun p => (cd.B.pull (s.Tag p.1) (s.dim p.1)).arity p.2 + s.k

/-- The base vocabulary with the source's certificate. -/
abbrev stepBase : Language.{0, 0} := L.sum (stepBlock s cd).lang

/-- The ordered base with parameters, inside the certified one. -/
def stepLift : (L.sum Language.order).sum (paramLang s.k) →ᴸ paramVocab (stepBase s cd) s.k :=
  LHom.sumMap (LHom.sumMap LHom.sumInl (LHom.id Language.order)) (LHom.id (paramLang s.k))

/-- The ordered base, inside the certified one with parameters. -/
def stepOrd : L.sum Language.order →ᴸ paramVocab (stepBase s cd) s.k :=
  LHom.sumInl.comp (LHom.sumMap LHom.sumInl (LHom.id Language.order))

/-- A certificate variable of the source. -/
def stepSym (i : s.ι) (q : (cd.B.pull (s.Tag i) (s.dim i)).ι) :
    ((stepBase s cd).sum Language.order).Relations
      ((cd.B.pull (s.Tag i) (s.dim i)).arity q + s.k) :=
  Sum.inl (Sum.inr ⟨⟨i, q⟩, rfl⟩)

/-- The query, over the certified vocabulary, with the lexicographic order on
its points. -/
noncomputable def stepQuery (i : s.ι) :
    RelFOInterpretation (paramVocab (stepBase s cd) s.k) (L''.sum Language.order) (s.Tag i)
      (s.dim i) :=
  letI : LinearOrder (s.Tag i) := finiteLinearOrder (s.Tag i)
  (RelFOInterpretation.liftSource (stepLift s cd) (s.query i)).ordExtendSrc (stepOrd s cd)

/-- The query with the target's certificate: the certificate block pulled
back. -/
noncomputable def stepQueryCert (i : s.ι) :
    RelFOInterpretation
      ((paramVocab (stepBase s cd) s.k).sum (cd.B.pull (s.Tag i) (s.dim i)).lang)
      (certVocab L'' cd.B) (s.Tag i) (s.dim i) :=
  (stepQuery s cd i).extendSORel cd.B

/-- **The slice**: the interpretation of the certified vocabulary with the
pulled certificate block of a query family, reading each pulled variable as
the source's variable at the marked parameters. -/
noncomputable def stepSlice (i : s.ι) :
    RelFOInterpretation (paramVocab (stepBase s cd) s.k)
      ((paramVocab (stepBase s cd) s.k).sum (cd.B.pull (s.Tag i) (s.dim i)).lang) Unit 1 where
  relFormula {_n} R := fun _ =>
    match R with
    | Sum.inl r => Relations.formula r fun j => Term.var (j, 0)
    | Sum.inr q => Formula.atParams (Relations.formula (stepSym s cd i q.val) fun m =>
        Term.var (Fin.append (fun l => Sum.inl (Fin.cast q.property l, (0 : Fin 1)))
          (fun j => Sum.inr j) m))
  domFormula _ := ⊤

/-- **The query with the source's certificate**: the extended query, read
through the slice. -/
noncomputable def stepK (i : s.ι) :
    RelFOInterpretation (paramVocab (stepBase s cd) s.k) (certVocab L'' cd.B)
      (s.Tag i × (Fin (s.dim i) → Unit)) (s.dim i * 1) :=
  (stepQueryCert s cd i).compRel (stepSlice s cd i)

variable {A : Type} [L.Structure A] [LinearOrder A] (σ : (stepBlock s cd).Assignment A)

/-- The base with the source's certificate. -/
@[instance_reducible]
def stepInst : (stepBase s cd).Structure A :=
  @sumStructure L (stepBlock s cd).lang A _ ((stepBlock s cd).structure σ)

/-- The certified base with the parameters `p`. -/
@[instance_reducible]
def stepInstP (p : Fin s.k → A) : (paramVocab (stepBase s cd) s.k).Structure A :=
  @paramVocabStructure (stepBase s cd) s.k A (stepInst s cd σ) _ p

/-- The slice of the certificate at a query family and parameters. -/
def stepSliceAssign (i : s.ι) (p : Fin s.k → A) : (cd.B.pull (s.Tag i) (s.dim i)).Assignment A :=
  fun q x => σ ⟨i, q⟩ (Fin.append x p)

/-- The certified base with the parameters and the slice. -/
@[instance_reducible]
def stepInstS (i : s.ι) (p : Fin s.k → A) :
    ((paramVocab (stepBase s cd) s.k).sum (cd.B.pull (s.Tag i) (s.dim i)).lang).Structure A :=
  @sumStructure _ _ A (stepInstP s cd σ p) ((cd.B.pull (s.Tag i) (s.dim i)).structure
    (stepSliceAssign s cd σ i p))

/-- **The slice reads the certificate**: its interpreted universe is the
instance itself, the pulled block being the slice. -/
noncomputable def stepSliceEquiv (i : s.ι) (p : Fin s.k → A) :
    @Language.Equiv ((paramVocab (stepBase s cd) s.k).sum (cd.B.pull (s.Tag i) (s.dim i)).lang)
      (@RelFOInterpretation.MapRel _ _ Unit 1 (stepSlice s cd i) A (stepInstP s cd σ p)) A
      (@RelFOInterpretation.mapRelStructure _ _ Unit 1 (stepSlice s cd i) A (stepInstP s cd σ p) _)
      (stepInstS s cd σ i p) :=
  letI := @sumOrderStructure (stepBase s cd) A (stepInst s cd σ) _
  letI := stepInstP s cd σ p
  letI := stepInstS s cd σ i p
  { toFun := fun x => x.val.2 0
    invFun := fun a => ⟨((), fun _ => a), Formula.realize_top.mpr trivial⟩
    left_inv := fun x => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
      (funext fun j => by rw [Subsingleton.elim j 0]))
    right_inv := fun _ => rfl
    map_fun' := fun {_} f _ => isEmptyElim f
    map_rel' := fun {n} R x => by
      rcases R with r | q
      · change @RelMap _ A (stepInstP s cd σ p) n r (fun j => (x j).val.2 0) ↔
          (Relations.formula r fun j => Term.var (j, (0 : Fin 1))).Realize
            fun pr => (x pr.1).val.2 pr.2
        rw [Formula.realize_rel]
        exact Iff.rfl
      · change stepSliceAssign s cd σ i p q.val
            (fun l => (x (Fin.cast q.property l)).val.2 0) ↔
          (Formula.atParams (Relations.formula (stepSym s cd i q.val) fun m =>
            Term.var (Fin.append (fun l => Sum.inl (Fin.cast q.property l, (0 : Fin 1)))
              (fun j => Sum.inr j) m))).Realize fun pr => (x pr.1).val.2 pr.2
        rw [Formula.realize_atParams, Formula.realize_rel]
        change σ ⟨i, q.val⟩ (Fin.append (fun l => (x (Fin.cast q.property l)).val.2 0) p) ↔
          σ ⟨i, q.val⟩ fun m => Sum.elim (fun pr => (x pr.1).val.2 pr.2) p
            (Fin.append (fun l => Sum.inl (Fin.cast q.property l, (0 : Fin 1)))
              (fun j => Sum.inr j) m)
        refine iff_of_eq (congrArg _ (funext fun m => ?_))
        refine Fin.addCases (fun l => ?_) (fun j => ?_) m
        · rw [Fin.append_left, Fin.append_left]
          rfl
        · rw [Fin.append_right, Fin.append_right]
          rfl }

/-! #### The composite query, read at an instance -/

variable (i : s.ι) (p : Fin s.k → A)

/-- The query's own instance: the base with the parameters marked. -/
@[instance_reducible]
def stepInst₀ : ((L.sum Language.order).sum (paramLang s.k)).Structure A :=
  @sumStructure (L.sum Language.order) (paramLang s.k) A _ (paramStructure p)

theorem stepLift_isExpansionOn :
    @LHom.IsExpansionOn _ _ (stepLift s cd) A (stepInst₀ s p) (stepInstP s cd σ p) :=
  @LHom.IsExpansionOn.mk _ _ (stepLift s cd) A (stepInst₀ s p) (stepInstP s cd σ p)
    (fun {_} f _ => isEmptyElim f) fun {_} r _ => by rcases r with (r | r) | r <;> rfl

theorem stepOrd_isExpansionOn :
    @LHom.IsExpansionOn _ _ (stepOrd s cd) A (sumOrderStructure L A) (stepInstP s cd σ p) :=
  @LHom.IsExpansionOn.mk _ _ (stepOrd s cd) A (sumOrderStructure L A) (stepInstP s cd σ p)
    (fun {_} f _ => isEmptyElim f) fun {_} r _ => by rcases r with r | r <;> rfl

/-- The lifted query. -/
noncomputable abbrev stepQ : RelFOInterpretation (paramVocab (stepBase s cd) s.k) L'' (s.Tag i)
    (s.dim i) :=
  RelFOInterpretation.liftSource (stepLift s cd) (s.query i)

/-- The interpreted universe of the lifted query at the instance. -/
abbrev stepX : Type :=
  @RelFOInterpretation.MapRel _ _ (s.Tag i) (s.dim i) (stepQ s cd i) A (stepInstP s cd σ p)

/-- The base structure of the interpreted universe. -/
@[instance_reducible]
noncomputable def stepXStr : L''.Structure (stepX s cd σ i p) :=
  @RelFOInterpretation.mapRelStructure _ _ (s.Tag i) (s.dim i) (stepQ s cd i) A
    (stepInstP s cd σ p) _

/-- The order of the interpreted universe. -/
@[instance_reducible]
noncomputable def stepXOrd : LinearOrder (stepX s cd σ i p) :=
  letI : LinearOrder (s.Tag i) := finiteLinearOrder (s.Tag i)
  (stepQ s cd i).mapRelLinearOrderSrc (stepInstP s cd σ p)

/-- The interpreted universe with its order, as a structure. -/
@[instance_reducible]
noncomputable def stepXOrdStr : (L''.sum Language.order).Structure (stepX s cd σ i p) :=
  letI := stepXStr s cd σ i p
  letI := stepXOrd s cd σ i p
  sumOrderStructure L'' (stepX s cd σ i p)

/-- The target's certificate read off the source's. -/
noncomputable def stepRho : cd.B.Assignment (stepX s cd σ i p) :=
  letI := stepInstP s cd σ p
  cd.B.mapAssign (Equiv.refl _)
    (cd.B.readAssignRel (stepQuery s cd i) (stepSliceAssign s cd σ i p))

/-- The certificate structure of the interpreted universe. -/
@[instance_reducible]
noncomputable def stepXCert : (certVocab L'' cd.B).Structure (stepX s cd σ i p) :=
  letI := stepXStr s cd σ i p
  letI := stepXOrd s cd σ i p
  certInst (stepRho s cd σ i p)

/-- **The composite query, at an instance, is the query's instance with the
target's certificate read off the source's.** -/
noncomputable def stepKEquiv :
    @Language.Equiv (certVocab L'' cd.B)
      (@RelFOInterpretation.MapRel _ _ _ _ (stepK s cd i) A (stepInstP s cd σ p))
      (stepX s cd σ i p)
      (@RelFOInterpretation.mapRelStructure _ _ _ _ (stepK s cd i) A (stepInstP s cd σ p) _)
      (stepXCert s cd σ i p) :=
  letI := stepInstP s cd σ p
  letI : LinearOrder (s.Tag i) := finiteLinearOrder (s.Tag i)
  letI := @RelFOInterpretation.mapRelStructure _ _ _ _ (stepK s cd i) A (stepInstP s cd σ p) _
  letI := @RelFOInterpretation.mapRelStructure _ _ _ _ (stepQueryCert s cd i)
    (@RelFOInterpretation.MapRel _ _ Unit 1 (stepSlice s cd i) A (stepInstP s cd σ p))
    (@RelFOInterpretation.mapRelStructure _ _ Unit 1 (stepSlice s cd i) A (stepInstP s cd σ p) _) _
  letI := @RelFOInterpretation.mapRelStructure _ _ _ _ (stepQueryCert s cd i) A
    (stepInstS s cd σ i p) _
  letI := @sumStructure (L''.sum Language.order) cd.B.lang
    (@RelFOInterpretation.MapRel _ _ _ _ (stepQuery s cd i) A (stepInstP s cd σ p))
    (@RelFOInterpretation.mapRelStructure _ _ _ _ (stepQuery s cd i) A (stepInstP s cd σ p) _)
    (cd.B.structure (cd.B.readAssignRel (stepQuery s cd i) (stepSliceAssign s cd σ i p)))
  let S0 := @RelFOInterpretation.mapRelStructure _ _ _ _ (stepK s cd i) A (stepInstP s cd σ p) _
  let S1 := @RelFOInterpretation.mapRelStructure _ _ _ _ (stepQueryCert s cd i)
    (@RelFOInterpretation.MapRel _ _ Unit 1 (stepSlice s cd i) A (stepInstP s cd σ p))
    (@RelFOInterpretation.mapRelStructure _ _ Unit 1 (stepSlice s cd i) A (stepInstP s cd σ p) _) _
  let S2 := @RelFOInterpretation.mapRelStructure _ _ _ _ (stepQueryCert s cd i) A
    (stepInstS s cd σ i p) _
  let S3 := @sumStructure (L''.sum Language.order) cd.B.lang
    (@RelFOInterpretation.MapRel _ _ _ _ (stepQuery s cd i) A (stepInstP s cd σ p))
    (@RelFOInterpretation.mapRelStructure _ _ _ _ (stepQuery s cd i) A (stepInstP s cd σ p) _)
    (cd.B.structure (cd.B.readAssignRel (stepQuery s cd i) (stepSliceAssign s cd σ i p)))
  let e1 := (stepQueryCert s cd i).compLEquivRel (stepSlice s cd i)
  let e2 := @RelFOInterpretation.mapRelLEquiv _ _ _ _ _ (stepQueryCert s cd i) _ _
    (@RelFOInterpretation.mapRelStructure _ _ Unit 1 (stepSlice s cd i) A (stepInstP s cd σ p) _)
    (stepInstS s cd σ i p) (stepSliceEquiv s cd σ i p)
  let e3 := (stepQuery s cd i).extendSORelEquivAny cd.B A (stepSliceAssign s cd σ i p)
  let e4 := cd.B.extendEquiv' (RelFOInterpretation.ordExtendSrcLEquiv (stepOrd s cd)
    (stepQ s cd i) (stepInstP s cd σ p) (stepOrd_isExpansionOn s cd σ p))
    (cd.B.readAssignRel (stepQuery s cd i) (stepSliceAssign s cd σ i p))
  @Language.Equiv.comp _ _ _ S0 S2 _ (stepXCert s cd σ i p)
    (@Language.Equiv.comp _ _ _ S2 S3 _ (stepXCert s cd σ i p) e4 e3)
    (@Language.Equiv.comp _ _ _ S0 S1 _ S2 e2 e1)

/-- **The lifted query's instance is the query's instance.** -/
noncomputable def stepXEquiv :
    @Language.Equiv L'' (stepX s cd σ i p)
      (@RelFOInterpretation.MapRel _ _ (s.Tag i) (s.dim i) (s.query i) A (stepInst₀ s p))
      (stepXStr s cd σ i p)
      (@RelFOInterpretation.mapRelStructure _ _ (s.Tag i) (s.dim i) (s.query i) A
        (stepInst₀ s p) _) :=
  RelFOInterpretation.liftSourceLEquiv (stepLift s cd) (s.query i) (stepLift_isExpansionOn s cd σ p)

variable [Finite A] [Nonempty A]

instance : Finite (stepX s cd σ i p) :=
  letI := stepInstP s cd σ p
  (stepQ s cd i).mapRel_finite A

theorem stepX_nonempty : Nonempty (stepX s cd σ i p) :=
  (stepXEquiv s cd σ i p).toEquiv.nonempty_congr.mpr
    (letI := stepInst₀ s p
     let ⟨t, w, h⟩ := s.dom_nonempty A i p
     ⟨⟨(t, w), h⟩⟩)

end Step

/-! ### The check and the output of the source -/

section StepProblems

variable {L'' : Language.{0, 0}} [L''.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L''} (s : TruthTableStep C D) (cd : CertDef D)

attribute [local instance] TruthTableStep.tagFinite TruthTableStep.ιFinite

/-- Every query family has a tag. -/
theorem stepTag_nonempty (i : s.ι) : Nonempty (s.Tag i) := by
  let : L.Structure PUnit := ⟨fun f => isEmptyElim f, fun _ _ => False⟩
  obtain ⟨t, -⟩ := s.dom_nonempty PUnit i fun _ => PUnit.unit
  exact ⟨t⟩

/-- The tags of the composite query. -/
instance stepKTag_nonempty (i : s.ι) : Nonempty (s.Tag i × (Fin (s.dim i) → Unit)) :=
  let ⟨t⟩ := stepTag_nonempty s i
  ⟨(t, fun _ => ())⟩

/-- **The check of a query family at the parameters**: the target's check, at
the composite query's instance. -/
noncomputable def stepGood (i : s.ι) : DecisionProblem (paramVocab (stepBase s cd) s.k) :=
  cd.chk.pullRel (stepK s cd i).total

theorem stepGood_mem_PSPACE (i : s.ι) : stepGood s cd i ∈ PSPACE :=
  mem_PSPACE_of_relOrderedReduction
    { Tag := s.Tag i × (Fin (s.dim i) → Unit)
      dim := s.dim i * 1
      toRelInterpretation := (stepK s cd i).total.liftSource LHom.sumInl
      dom_nonempty := fun A _ _ _ _ => by
        obtain ⟨t, w, hw⟩ := (stepK s cd i).total_dom_nonempty A
        exact ⟨t, w, (LHom.realize_onFormula _ _).mpr hw⟩
      correct := fun A _ _ _ _ => (cd.chk.iso_invariant
        (RelFOInterpretation.liftSourceLEquiv LHom.sumInl (stepK s cd i).total
          inferInstance)).symm } cd.chk_mem

/-- **The check of the source**: for every query family, at every tuple of
parameters, the target's check. -/
noncomputable def stepChk : DecisionProblem (certVocab L (stepBlock s cd)) :=
  DecisionProblem.piAll fun i =>
    (stepGood s cd i).forallParams.reduct (ordToCert L (stepBlock s cd))

theorem stepChk_mem_PSPACE : stepChk s cd ∈ PSPACE :=
  DecisionProblem.piAll_mem_PSPACE _ fun i => DecisionProblem.reduct_mem _
    (DecisionProblem.forallParams_mem_PSPACE (stepGood_mem_PSPACE s cd i))

/-- The digits of the target's output at the composite query. -/
noncomputable def stepDigit (i : s.ι) : DigitLFPDef (paramVocab (stepBase s cd) s.k) :=
  (exists_digitDef_of_mem_FP (M := paramVocab (stepBase s cd) s.k) cd.out_mem
    (stepK s cd i)).choose

theorem stepDigit_spec (i : s.ι) :
    ∀ (A : Type) [(paramVocab (stepBase s cd) s.k).Structure A] [LinearOrder A] [Finite A]
      [Nonempty A],
      (∃ (t : s.Tag i × (Fin (s.dim i) → Unit)) (w : Fin (s.dim i * 1) → A),
        ((stepK s cd i).domFormula t).Realize w) →
        (stepDigit s cd i).value A = cd.out ((stepK s cd i).MapRel A) :=
  (exists_digitDef_of_mem_FP (M := paramVocab (stepBase s cd) s.k) cd.out_mem
    (stepK s cd i)).choose_spec

/-- The answers the source's certificate yields. -/
noncomputable def stepAns (A : Type) [(stepBase s cd).Structure A] [LinearOrder A] (i : s.ι)
    (p : Fin s.k → A) : ℕ :=
  paramValue (stepDigit s cd i) A p

/-- **The output of the source, as a definition**: the post-processing, read
on the digits of the target's output at the composite queries. -/
noncomputable def stepDef : QLFPDef (stepBase s cd) :=
  (exists_qlfpDef_of_ans (s.post.liftBase (LHom.sumInl : L →ᴸ stepBase s cd))
    (fun A _ _ i p => stepAns s cd A i p)
    (baseStep (⟨⟨Empty, fun x => x.elim⟩, 0, [], .const 0⟩ : QLFPDef (stepBase s cd)))
    (fun i τ => addable_ansBit _ (stepDigit s cd i) s.m τ)).choose

theorem stepDef_spec :
    ∀ (A : Type) [(stepBase s cd).Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      (stepDef s cd).value A = @QLFPDef.value _ (s.post.liftBase (LHom.sumInl : L →ᴸ stepBase s cd))
        A (@sumStructure (stepBase s cd) _ A _ (ansStructure s.c s.m (stepAns s cd A))) _ :=
  (exists_qlfpDef_of_ans (s.post.liftBase (LHom.sumInl : L →ᴸ stepBase s cd))
    (fun A _ _ i p => stepAns s cd A i p)
    (baseStep (⟨⟨Empty, fun x => x.elim⟩, 0, [], .const 0⟩ : QLFPDef (stepBase s cd)))
    (fun i τ => addable_ansBit _ (stepDigit s cd i) s.m τ)).choose_spec

/-- **The output of the source**: the definition, read along the order
symbol. -/
noncomputable def stepOut : CountingProblem (certVocab L (stepBlock s cd)) :=
  (stepDef s cd).symProblem

theorem stepOut_mem_FP : stepOut s cd ∈ FP :=
  (stepDef s cd).symProblem_mem_FP

end StepProblems

/-! ### Correctness -/

section StepCorrect

variable {L'' : Language.{0, 0}} [L''.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L''} (s : TruthTableStep C D) (cd : CertDef D)

attribute [local instance] TruthTableStep.tagFinite TruthTableStep.ιFinite

variable {A : Type} [L.Structure A] [LinearOrder A] (σ : (stepBlock s cd).Assignment A)

/-- **The check of the source, unfolded**: the target's check at every
composite query. -/
theorem stepChk_iff :
    @DecisionProblem.Holds _ _ (stepChk s cd) A (certInst σ) ↔
      ∀ (i : s.ι) (p : Fin s.k → A),
        @DecisionProblem.Holds _ _ (stepGood s cd i) A (stepInstP s cd σ p) := by
  let := stepInst s cd σ
  let := ordCertInst (L := L) σ
  let := certInst (L := L) σ
  let := ordToCert_isExpansionOn (L := L) σ
  have h : ∀ i, @DecisionProblem.Holds _ _
      ((stepGood s cd i).forallParams.reduct (ordToCert L (stepBlock s cd))) A (certInst σ) ↔
      @DecisionProblem.Holds _ _ (stepGood s cd i).forallParams A (ordCertInst σ) := fun i =>
    DecisionProblem.reduct_iff (ordToCert L (stepBlock s cd)) (stepGood s cd i).forallParams A
  change (∀ i, @DecisionProblem.Holds _ _
    ((stepGood s cd i).forallParams.reduct (ordToCert L (stepBlock s cd))) A (certInst σ)) ↔ _
  refine (forall_congr' h).trans ⟨fun h' i p => (h' i).2 p, fun h' i => ⟨?_, h' i⟩⟩
  exact isLinOrd_sumOrderStructure (L := stepBase s cd) A

variable [Finite A] [Nonempty A] (i : s.ι) (p : Fin s.k → A)

/-- The composite query has a nonempty domain. -/
theorem stepK_dom_nonempty :
    ∃ (t : s.Tag i × (Fin (s.dim i) → Unit)) (w : Fin (s.dim i * 1) → A),
      @Formula.Realize _ A (stepInstP s cd σ p) _ ((stepK s cd i).domFormula t) w :=
  let ⟨⟨⟨t, w⟩, hw⟩⟩ := (Equiv.nonempty_congr (@Language.Equiv.toEquiv _ _ _ _
    (stepXCert s cd σ i p) (stepKEquiv s cd σ i p))).mpr (stepX_nonempty s cd σ i p)
  ⟨t, w, hw⟩

/-- **The target's check passes at the composite query** exactly when it passes
at the query's instance with the certificate read off. -/
theorem stepGood_iff :
    @DecisionProblem.Holds _ _ (stepGood s cd i) A (stepInstP s cd σ p) ↔
      @DecisionProblem.Holds _ _ cd.chk (stepX s cd σ i p) (stepXCert s cd σ i p) :=
  let := stepInstP s cd σ p
  (cd.chk.iso_invariant ((stepK s cd i).totalLEquiv (stepK_dom_nonempty s cd σ i p))).trans
    (@DecisionProblem.iso_invariant _ _ cd.chk _ _ _ (stepXCert s cd σ i p) (stepKEquiv s cd σ i p))

/-- **The answer the source's certificate yields is the oracle's**, when the
check passes. -/
theorem stepAns_eq (h : @DecisionProblem.Holds _ _ (stepGood s cd i) A (stepInstP s cd σ p)) :
    @stepAns _ _ _ _ _ _ s cd A (stepInst s cd σ) _ i p = oracleAnswer D (s.query i) A p := by
  have h1 : @stepAns _ _ _ _ _ _ s cd A (stepInst s cd σ) _ i p =
      @DigitLFPDef.value _ (stepDigit s cd i) A (stepInstP s cd σ p) _ := rfl
  have h2 := @stepDigit_spec _ _ _ _ _ _ s cd i A (stepInstP s cd σ p) _ _ _
    (stepK_dom_nonempty s cd σ i p)
  have h3 := @CountingProblem.iso_invariant _ _ cd.out _ _ _ (stepXCert s cd σ i p)
    (stepKEquiv s cd σ i p)
  have h4 := @CertDef.correct _ _ _ cd (stepX s cd σ i p) (stepXStr s cd σ i p)
    (stepXOrd s cd σ i p) _ (stepX_nonempty s cd σ i p) (stepRho s cd σ i p)
    ((stepGood_iff s cd σ i p).mp h)
  have h5 := @CountingProblem.iso_invariant _ _ D _ _ (stepXStr s cd σ i p)
    (@RelFOInterpretation.mapRelStructure _ _ _ _ (s.query i) A (stepInst₀ s p) _)
    (stepXEquiv s cd σ i p)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **A passing certificate of the source gives the count.** -/
theorem stepOut_correct (h : @DecisionProblem.Holds _ _ (stepChk s cd) A (certInst σ)) :
    @CountingProblem.Count _ _ (stepOut s cd) A (certInst σ) = C A := by
  let := stepInst s cd σ
  let := ansStructure s.c s.m (stepAns s cd A)
  have h1 : @CountingProblem.Count _ _ (stepOut s cd) A (certInst σ) =
      (stepDef s cd).value A :=
    (stepDef s cd).symProblem_apply σ
  have h2 := stepDef_spec s cd A
  have h3 := QLFPDef.value_liftBase (LHom.sumInl : L →ᴸ stepBase s cd) s.post
    ‹L.Structure A› (@LHom.sumInl_isExpansionOn L (stepBlock s cd).lang A _
      ((stepBlock s cd).structure σ))
  have h4 : (fun i => oracleAnswer D (s.query i) A) = stepAns s cd A :=
    funext fun i => funext fun p =>
      (stepAns_eq s cd σ i p ((stepChk_iff s cd σ).mp h i p)).symm
  rw [h1, h2, h3, s.correct A, h4]

/-! ### A certificate of the source -/

/-- The query's instance. -/
abbrev stepY : Type :=
  @RelFOInterpretation.MapRel _ _ (s.Tag i) (s.dim i) (s.query i) A (stepInst₀ s p)

/-- Its base structure. -/
@[instance_reducible]
noncomputable def stepYStr : L''.Structure (stepY s i p) :=
  @RelFOInterpretation.mapRelStructure _ _ _ _ (s.query i) A (stepInst₀ s p) _

/-- Its order. -/
@[instance_reducible]
noncomputable def stepYOrd : LinearOrder (stepY s i p) :=
  letI : LinearOrder (s.Tag i) := finiteLinearOrder (s.Tag i)
  (s.query i).mapRelLinearOrderSrc (stepInst₀ s p)

/-- The query's instance with its order, as a structure. -/
@[instance_reducible]
noncomputable def stepYOrdStr : (L''.sum Language.order).Structure (stepY s i p) :=
  letI := stepYStr s i p
  letI := stepYOrd s i p
  sumOrderStructure L'' (stepY s i p)

instance : Finite (stepY s i p) :=
  letI := stepInst₀ s p
  (s.query i).mapRel_finite A

theorem stepY_nonempty : Nonempty (stepY s i p) :=
  letI := stepInst₀ s p
  let ⟨t, w, h⟩ := s.dom_nonempty A i p
  ⟨⟨(t, w), h⟩⟩

/-- A certificate of the target at the query's instance. -/
noncomputable def stepRho₀ : cd.B.Assignment (stepY s i p) :=
  (@CertDef.exists_cert _ _ _ cd (stepY s i p) (stepYStr s i p) (stepYOrd s i p) _
    (stepY_nonempty s i p)).choose

theorem stepRho₀_spec :
    @DecisionProblem.Holds _ _ cd.chk (stepY s i p)
      (@SOBlock.structure₁ (L''.sum Language.order) cd.B (stepY s i p)
        (stepYOrdStr s i p)
        (stepRho₀ s cd i p)) :=
  (@CertDef.exists_cert _ _ _ cd (stepY s i p) (stepYStr s i p) (stepYOrd s i p) _
    (stepY_nonempty s i p)).choose_spec

/-- **The source's certificate**: at each query family and tuple of
parameters, the target's certificate at the query's instance, transferred to
the base. -/
noncomputable def stepCert : (stepBlock s cd).Assignment A := fun q y =>
  letI := stepInst₀ s fun j => y (Fin.natAdd _ j)
  cd.B.pullAssignRel (s.query q.1) (stepRho₀ s cd q.1 fun j => y (Fin.natAdd _ j)) q.2
    fun l => y (Fin.castAdd _ l)

/-- The slice of the source's certificate is the transfer of the target's. -/
theorem stepSliceAssign_stepCert :
    stepSliceAssign s cd (stepCert s cd) i p =
      @SOBlock.pullAssignRel _ _ _ _ _ cd.B (s.query i) A (stepInst₀ s p) (stepRho₀ s cd i p) := by
  funext q x
  have hp : (fun j => Fin.append x p (Fin.natAdd _ j)) = p := funext fun j => Fin.append_right x p j
  have hx : (fun l => Fin.append x p (Fin.castAdd _ l)) = x := funext fun l => Fin.append_left x p l
  exact congrArg₂ (fun (p' : Fin s.k → A)
    (x' : Fin ((cd.B.pull (s.Tag i) (s.dim i)).arity q) → A) =>
      @SOBlock.pullAssignRel _ _ _ _ _ cd.B (s.query i) A (stepInst₀ s p') (stepRho₀ s cd i p')
        q x') hp hx

/-- The two instances of a query, over the ordered vocabulary. -/
noncomputable def stepXYEquiv :
    @Language.Equiv (L''.sum Language.order) (stepX s cd σ i p) (stepY s i p)
      (stepXOrdStr s cd σ i p)
      (stepYOrdStr s i p) :=
  @Language.Equiv.mk _ _ _ (stepXOrdStr s cd σ i p)
    (stepYOrdStr s i p)
    (stepXEquiv s cd σ i p).toEquiv (fun {_} f _ => isEmptyElim f) fun {_} R x => by
      rcases R with r | r
      · exact (stepXEquiv s cd σ i p).map_rel r x
      · cases r
        exact Iff.rfl

/-- The underlying bijection. -/
noncomputable def stepXYEq : stepX s cd σ i p ≃ stepY s i p :=
  @Language.Equiv.toEquiv _ _ _ (stepXOrdStr s cd σ i p) (stepYOrdStr s i p)
    (stepXYEquiv s cd σ i p)

/-- The certificate read off the source's is the target's. -/
theorem stepRho_stepCert :
    cd.B.mapAssign (stepXYEq s cd (stepCert s cd) i p) (stepRho s cd (stepCert s cd) i p) =
      stepRho₀ s cd i p := by
  funext j y
  have hy : ∀ k, (y k).val =
      (((stepXYEq s cd (stepCert s cd) i p).symm (y k)).val.1,
        fun l => ((stepXYEq s cd (stepCert s cd) i p).symm
          (y (finProdFinEquiv.symm (finProdFinEquiv (k, l))).1)).val.2
          (finProdFinEquiv.symm (finProdFinEquiv (k, l))).2) := fun k =>
    Prod.ext rfl (funext fun l => (congrArg (fun z : Fin (cd.B.arity j) × Fin (s.dim i) =>
      ((stepXYEq s cd (stepCert s cd) i p).symm (y z.1)).val.2 z.2)
      (finProdFinEquiv.symm_apply_apply (k, l))).symm)
  change stepSliceAssign s cd (stepCert s cd) i p
    ⟨j, fun k => ((stepXYEq s cd (stepCert s cd) i p).symm (y k)).val.1⟩
    (fun m => ((stepXYEq s cd (stepCert s cd) i p).symm
      (y (finProdFinEquiv.symm m).1)).val.2 (finProdFinEquiv.symm m).2) = stepRho₀ s cd i p j y
  rw [stepSliceAssign_stepCert]
  exact propext (@SOBlock.pullAssignRel_iff _ _ _ _ _ cd.B (s.query i) A (stepInst₀ s p)
    (stepRho₀ s cd i p) _ _ _ y hy)

/-- **The source's certificate passes the check.** -/
theorem stepGood_stepCert :
    @DecisionProblem.Holds _ _ (stepGood s cd i) A (stepInstP s cd (stepCert s cd) p) := by
  refine (stepGood_iff s cd (stepCert s cd) i p).mpr ?_
  refine (@DecisionProblem.iso_invariant _ _ cd.chk _ _ (stepXCert s cd (stepCert s cd) i p)
    (@SOBlock.structure₁ (L''.sum Language.order) cd.B (stepY s i p)
      (stepYOrdStr s i p)
      (cd.B.mapAssign (stepXYEq s cd (stepCert s cd) i p) (stepRho s cd (stepCert s cd) i p)))
    (cd.B.extendEquiv' (stepXYEquiv s cd (stepCert s cd) i p)
      (stepRho s cd (stepCert s cd) i p))).mpr ?_
  exact Eq.mp (congrArg (fun ρ => @DecisionProblem.Holds _ _ cd.chk (stepY s i p)
    (@SOBlock.structure₁ (L''.sum Language.order) cd.B (stepY s i p)
      (stepYOrdStr s i p) ρ))
    (stepRho_stepCert s cd i p).symm) (stepRho₀_spec s cd i p)

end StepCorrect

/-- **Certified problems are closed under a round of queries**: the source of
a truth-table step whose target is certified is certified, by the target's
certificates at every query, checked at every query, the output being the
post-processing read on the digits of the target's output. -/
noncomputable def CertDef.ofTruthTableStep {L'' : Language.{0, 0}} [L''.IsRelational]
    {C : CountingProblem L} {D : CountingProblem L''} (s : TruthTableStep C D) (cd : CertDef D) :
    CertDef C where
  B := stepBlock s cd
  chk := stepChk s cd
  out := stepOut s cd
  chk_mem := stepChk_mem_PSPACE s cd
  out_mem := stepOut_mem_FP s cd
  exists_cert := fun _ _ _ _ _ => ⟨stepCert s cd,
    (stepChk_iff s cd (stepCert s cd)).mpr fun i p => stepGood_stepCert s cd i p⟩
  correct := fun _ _ _ _ _ σ h => stepOut_correct s cd σ h

/-! ### A parsimonious step, certified -/

section Parsimonious

variable {L'' : Language.{0, 0}} [L''.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L''} (f : C ≤ʳᵖ[≤] D) (cd : CertDef D)

attribute [local instance] RelOrderedParsimoniousReduction.tagFinite

/-- The certificate block of the source: the target's, pulled back through the
reduction. -/
abbrev parsBlock : SOBlock := cd.B.pull f.Tag f.dim

/-- The reduction, with the lexicographic order on its points. -/
noncomputable def parsQuery :
    RelFOInterpretation (L.sum Language.order) (L''.sum Language.order) f.Tag f.dim :=
  letI : LinearOrder f.Tag := finiteLinearOrder f.Tag
  f.toRelInterpretation.ordExtendSrc (LHom.id _)

/-- The reduction with the target's certificate, read from the source's. -/
noncomputable def parsK :
    RelFOInterpretation (certVocab L (parsBlock f cd)) (certVocab L'' cd.B) f.Tag f.dim :=
  (parsQuery f).extendSORel cd.B

/-- The reduction has a tag. -/
theorem parsTag_nonempty : Nonempty f.Tag := by
  let : L.Structure PUnit := ⟨fun f => isEmptyElim f, fun _ _ => False⟩
  obtain ⟨t, -⟩ := f.dom_nonempty PUnit
  exact ⟨t⟩

/-- **The check of the source**: the target's, at the composite. -/
noncomputable def parsChk : DecisionProblem (certVocab L (parsBlock f cd)) :=
  cd.chk.pullRel (parsK f cd).total

theorem parsChk_mem_PSPACE : parsChk f cd ∈ PSPACE :=
  have := parsTag_nonempty f
  mem_PSPACE_of_relOrderedReduction
    { Tag := f.Tag
      dim := f.dim
      toRelInterpretation := (parsK f cd).total.liftSource LHom.sumInl
      dom_nonempty := fun A _ _ _ _ => by
        obtain ⟨t, w, hw⟩ := (parsK f cd).total_dom_nonempty A
        exact ⟨t, w, (LHom.realize_onFormula _ _).mpr hw⟩
      correct := fun A _ _ _ _ => (cd.chk.iso_invariant
        (RelFOInterpretation.liftSourceLEquiv LHom.sumInl (parsK f cd).total
          inferInstance)).symm } cd.chk_mem

/-- **The output of the source**: the target's, at the composite. -/
noncomputable def parsOut : CountingProblem (certVocab L (parsBlock f cd)) :=
  cd.out.pullRel (parsK f cd).total

theorem parsOut_mem_FP : parsOut f cd ∈ FP :=
  have := parsTag_nonempty f
  mem_FP_of_relOrderedParsimonious
    { Tag := f.Tag
      dim := f.dim
      toRelInterpretation := (parsK f cd).total.liftSource LHom.sumInl
      dom_nonempty := fun A _ _ _ _ => by
        obtain ⟨t, w, hw⟩ := (parsK f cd).total_dom_nonempty A
        exact ⟨t, w, (LHom.realize_onFormula _ _).mpr hw⟩
      correct := fun A _ _ _ _ => (cd.out.iso_invariant
        (RelFOInterpretation.liftSourceLEquiv LHom.sumInl (parsK f cd).total
          inferInstance)).symm } cd.out_mem

variable (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The instance of the target. -/
abbrev parsX : Type := f.toRelInterpretation.MapRel A

/-- Its order. -/
@[instance_reducible]
noncomputable def parsXOrd : LinearOrder (parsX f A) :=
  letI : LinearOrder f.Tag := finiteLinearOrder f.Tag
  f.toRelInterpretation.mapRelLinearOrderSrc (sumOrderStructure L A)

/-- The instance with its order, as a structure. -/
@[instance_reducible]
noncomputable def parsXOrdStr : (L''.sum Language.order).Structure (parsX f A) :=
  letI := parsXOrd f A
  sumOrderStructure L'' (parsX f A)

instance : Finite (parsX f A) := f.toRelInterpretation.mapRel_finite A

theorem parsX_nonempty : Nonempty (parsX f A) :=
  let ⟨t, w, hw⟩ := f.dom_nonempty A
  ⟨⟨(t, w), hw⟩⟩

variable (σ : (parsBlock f cd).Assignment A)

/-- The target's certificate read off the source's. -/
noncomputable def parsRho : cd.B.Assignment (parsX f A) :=
  cd.B.mapAssign (Equiv.refl _) (cd.B.readAssignRel (parsQuery f) σ)

/-- The certified instance of the target. -/
@[instance_reducible]
noncomputable def parsXCert : (certVocab L'' cd.B).Structure (parsX f A) :=
  @SOBlock.structure₁ (L''.sum Language.order) cd.B (parsX f A) (parsXOrdStr f A)
    (parsRho f cd A σ)

/-- The composite has a nonempty domain. -/
theorem parsK_dom_nonempty : ∃ (t : f.Tag) (w : Fin f.dim → A),
    @Formula.Realize _ A (certInst σ) _ ((parsK f cd).domFormula t) w :=
  let ⟨t, w, hw⟩ := f.dom_nonempty A
  ⟨t, w, (@LHom.realize_onFormula _ _ A _ _ (certInst σ) LHom.sumInl
    (@LHom.sumInl_isExpansionOn (L.sum Language.order) (parsBlock f cd).lang A _
      ((parsBlock f cd).structure σ)) _ w).mpr hw⟩

/-- The composite, at an instance, is the target's instance with the certificate
read off. -/
noncomputable def parsKEquiv :
    @Language.Equiv (certVocab L'' cd.B)
      (@RelFOInterpretation.MapRel _ _ _ _ (parsK f cd).total A (certInst σ)) (parsX f A)
      (@RelFOInterpretation.mapRelStructure _ _ _ _ (parsK f cd).total A (certInst σ) _)
      (parsXCert f cd A σ) :=
  letI := certInst (L := L) σ
  letI : LinearOrder f.Tag := finiteLinearOrder f.Tag
  let S1 := @RelFOInterpretation.mapRelStructure _ _ _ _ (parsK f cd) A (certInst σ) _
  let S2 := @sumStructure (L''.sum Language.order) cd.B.lang _
    (RelFOInterpretation.mapRelStructure (parsQuery f) A)
    (cd.B.structure (cd.B.readAssignRel (parsQuery f) σ))
  @Language.Equiv.comp _ _ _ _ S1 _ (parsXCert f cd A σ)
    (@Language.Equiv.comp _ _ _ S1 S2 _ (parsXCert f cd A σ)
      (cd.B.extendEquiv' (RelFOInterpretation.ordExtendSrcLEquiv (LHom.id _)
        f.toRelInterpretation (sumOrderStructure L A) (LHom.id_isExpansionOn A))
        (cd.B.readAssignRel (parsQuery f) σ))
      ((parsQuery f).extendSORelEquivAny cd.B A σ))
    ((parsK f cd).totalLEquiv (parsK_dom_nonempty f cd A σ))

/-- **The check of the source, unfolded.** -/
theorem parsChk_iff :
    @DecisionProblem.Holds _ _ (parsChk f cd) A (certInst σ) ↔
      @DecisionProblem.Holds _ _ cd.chk (parsX f A) (parsXCert f cd A σ) :=
  @DecisionProblem.iso_invariant _ _ cd.chk _ _ _ (parsXCert f cd A σ) (parsKEquiv f cd A σ)

/-- **A passing certificate of the source gives the count.** -/
theorem parsOut_correct (h : @DecisionProblem.Holds _ _ (parsChk f cd) A (certInst σ)) :
    @CountingProblem.Count _ _ (parsOut f cd) A (certInst σ) = C A :=
  (@CountingProblem.iso_invariant _ _ cd.out _ _ _ (parsXCert f cd A σ)
    (parsKEquiv f cd A σ)).trans
    ((@CertDef.correct _ _ _ cd (parsX f A) _ (parsXOrd f A) _ (parsX_nonempty f A)
      (parsRho f cd A σ) ((parsChk_iff f cd A σ).mp h)).trans (f.correct A).symm)

/-- A certificate of the target at its instance. -/
noncomputable def parsRho₀ : cd.B.Assignment (parsX f A) :=
  (@CertDef.exists_cert _ _ _ cd (parsX f A) _ (parsXOrd f A) _ (parsX_nonempty f A)).choose

theorem parsRho₀_spec :
    @DecisionProblem.Holds _ _ cd.chk (parsX f A)
      (@SOBlock.structure₁ (L''.sum Language.order) cd.B (parsX f A) (parsXOrdStr f A)
        (parsRho₀ f cd A)) :=
  (@CertDef.exists_cert _ _ _ cd (parsX f A) _ (parsXOrd f A) _ (parsX_nonempty f A)).choose_spec

/-- **The source's certificate**: the target's, transferred to the base. -/
noncomputable def parsCert : (parsBlock f cd).Assignment A :=
  cd.B.pullAssignRel (parsQuery f) (parsRho₀ f cd A)

theorem parsRho_parsCert : parsRho f cd A (parsCert f cd A) = parsRho₀ f cd A :=
  cd.B.readAssignRel_pullAssignRel (parsQuery f) (parsRho₀ f cd A)

/-- **The source's certificate passes the check.** -/
theorem parsChk_parsCert :
    @DecisionProblem.Holds _ _ (parsChk f cd) A (certInst (parsCert f cd A)) :=
  (parsChk_iff f cd A _).mpr (Eq.mp (congrArg (fun ρ => @DecisionProblem.Holds _ _ cd.chk
    (parsX f A) (@SOBlock.structure₁ (L''.sum Language.order) cd.B (parsX f A) (parsXOrdStr f A)
      ρ)) (parsRho_parsCert f cd A).symm) (parsRho₀_spec f cd A))

end Parsimonious

/-- **Certified problems are closed under relativized parsimonious reductions**:
the certificates are the target's, pulled back through the reduction. -/
noncomputable def CertDef.ofRelParsimonious {L'' : Language.{0, 0}} [L''.IsRelational]
    {C : CountingProblem L} {D : CountingProblem L''} (f : C ≤ʳᵖ[≤] D) (cd : CertDef D) :
    CertDef C where
  B := parsBlock f cd
  chk := parsChk f cd
  out := parsOut f cd
  chk_mem := parsChk_mem_PSPACE f cd
  out_mem := parsOut_mem_FP f cd
  exists_cert := fun A _ _ _ _ => ⟨parsCert f cd A, parsChk_parsCert f cd A⟩
  correct := fun A _ _ _ _ σ h => parsOut_correct f cd A σ h

/-! ### The closure -/

/-- **Certified problems are closed under truth-table reductions.** -/
theorem CertDefinable.of_truthTable {L' : Language.{0, 0}} [L'.IsRelational]
    {C : CountingProblem L} {D : CountingProblem L'} (h : C ≤ᵗᵗ D) (hD : CertDefinable D) :
    CertDefinable C := by
  revert hD
  induction h with
  | refl _ => exact id
  | step f _ ih => exact fun hE => ⟨(ih hE).some.ofTruthTableStep f⟩
  | parsimonious f _ ih => exact fun hE => ⟨(ih hE).some.ofRelParsimonious f⟩

/-- **A problem truth-table reducible to a problem of `#P` is certified.** -/
theorem CertDefinable.of_truthTableMem_sharpP {C : CountingProblem L}
    (h : SharpP.TruthTableMem C) : CertDefinable C := by
  obtain ⟨L'', inst, D, hD, hC⟩ := h
  exact CertDefinable.of_truthTable hC (SharpPDefinable.certDefinable hD)

/-- **The truth-table closure of `#P` is contained in FPSPACE**: a problem
truth-table reducible to a problem of `#P` is certified, and certified problems
are in FPSPACE. -/
theorem sharpP_truthTableClosure_subset_FPSPACE : SharpP.truthTableClosure ⊆ FPSPACE :=
  fun _ _ C h => (CertDefinable.of_truthTableMem_sharpP
    ((CountingClass.mem_truthTableClosure_iff C).mp h)).fpspaceDefinable

end DescriptiveComplexity
