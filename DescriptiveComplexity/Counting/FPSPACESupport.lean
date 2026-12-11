/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.FPSPACE
public import DescriptiveComplexity.Counting.Indicator
public import DescriptiveComplexity.PSpaceBoolean
public import DescriptiveComplexity.PSpaceHierarchy
public import DescriptiveComplexity.FixedPointOrderTransfer
import all DescriptiveComplexity.Counting.Quantitative
import all DescriptiveComplexity.FixedPointStep
import all DescriptiveComplexity.FixedPointPartial
import all DescriptiveComplexity.PSpace
import all DescriptiveComplexity.PSpaceCompl

/-!
# The nonzero problems of FPSPACE are PSPACE

**The theorem** (`DescriptiveComplexity.mem_PSPACE_iff_exists_FPSPACE_support`):
a decision problem is in PSPACE exactly when it asks whether a function of
FPSPACE is nonzero. This is the third line of a table whose first two are
PTIME and FP (`DescriptiveComplexity.mem_PTIME_iff_exists_FP_support`), NP and
`#P` (`DescriptiveComplexity.mem_NP_iff_exists_sharpP_support`).

## From FPSPACE to PSPACE

A function of FPSPACE is a term with second-order sums and products, read at
the value of a partial fixed point. Two steps.

* **Whether a term is nonzero is in PSPACE**
  (`DescriptiveComplexity.QSOTerm.posProblem_mem_PSPACE`), by induction on the
  term: a sum is a disjunction and a product a conjunction
  (`DescriptiveComplexity.mem_PSPACE_of_or`,
  `DescriptiveComplexity.mem_PSPACE_of_and`), a second-order sum is an
  existential block, which a walk guesses into its state
  (`DescriptiveComplexity.SOTCDefinable.exBlock`), and a second-order product
  is a universal one, by complement. The values themselves can have
  exponentially many digits; their being nonzero never looks at them.
* **The value of the fixed point is guessed and checked**
  (`DescriptiveComplexity.valProblem_mem_PSPACE`). The block the term reads
  is guessed as one more existential block, and checked to be the value: either
  the induction, run over the expansion by the guessed block, converges to it
  (`DescriptiveComplexity.StepDef.limDef`, whose output sentence compares the
  two copies of the block), or the guessed block is empty and the induction
  does not converge (`DescriptiveComplexity.StepDef.convDef`). Each condition
  is a partial fixed point or a first-order sentence, and PSPACE is closed
  under their Boolean combinations.

## From PSPACE to FPSPACE

The indicator of a problem of PSPACE is in FPSPACE
(`DescriptiveComplexity.indicator_mem_FPSPACE`): it is the output sentence of
a definition in FO(≤, PFP), read as a term. The two logics treat a diverging
iteration differently – the decision problem is false there, while the term
is read at the empty assignment – so the output is conjoined with the
sentence saying that the block is a fixed point of the step
(`DescriptiveComplexity.StepDef.fixS`), which the empty assignment of a
diverging iteration does not satisfy.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Function

open Language Structure

/-! ### Positivity of finite sums and products -/

private theorem finsum_pos_iff_exists {α : Type} [Finite α] (f : α → ℕ) :
    0 < ∑ᶠ a, f a ↔ ∃ a, 0 < f a := by
  classical
  let := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_pos_iff]
  simp

private theorem finprod_pos_iff_forall {α : Type} [Finite α] (f : α → ℕ) :
    0 < ∏ᶠ a, f a ↔ ∀ a, 0 < f a := by
  classical
  let := Fintype.ofFinite α
  rw [finprod_eq_prod_of_fintype, Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp [Nat.pos_iff_ne_zero]

/-! ### A first-order sentence is in PSPACE -/

/-- **A first-order sentence defines a problem of PSPACE.** -/
theorem ofSentence_mem_PSPACE {L : Language.{0, 0}} [L.IsRelational] (ψ : L.Sentence) :
    DecisionProblem.ofSentence ψ ∈ PSPACE := by
  refine SOTCDefinable.of_sigmaSODefinable ⟨[SOBlock.trivial], rfl,
    (LHom.sumInl : L →ᴸ L.sum SOBlock.trivial.lang).onSentence ψ, fun A _ _ _ => ?_⟩
  refine Iff.trans (b := @Sentence.Realize L A _ ψ) Iff.rfl ?_
  constructor
  · intro h
    refine ⟨nilAssign A, ?_⟩
    let := SOBlock.trivial.structure (nilAssign A)
    exact ((LHom.sumInl : L →ᴸ L.sum SOBlock.trivial.lang).realize_onSentence A ψ).mpr h
  · rintro ⟨ρ, hρ⟩
    let := SOBlock.trivial.structure ρ
    exact ((LHom.sumInl : L →ᴸ L.sum SOBlock.trivial.lang).realize_onSentence A ψ).mp hρ

/-! ### Whether a term is nonzero -/

namespace QSOTerm

/-- **Whether a term is nonzero**, as a decision problem. -/
def posProblem {L : Language.{0, 0}} [L.IsRelational] (t : QSOTerm L) : DecisionProblem L where
  Holds := fun A inst => 0 < @QSOTerm.eval L t A inst
  iso_invariant := fun e => by rw [QSOTerm.eval_equiv t _ _ e]

/-- **Whether a term is nonzero is in PSPACE**: a sum is a disjunction, a
product a conjunction, a second-order sum an existential block, which a walk
guesses into its state, and a second-order product a universal one. -/
theorem posProblem_mem_PSPACE : ∀ {L : Language.{0, 0}} [L.IsRelational] (t : QSOTerm L),
    t.posProblem ∈ PSPACE
  | _, _, fo t => by
    refine (sotcDefinable_congr fun A _ _ => ?_).mpr (ofSentence_mem_PSPACE t.pos)
    exact (Nat.pos_iff_ne_zero.trans (QTerm.realize_pos t (default : Empty → A)).symm)
  | _, _, add s t =>
    mem_PSPACE_of_or (posProblem_mem_PSPACE s) (posProblem_mem_PSPACE t) fun A _ _ => by
      change 0 < s.eval A + t.eval A ↔ 0 < s.eval A ∨ 0 < t.eval A
      exact Nat.add_pos_iff_pos_or_pos
  | _, _, mul s t =>
    mem_PSPACE_of_and (posProblem_mem_PSPACE s) (posProblem_mem_PSPACE t) fun A _ _ => by
      change 0 < s.eval A * t.eval A ↔ 0 < s.eval A ∧ 0 < t.eval A
      rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
      exact mul_ne_zero_iff
  | _, _, sosum B t =>
    SOTCDefinable.exBlock (posProblem_mem_PSPACE t) fun A _ _ _ => by
      change 0 < eval (sosum B t) A ↔ _
      rw [eval]
      exact finsum_pos_iff_exists _
  | _, _, soprod B t => by
    refine (mem_PSPACE_compl_iff _).mp (SOTCDefinable.exBlock (Q := (posProblem t)ᶜ)
      ((mem_PSPACE_compl_iff _).mpr (posProblem_mem_PSPACE t)) fun A _ _ _ => ?_)
    change ¬0 < eval (soprod B t) A ↔ _
    rw [eval]
    exact (not_congr (finprod_pos_iff_forall _)).trans not_forall

end QSOTerm

/-! ### Sentences about a block -/

section BlockAll

variable {F : Language.{0, 0}} (B : SOBlock)

/-- One formula per relation variable of a block, each holding of every
tuple. -/
noncomputable def blockAll (ψ : ∀ i : B.ι, F.Formula (Fin (B.arity i))) : F.Sentence :=
  Formula.iInf fun i => Formula.iAlls (Fin (B.arity i)) ((ψ i).relabel Sum.inr)

theorem realize_blockAll (ψ : ∀ i : B.ι, F.Formula (Fin (B.arity i))) {A : Type}
    [F.Structure A] :
    A ⊨ blockAll B ψ ↔ ∀ (i : B.ι) (x : Fin (B.arity i) → A), (ψ i).Realize x := by
  rw [blockAll, Sentence.Realize, Formula.realize_iInf]
  refine forall_congr' fun i => ?_
  rw [Formula.realize_iAlls]
  refine forall_congr' fun x => ?_
  rw [Formula.realize_relabel]
  rfl

end BlockAll

/-! ### The value of an induction, guessed and checked -/

namespace StepDef

variable {L : Language.{0, 0}} (d : StepDef L)

/-- The same induction with another output sentence. -/
def withOut (φ : (L.sum d.B.lang).Sentence) : StepDef L :=
  ⟨d.B, d.step, φ⟩

/-- What an induction defines is isomorphism-invariant. -/
theorem pfpHolds_iso {M N : Type} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    d.PFPHolds M ↔ d.PFPHolds N :=
  d.pfpHolds_equiv e

/-- The problem an induction defines, with no order. -/
def pfpProblem [L.IsRelational] : DecisionProblem L where
  Holds := fun A inst => @PFPHolds L d A inst
  iso_invariant := fun e => d.pfpHolds_iso e

theorem pfpProblem_mem_PSPACE [L.IsRelational] : d.pfpProblem ∈ PSPACE :=
  (pfpDefinable_iff_mem_PSPACE _).mp
    (PFPDefinableFree.pfpDefinable ⟨d, fun _ _ _ _ => Iff.rfl⟩)

/-- The relation variable `i` of the block, as a formula. -/
def varF (i : d.B.ι) : (L.sum d.B.lang).Formula (Fin (d.B.arity i)) :=
  Relations.formula (Sum.inr ⟨i, rfl⟩) Term.var

/-- **The block is a fixed point of the step.** -/
noncomputable def fixS : (L.sum d.B.lang).Sentence :=
  blockAll d.B fun i => (d.step i).iff (d.varF i)

/-- **The block is empty.** -/
noncomputable def botS : (L.sum d.B.lang).Sentence :=
  blockAll d.B fun i => (d.varF i).not

/-- **Two copies of the block agree**: the one of the vocabulary and the one
an induction over that vocabulary computes. -/
noncomputable def eqS : ((L.sum d.B.lang).sum d.B.lang).Sentence :=
  blockAll d.B fun i =>
    (Relations.formula (Sum.inl (Sum.inr ⟨i, rfl⟩)) Term.var).iff
      (Relations.formula (Sum.inr ⟨i, rfl⟩) Term.var)

variable {A : Type} [instL : L.Structure A]

private theorem realize_varF (σ : d.B.Assignment A) (i : d.B.ι) (x : Fin (d.B.arity i) → A) :
    @Formula.Realize _ A (d.B.structure₁ (L := L) σ) _ (d.varF i) x ↔ σ i x := by
  let inst : (L.sum d.B.lang).Structure A := d.B.structure₁ (L := L) σ
  exact Formula.realize_rel.trans Iff.rfl

private theorem realize_fixS (σ : d.B.Assignment A) :
    @Sentence.Realize _ A (d.B.structure₁ (L := L) σ) d.fixS ↔ IsFixedPt d.next σ := by
  let inst : (L.sum d.B.lang).Structure A := d.B.structure₁ (L := L) σ
  refine (realize_blockAll d.B _).trans ?_
  constructor
  · intro h
    funext i x
    exact propext (Formula.realize_iff.mp (h i x))
  · intro h i x
    refine Formula.realize_iff.mpr ?_
    exact (iff_of_eq (congrFun (congrFun h i) x)).trans (d.realize_varF σ i x).symm

private theorem realize_botS (ρ : d.B.Assignment A) :
    @Sentence.Realize _ A (d.B.structure₁ (L := L) ρ) d.botS ↔ ρ = d.B.botAssign A := by
  let inst : (L.sum d.B.lang).Structure A := d.B.structure₁ (L := L) ρ
  refine (realize_blockAll d.B _).trans ?_
  constructor
  · intro h
    funext i x
    exact propext ⟨fun hx => Formula.realize_not.mp (h i x) hx, False.elim⟩
  · rintro rfl i x
    exact Formula.realize_not.mpr fun hx => hx

private theorem realize_eqS (ρ σ : d.B.Assignment A) :
    @Sentence.Realize _ A (@sumStructure (L.sum d.B.lang) d.B.lang A
      (d.B.structure₁ (L := L) ρ) (d.B.structure σ)) d.eqS ↔ ρ = σ := by
  let inst : ((L.sum d.B.lang).sum d.B.lang).Structure A :=
    @sumStructure (L.sum d.B.lang) d.B.lang A (d.B.structure₁ (L := L) ρ) (d.B.structure σ)
  refine (realize_blockAll d.B _).trans ?_
  constructor
  · intro h
    funext i x
    exact propext (Formula.realize_iff.mp (h i x))
  · rintro rfl i x
    exact Formula.realize_iff.mpr Iff.rfl

/-- The induction read over the expansion by its own block, comparing what it
computes with the block of the vocabulary. -/
noncomputable def limDef : StepDef (L.sum d.B.lang) :=
  (d.onLHom (LHom.sumInl : L →ᴸ L.sum d.B.lang)).withOut d.eqS

/-- The induction read over the expansion by its own block, with no output. -/
noncomputable def convDef : StepDef (L.sum d.B.lang) :=
  (d.onLHom (LHom.sumInl : L →ᴸ L.sum d.B.lang)).withOut ⊤

private theorem pfpHolds_limDef (ρ : d.B.Assignment A) :
    @PFPHolds _ d.limDef A (d.B.structure₁ (L := L) ρ) ↔
      ∃ n, IsFixedPt d.next (d.partStage A n) ∧ ρ = d.partStage A n := by
  let instF : (L.sum d.B.lang).Structure A := d.B.structure₁ (L := L) ρ
  have hexp : (LHom.sumInl : L →ᴸ L.sum d.B.lang).IsExpansionOn A := by
    let := d.B.structure ρ
    exact inferInstance
  refine exists_congr fun n => ?_
  have hp : @partStage _ d.limDef A instF n = d.partStage A n :=
    partStage_onLHom LHom.sumInl d instL instF hexp n
  refine and_congr ?_ ?_
  · change @next _ (d.onLHom LHom.sumInl) A instF (@partStage _ d.limDef A instF n) =
        @partStage _ d.limDef A instF n ↔ _
    rw [hp, next_onLHom LHom.sumInl d instL instF hexp]
    exact Iff.rfl
  · change @Sentence.Realize _ A (@sumStructure (L.sum d.B.lang) d.B.lang A instF
        (d.B.structure (@partStage _ d.limDef A instF n))) d.eqS ↔ _
    rw [hp]
    exact d.realize_eqS ρ _

private theorem pfpHolds_convDef (ρ : d.B.Assignment A) :
    @PFPHolds _ d.convDef A (d.B.structure₁ (L := L) ρ) ↔ d.PFPConverges A := by
  let instF : (L.sum d.B.lang).Structure A := d.B.structure₁ (L := L) ρ
  have hexp : (LHom.sumInl : L →ᴸ L.sum d.B.lang).IsExpansionOn A := by
    let := d.B.structure ρ
    exact inferInstance
  refine exists_congr fun n => ?_
  have hp : @partStage _ d.convDef A instF n = d.partStage A n :=
    partStage_onLHom LHom.sumInl d instL instF hexp n
  have hfix : IsFixedPt (@next _ d.convDef A instF) (@partStage _ d.convDef A instF n) ↔
      IsFixedPt d.next (d.partStage A n) := by
    change @next _ (d.onLHom LHom.sumInl) A instF (@partStage _ d.convDef A instF n) =
        @partStage _ d.convDef A instF n ↔ _
    rw [hp, next_onLHom LHom.sumInl d instL instF hexp]
    exact Iff.rfl
  constructor
  · rintro ⟨hf, -⟩
    exact hfix.mp hf
  · intro h
    exact ⟨hfix.mpr h, fun hh => hh⟩

end StepDef

/-! ### A term read at the value of an induction -/

section Value

variable {L : Language.{0, 0}} [L.IsRelational] (d : StepDef L) (t : QSOTerm (L.sum d.B.lang))

/-- **Whether a term is nonzero at the value of a partial fixed point.** -/
noncomputable def valProblem : DecisionProblem L where
  Holds := fun A inst => 0 < @QSOTerm.eval _ t A
    (@sumStructure L d.B.lang A inst (d.B.structure (@StepDef.pfpValue L d A inst)))
  iso_invariant := fun {M N} _ _ e => by
    rw [d.pfpValue_map e, ← QSOTerm.eval_equiv t _ _ (d.B.extendEquiv e (d.pfpValue M))]

/-- **Whether a term is nonzero at the value of a partial fixed point is in
PSPACE**: the value is guessed as a block, and checked to be the value – the
stable stage of the iteration, or the empty assignment if the iteration does
not converge – by conditions each of which is a partial fixed point. -/
theorem valProblem_mem_PSPACE : valProblem d t ∈ PSPACE := by
  have h1 : d.limDef.pfpProblem ⊓ t.posProblem ∈ PSPACE :=
    mem_PSPACE_of_and d.limDef.pfpProblem_mem_PSPACE t.posProblem_mem_PSPACE
      fun _ _ _ => Iff.rfl
  have h2 : DecisionProblem.ofSentence d.botS ⊓ d.convDef.pfpProblemᶜ ∈ PSPACE :=
    mem_PSPACE_of_and (ofSentence_mem_PSPACE d.botS)
      ((mem_PSPACE_compl_iff _).mpr d.convDef.pfpProblem_mem_PSPACE) fun _ _ _ => Iff.rfl
  have h3 : (DecisionProblem.ofSentence d.botS ⊓ d.convDef.pfpProblemᶜ) ⊓ t.posProblem ∈
      PSPACE := mem_PSPACE_of_and h2 t.posProblem_mem_PSPACE fun _ _ _ => Iff.rfl
  have h4 : ((d.limDef.pfpProblem ⊓ t.posProblem)ᶜ ⊓
      ((DecisionProblem.ofSentence d.botS ⊓ d.convDef.pfpProblemᶜ) ⊓ t.posProblem)ᶜ)ᶜ ∈
        PSPACE :=
    mem_PSPACE_of_or h1 h3 fun _ _ _ => by
      classical
      exact not_and_or.trans (or_congr not_not not_not)
  refine SOTCDefinable.exBlock h4 fun A _ _ _ => ?_
  have hR : ∀ ρ : d.B.Assignment A,
      @DecisionProblem.Holds _ _ ((d.limDef.pfpProblem ⊓ t.posProblem)ᶜ ⊓
        ((DecisionProblem.ofSentence d.botS ⊓ d.convDef.pfpProblemᶜ) ⊓ t.posProblem)ᶜ)ᶜ A
        (d.B.structure₁ ρ) ↔
      ((∃ n, IsFixedPt d.next (d.partStage A n) ∧ ρ = d.partStage A n) ∨
        (ρ = d.B.botAssign A ∧ ¬d.PFPConverges A)) ∧
      0 < @QSOTerm.eval _ t A (@sumStructure L d.B.lang A _ (d.B.structure ρ)) := by
    intro ρ
    classical
    refine (not_and_or.trans (or_congr not_not not_not)).trans ?_
    refine Iff.trans ?_ or_and_right.symm
    exact or_congr (and_congr (d.pfpHolds_limDef ρ) Iff.rfl)
      (and_congr (and_congr (d.realize_botS ρ) (not_congr (d.pfpHolds_convDef ρ))) Iff.rfl)
  constructor
  · intro h
    refine ⟨d.pfpValue A, (hR _).mpr ⟨?_, h⟩⟩
    by_cases hc : d.PFPConverges A
    · obtain ⟨n, hn⟩ := hc
      exact Or.inl ⟨n, hn, d.pfpValue_eq_of_isFixedPt A hn⟩
    · exact Or.inr ⟨d.pfpValue_eq_of_not_converges A hc, hc⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hval, hpos⟩ := (hR ρ).mp hρ
    have hρv : d.pfpValue A = ρ := by
      rcases hval with ⟨n, hn, hρn⟩ | ⟨hb, hc⟩
      · rw [hρn, d.pfpValue_eq_of_isFixedPt A hn]
      · rw [hb, d.pfpValue_eq_of_not_converges A hc]
    change 0 < @QSOTerm.eval _ t A (@sumStructure L d.B.lang A _ (d.B.structure (d.pfpValue A)))
    rw [hρv]
    exact hpos

end Value

/-! ### The two inclusions -/

section Main

variable {L : Language.{0, 0}} [L.IsRelational]

/-- **Whether a function of FPSPACE is nonzero is in PSPACE.** -/
theorem support_mem_PSPACE_of_mem_FPSPACE {C : CountingProblem L} (h : C ∈ FPSPACE) :
    C.support ∈ PSPACE := by
  have h' : FPSPACEDefinable C := h
  obtain ⟨d, hd⟩ := h'
  obtain ⟨e, he⟩ := (pfpDefinable_iff_mem_PSPACE _).mpr (valProblem_mem_PSPACE d.step d.out)
  refine (pfpDefinable_iff_mem_PSPACE _).mp
    ⟨e.onLHom (LHom.sumElim (LHom.id (L.sum Language.order)) LHom.sumInr), fun A _ _ _ _ => ?_⟩
  refine Iff.trans ?_ (StepDef.pfpHolds_onLHom _ e (sumOrderStructure (L.sum Language.order) A)
    (sumOrderStructure L A) inferInstance).symm
  refine Iff.trans ?_ (he A)
  rw [CountingProblem.support_iff, hd A]
  exact Iff.rfl

open Classical in
/-- **The indicator of a problem of PSPACE is in FPSPACE**: the output of a
definition in FO(PFP), conjoined with the sentence saying that the value is a
fixed point, which fails at the empty assignment of a diverging iteration. -/
theorem indicator_mem_FPSPACE {P : DecisionProblem L} (h : P ∈ PSPACE) :
    P.indicator ∈ FPSPACE := by
  obtain ⟨d, hd⟩ := (pfpDefinable_iff_mem_PSPACE P).mpr h
  refine ⟨⟨d, .fo (.ind (d.out ⊓ d.fixS))⟩, fun A _ _ _ _ => ?_⟩
  rw [DecisionProblem.indicator_apply, QPFPDef.value]
  simp only [QSOTerm.eval, QTerm.value, QTerm.eval]
  refine if_congr ((hd A).trans ?_) rfl rfl
  let inst : ((L.sum Language.order).sum d.B.lang).Structure A :=
    d.B.structure₁ (L := L.sum Language.order) (d.pfpValue A)
  refine Iff.trans ?_ Formula.realize_inf.symm
  refine Iff.trans ?_ (and_congr Iff.rfl (d.realize_fixS _).symm)
  by_cases hc : d.PFPConverges A
  · obtain ⟨n, hn⟩ := hc
    rw [d.pfpValue_eq_of_isFixedPt A hn]
    exact ⟨fun ⟨m, hm, ho⟩ => ⟨by rwa [d.partStage_eq_of_isFixedPt hn hm], hn⟩,
      fun ⟨ho, _⟩ => ⟨n, hn, ho⟩⟩
  · rw [d.pfpValue_eq_of_not_converges A hc]
    exact ⟨fun h' => absurd h'.converges hc, fun ⟨_, hf⟩ => absurd ⟨0, hf⟩ hc⟩

/-- **PSPACE is the nonzero problems of FPSPACE**, as PTIME is those of FP
(`DescriptiveComplexity.mem_PTIME_iff_exists_FP_support`) and NP those of
`#P` (`DescriptiveComplexity.mem_NP_iff_exists_sharpP_support`). -/
theorem mem_PSPACE_iff_exists_FPSPACE_support (P : DecisionProblem L) :
    P ∈ PSPACE ↔ ∃ C : CountingProblem L, C ∈ FPSPACE ∧
      ∀ (A : Type) [L.Structure A] [Finite A] [Nonempty A], C.support A ↔ P A := by
  constructor
  · intro h
    refine ⟨P.indicator, indicator_mem_FPSPACE h, fun A _ _ _ => ?_⟩
    rw [CountingProblem.support_iff, DecisionProblem.indicator_apply]
    by_cases hP : P A <;> simp [hP]
  · rintro ⟨C, hC, hCP⟩
    obtain ⟨spec, hspec⟩ := support_mem_PSPACE_of_mem_FPSPACE hC
    exact ⟨spec, fun A _ _ _ _ => (hCP A).symm.trans (hspec A)⟩

end Main

end DescriptiveComplexity
