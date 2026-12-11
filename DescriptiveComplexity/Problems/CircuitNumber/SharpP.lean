/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.CircuitNumber.Membership
public import DescriptiveComplexity.Problems.Cvp.StageCert
public import DescriptiveComplexity.Counting.QSOSharpP
import DescriptiveComplexity.Syntax
import all DescriptiveComplexity.Problems.CircuitNumber.Membership

/-!
# The number written by a circuit is in `#P`

`DescriptiveComplexity.circuitNumber_mem_sharpP`: the number written by a
circuit (`DescriptiveComplexity.CircuitNumber`) is the number of witnesses of
an existential second-order sentence. As every problem of FP reduces to it by
an ordered parsimonious reduction, this is what places FP inside `#P`
(`DescriptiveComplexity.FP_subset_sharpP`).

## The difficulty, and the certificate

The values of the gates are a *least* fixed point, a circuit being any
structure of the vocabulary, cycles included. A valuation of the gates that is
merely closed under the gate rules, or merely supported by them, is therefore
not determined by the circuit, and summing over such valuations would count
some circuits several times.

What is determined is the order in which the values are derived. The term sums
over a family of binary relations, and a first-order sentence
(`DescriptiveComplexity.CircNum.certS`) asks that they be the *stage
comparison* of the gate rules (`DescriptiveComplexity.StageComparison`): the
relation “this value is derived, and no later than that one”. Exactly one
family passes (`DescriptiveComplexity.StageComparison.isStageCert_iff`), so
the sum has one nonzero summand, the number itself
(`DescriptiveComplexity.CircNum.numSQ_value`).

The term is one of ΣQSO(FO), which captures `#P`
(`DescriptiveComplexity.mem_sharpP_iff_sqDefinable`): the products it uses to
weigh a digit are over elements, under the one second-order sum.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace CircNum

open Cvp StageComparison

/-! ### The certificate, as a sentence -/

/-- **The block of the stage comparison**: one binary relation variable per
pair of values, `(b, b')` comparing the gates deriving `b` with those deriving
`b'`. -/
@[reducible] def certBlock : SOBlock where
  ι := Bool × Bool
  arity := fun _ => 2

/-- The vocabulary of the certificate: numbered circuits, the order, and the
stage comparison. -/
abbrev certLang : Language := numLang.sum certBlock.lang

/-- A relation symbol of numbered circuits, in the vocabulary of the
certificate. -/
abbrev cSym {n : ℕ} (R : Language.numCircuit.Relations n) : certLang.Relations n :=
  Sum.inl (Sum.inl R)

/-- The stage comparison of the values `b` and `b'`, in the vocabulary of the
certificate. -/
abbrev cLe (b b' : Bool) : certLang.Relations 2 := Sum.inr (varSym certBlock (b, b'))

/-- “The value `b` at `x` comes no later than the value `b'` at `y`.” -/
def leF (b b' : Bool) {α : Type} (x y : α) : certLang.Formula α :=
  Relations.formula₂ (cLe b b') (Term.var x) (Term.var y)

/-- “The value `c` at `z` comes strictly before the value `b'` at `y`.” -/
def ltF (c b' : Bool) {α : Type} (z y : α) : certLang.Formula α :=
  leF c b' z y ⊓ ∼(leF b' c y z)

/-- **One round of the gate rules, as a formula**: “the value `b` is derived at
`x` from the values coming strictly before the value `b'` at `y`”. -/
noncomputable def stepF (b b' : Bool) {α : Type} (x y : α) : certLang.Formula α :=
  match b with
  | true => fo%[x, y]
      (cSym ncIsTrue)(x) ∨
      ((cSym ncIsAnd)(x) ∧ ∃ l, ∃ r, (cSym ncLeft)(x, l) ∧ (cSym ncRight)(x, r) ∧
        (ltF true b')⟨l, y⟩ ∧ (ltF true b')⟨r, y⟩) ∨
      ((cSym ncIsOr)(x) ∧ ∃ l, (cSym ncLeft)(x, l) ∧ (ltF true b')⟨l, y⟩) ∨
      ((cSym ncIsOr)(x) ∧ ∃ r, (cSym ncRight)(x, r) ∧ (ltF true b')⟨r, y⟩) ∨
      ((cSym ncIsNot)(x) ∧ ∃ i, (cSym ncLeft)(x, i) ∧ (ltF false b')⟨i, y⟩)
  | false => fo%[x, y]
      (cSym ncIsFalse)(x) ∨
      ((cSym ncIsAnd)(x) ∧ ∃ l, (cSym ncLeft)(x, l) ∧ (ltF false b')⟨l, y⟩) ∨
      ((cSym ncIsAnd)(x) ∧ ∃ r, (cSym ncRight)(x, r) ∧ (ltF false b')⟨r, y⟩) ∨
      ((cSym ncIsOr)(x) ∧ ∃ l, ∃ r, (cSym ncLeft)(x, l) ∧ (cSym ncRight)(x, r) ∧
        (ltF false b')⟨l, y⟩ ∧ (ltF false b')⟨r, y⟩) ∨
      ((cSym ncIsNot)(x) ∧ ∃ i, (cSym ncLeft)(x, i) ∧ (ltF true b')⟨i, y⟩)

/-- **The certificate**: “the guessed relations are the stage comparison of the
gate rules”, as the four conditions of
`DescriptiveComplexity.StageComparison.IsStageCert`. -/
noncomputable def certS : certLang.Sentence :=
  fo% ((⋀ b : Bool, ⋀ b' : Bool, ∀ x y, (leF b b')⟨x, y⟩ → (leF b b)⟨x, x⟩) ∧
      (⋀ a : Bool, ⋀ b : Bool, ⋀ c : Bool, ∀ x y z,
        (leF a b)⟨x, y⟩ → (leF b c)⟨y, z⟩ → (leF a c)⟨x, z⟩)) ∧
    (⋀ b : Bool, ⋀ b' : Bool, ∀ x y, (leF b b)⟨x, x⟩ → (leF b b')⟨x, y⟩ ∨ (leF b' b)⟨y, x⟩) ∧
    (⋀ b : Bool, ⋀ b' : Bool, ∀ x y, (leF b b')⟨x, y⟩ ↔ (stepF b b')⟨x, y⟩)

/-! ### The term -/

/-- “`g` is an output gate deriving `1`”, the derived values being those the
stage comparison puts below themselves. -/
noncomputable def cBitF : certLang.Formula (Empty ⊕ Fin 1) :=
  Relations.formula₁ (cSym ncOut) (Term.var (Sum.inr 0)) ⊓ leF true true (Sum.inr 0) (Sum.inr 0)

/-- “`h` is an output gate strictly below `g`”. -/
noncomputable def cLowF : certLang.Formula ((Empty ⊕ Fin 1) ⊕ Fin 1) :=
  Relations.formula₁ (cSym ncOut) (Term.var (Sum.inr 0)) ⊓
    ∼(Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0)))) ⊓
    Relations.formula₂ (cSym ncBelow) (Term.var (Sum.inr 0)) (Term.var (Sum.inl (Sum.inr 0)))

/-- “The outputs are linearly ordered.” -/
noncomputable def cOrdS : certLang.Sentence :=
  fo% ((∀ p, (cSym ncOut)(p) → (cSym ncBelow)(p, p)) ∧
      ∀ p, ∀ q, ∀ r, (cSym ncOut)(p) → (cSym ncOut)(q) → (cSym ncOut)(r) →
        (cSym ncBelow)(p, q) → (cSym ncBelow)(q, r) → (cSym ncBelow)(p, r)) ∧
    (∀ p, ∀ q, (cSym ncOut)(p) → (cSym ncOut)(q) → (cSym ncBelow)(p, q) →
      (cSym ncBelow)(q, p) → p ≐ q) ∧
    ∀ p, ∀ q, (cSym ncOut)(p) → (cSym ncOut)(q) → (cSym ncBelow)(p, q) ∨ (cSym ncBelow)(q, p)

/-- The term under the second-order sum: the certificate, and the number read
off the relations it holds of. -/
noncomputable def numInner : SQTerm certLang Empty :=
  .mul (.ind certS) (.mul (.ind cOrdS)
    (.sum 1 (.mul (.ind cBitF) (.prod 1 (.add (.ind cLowF) (.const 1))))))

/-- **The number written by a circuit, as a term of ΣQSO(FO)**:
`ΣX̄. [X̄ is the stage comparison] · [the outputs are linearly ordered] ·
Σg. [g holds the digit 1] · Πh. ([h is an output strictly below g] + 1)`. -/
noncomputable def numSQ : SQTerm numLang Empty :=
  .sosum certBlock numInner

/-! ### What the sentences say -/

section Realize

variable {A : Type} [Language.numCircuit.Structure A] [LinearOrder A]
  [certBlock.lang.Structure A]

/-- The comparison a structure of the block gives, on the values at gates. -/
def LeS (p q : Bool × A) : Prop :=
  RelMap (varSym certBlock (p.1, q.1)) ![p.2, q.2]

variable {α : Type} (v : α → A)

private theorem realize_leF (b b' : Bool) (x y : α) :
    (leF b b' x y).Realize v ↔ LeS (b, v x) (b', v y) := by
  rw [leF, Formula.realize_rel₂]
  exact Iff.rfl

private theorem realize_ltF (c b' : Bool) (z y : α) :
    (ltF c b' z y).Realize v ↔ (c, v z) ∈ {p : Bool × A | LeS p (b', v y) ∧ ¬LeS (b', v y) p} := by
  rw [ltF, Formula.realize_inf, Formula.realize_not, realize_leF, realize_leF]
  exact Iff.rfl

private theorem realize_stepF (b b' : Bool) (x y : α) :
    (stepF b b' x y).Realize v ↔
      GateStepAt {p : Bool × A | LeS p (b', v y) ∧ ¬LeS (b', v y) p} b (v x) := by
  cases b with
  | true =>
    rw [stepF]
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_iExs, realize_ltF,
      Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    exact or_congr Iff.rfl (or_congr (and_congr Iff.rfl
        ⟨fun ⟨l, r, h⟩ => ⟨l 0, r 0, h⟩, fun ⟨l, r, h⟩ => ⟨fun _ => l, fun _ => r, h⟩⟩)
      (or_congr (and_congr Iff.rfl
        ⟨fun ⟨l, h⟩ => ⟨l 0, h⟩, fun ⟨l, h⟩ => ⟨fun _ => l, h⟩⟩)
      (or_congr (and_congr Iff.rfl
        ⟨fun ⟨l, h⟩ => ⟨l 0, h⟩, fun ⟨l, h⟩ => ⟨fun _ => l, h⟩⟩)
      (and_congr Iff.rfl
        ⟨fun ⟨l, h⟩ => ⟨l 0, h⟩, fun ⟨l, h⟩ => ⟨fun _ => l, h⟩⟩))))
  | false =>
    rw [stepF]
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_iExs, realize_ltF,
      Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    exact or_congr Iff.rfl (or_congr (and_congr Iff.rfl
        ⟨fun ⟨l, h⟩ => ⟨l 0, h⟩, fun ⟨l, h⟩ => ⟨fun _ => l, h⟩⟩)
      (or_congr (and_congr Iff.rfl
        ⟨fun ⟨l, h⟩ => ⟨l 0, h⟩, fun ⟨l, h⟩ => ⟨fun _ => l, h⟩⟩)
      (or_congr (and_congr Iff.rfl
        ⟨fun ⟨l, r, h⟩ => ⟨l 0, r 0, h⟩, fun ⟨l, r, h⟩ => ⟨fun _ => l, fun _ => r, h⟩⟩)
      (and_congr Iff.rfl
        ⟨fun ⟨l, h⟩ => ⟨l 0, h⟩, fun ⟨l, h⟩ => ⟨fun _ => l, h⟩⟩))))

/-- **The certificate says that the guessed relations satisfy the four
conditions.** -/
private theorem realize_certS :
    Formula.Realize certS (default : Empty → A) ↔ IsStageCert (gateStep (A := A)) LeS := by
  rw [certS]
  simp only [Formula.realize_inf, Formula.realize_iInf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_sup, realize_leF, realize_stepF,
    Sum.elim_inr]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact
      { refl_of_le := fun {q q'} h => h1 q.1 q'.1 ![q.2, q'.2] h
        trans := fun {a b c} hab hbc => h2 a.1 b.1 c.1 ![a.2, b.2, c.2] hab hbc
        total := fun {q} q' h => h3 q.1 q'.1 ![q.2, q'.2] h
        step := fun q q' => h4 q.1 q'.1 ![q.2, q'.2] }
  · intro h
    exact ⟨⟨fun b b' w hw => h.refl_of_le (q := (b, w 0)) (q' := (b', w 1)) hw,
        fun a b c w hab hbc => h.trans (a := (a, w 0)) (b := (b, w 1)) (c := (c, w 2)) hab hbc⟩,
      fun b b' w hw => h.total (q := (b, w 0)) (b', w 1) hw,
      fun b b' w => h.step (b, w 0) (b', w 1)⟩

private theorem realize_cBitF (w : Fin 1 → A) :
    cBitF.Realize (Sum.elim (default : Empty → A) w) ↔
      RelMap ncOut ![w 0] ∧ LeS (true, w 0) (true, w 0) := by
  rw [cBitF, Formula.realize_inf, Formula.realize_rel₁, realize_leF]
  exact Iff.rfl

private theorem realize_cLowF (w u : Fin 1 → A) :
    cLowF.Realize (Sum.elim (Sum.elim (default : Empty → A) w) u) ↔ LowerOut (w 0) (u 0) := by
  rw [cLowF, Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal]
  exact and_assoc

private theorem realize_cOrdS : Formula.Realize cOrdS (default : Empty → A) ↔ OutOrder A := by
  rw [cOrdS, OutOrder]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine and_assoc.trans (and_congr ⟨fun h a => h fun _ => a, fun h i => h (i 0)⟩
    (and_congr ⟨fun h a b c => h (fun _ => a) (fun _ => b) fun _ => c,
        fun h i j k => h (i 0) (j 0) (k 0)⟩
      (and_congr ⟨fun h a b => h (fun _ => a) fun _ => b, fun h i j => h (i 0) (j 0)⟩
        ⟨fun h a b => h (fun _ => a) fun _ => b, fun h i j => h (i 0) (j 0)⟩)))

open Classical in
/-- The value of the term under the second-order sum: nothing unless the
relations are the stage comparison, and then the number they write. -/
private theorem eval_numInner [Finite A] :
    numInner.eval A (default : Empty → A) =
      if IsStageCert (gateStep (A := A)) LeS then
        (if OutOrder A then
          ∑ᶠ g : A, if RelMap ncOut ![g] ∧ LeS (true, g) (true, g) then 2 ^ outRank g else 0
        else 0)
      else 0 := by
  have hprod : ∀ w : Fin 1 → A,
      ∏ᶠ u : Fin 1 → A, ((if LowerOut (w 0) (u 0) then 1 else 0) + 1) = 2 ^ outRank (w 0) :=
    fun w => (finprod_comp_equiv (Equiv.funUnique (Fin 1) A)
      (f := fun h => (if LowerOut (w 0) h then 1 else 0) + 1)).trans
        (finprod_boole_add_one _)
  rw [numInner]
  simp only [SQTerm.eval, realize_cBitF, realize_cLowF, hprod, ite_mul, one_mul, zero_mul]
  exact if_congr realize_certS (if_congr realize_cOrdS
    (finsum_comp_equiv (Equiv.funUnique (Fin 1) A)
      (f := fun g => if RelMap ncOut ![g] ∧ LeS (true, g) (true, g) then 2 ^ outRank g else 0))
    rfl) rfl

end Realize

/-! ### The value of the term -/

section Value

variable {A : Type} [Language.numCircuit.Structure A]

/-- **The stage comparison of the gate rules**, as an assignment of the
block. -/
def stageAssign : certBlock.Assignment A :=
  fun i x => stageLe (gateStep (A := A)) (i.1, x 0) (i.2, x 1)

/-- **Exactly one assignment passes the certificate**: the stage comparison. -/
private theorem isStageCert_leS_iff [Finite A] (ρ : certBlock.Assignment A) :
    IsStageCert (gateStep (A := A)) (@LeS A (certBlock.structure ρ)) ↔ ρ = stageAssign := by
  constructor
  · intro h
    have heq := h.eq_stageLe gateStep_mono
    funext i x
    have hx : x = ![x 0, x 1] :=
      funext fun j => (Fin.forall_fin_two (p := fun j => x j = ![x 0, x 1] j)).mpr ⟨rfl, rfl⟩ j
    have h2 : ρ i ![x 0, x 1] = stageLe (gateStep (A := A)) (i.1, x 0) (i.2, x 1) :=
      congrFun (congrFun heq (i.1, x 0)) (i.2, x 1)
    exact (congrArg (ρ i) hx).trans h2
  · rintro rfl
    exact isStageCert_stageLe gateStep_mono

/-- **The term computes the number written by the circuit.** -/
theorem numSQ_value [LinearOrder A] [Finite A] : numSQ.value A = circuitNumber A := by
  classical
  rw [SQTerm.value, numSQ, SQTerm.eval]
  rw [finsum_eq_single _ (stageAssign (A := A)) fun ρ hρ => ?_]
  · refine (@eval_numInner A _ _ (certBlock.structure stageAssign) _).trans ?_
    rw [ite_eq_left ((isStageCert_leS_iff _).mpr rfl), circuitNumber]
    refine if_congr Iff.rfl (finsum_congr fun g => if_congr (and_congr Iff.rfl ?_) rfl rfl) rfl
    exact (stageLe_self_iff (T := gateStep (A := A)) (true, g)).trans gateVal_iff_mem_lfpSet.symm
  · refine (@eval_numInner A _ _ (certBlock.structure ρ) _).trans ?_
    exact ite_eq_right fun h => hρ ((isStageCert_leS_iff ρ).mp h)

end Value

end CircNum

/-- **The number written by a circuit is ΣQSO(FO)-definable**: one sum over
the stage comparisons of the gate rules, of which there is exactly one. -/
theorem circuitNumber_sqDefinable : SQDefinable CircuitNumber :=
  ⟨CircNum.numSQ, fun _A _ _ _ _ => CircNum.numSQ_value.symm⟩

/-- **The number written by a circuit is in `#P`.** -/
theorem circuitNumber_mem_sharpP : CircuitNumber ∈ SharpP :=
  (mem_sharpP_iff_sqDefinable _).mpr circuitNumber_sqDefinable

end DescriptiveComplexity
