/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.PIT.RowSem
public import DescriptiveComplexity.Randomized.PIT.Bits
public import DescriptiveComplexity.Counting.Digits.ProdSweep
public import DescriptiveComplexity.Counting.Digits.Div
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.ProdSem
import all DescriptiveComplexity.Counting.Digits.ProdSweep
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.FixedPointStep
import all DescriptiveComplexity.OrderWalk

/-!
# The verifier of the randomized test, as an induction

The random choices are two relations (`DescriptiveComplexity.Pit.pitB`): `X`,
of arity `1 + 5`, gives each gate the digits of a number below `2 ^ n⁵`, its
coordinate of the point; `U`, of arity `8 + 5`, gives each `8`-tuple `w` the
digits of a number `u_w` below `2 ^ n⁵`, and `u_w + 1` is a modulus.

The verifier is an inflationary induction over the circuit, ordered and expanded
by the random relations, in two strata:

* the gates with a value (`DescriptiveComplexity.Pit.hvDef`), a least fixed
  point: the inputs, and the operation gates whose arguments have one;
* the **residue sweep**: for every modulus `w`, the rows of
  `DescriptiveComplexity.Pit.rowPhi`, along the stages, the gates and the digit
  positions, each row a formula of the rows before it
  (`DescriptiveComplexity.Pit.rowTheta`).

Digit positions are `6`-tuples, and a random number, written with `5`-tuples,
is read at the positions whose first coordinate is the least element
(`DescriptiveComplexity.Pit.tupBits_cons`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

namespace Pit

/-! ### The random relations -/

/-- **The random relations**: `true` is the point (a gate, then a digit
position of `5` coordinates), `false` the moduli (an `8`-tuple, then a digit
position). -/
@[reducible] def pitB : SOBlock where
  ι := Bool
  arity := fun b => cond b 6 13

/-- The circuit, expanded by the random relations. -/
abbrev PK : Language.{0, 0} :=
  Language.arithCircuit.sum pitB.lang

/-- The expanded circuit, ordered. -/
abbrev PM : Language.{0, 0} :=
  PK.sum Language.order

/-- A symbol of the circuit, in the ordered expansion. -/
abbrev cSym {n : ℕ} (s : Language.arithCircuit.Relations n) : PM.Relations n :=
  Sum.inl (Sum.inl s)

/-- The random point. -/
abbrev xSym : PM.Relations 6 :=
  Sum.inl (Sum.inr ⟨true, rfl⟩)

/-- The random moduli. -/
abbrev uSym : PM.Relations 13 :=
  Sum.inl (Sum.inr ⟨false, rfl⟩)

/-- The random point, in the block. -/
abbrev xRel : pitB.lang.Relations 6 :=
  ⟨true, rfl⟩

/-- The random moduli, in the block. -/
abbrev uRel : pitB.lang.Relations 13 :=
  ⟨false, rfl⟩

/-- An atom of the circuit. -/
def cF {γ : Type} {n : ℕ} (s : Language.arithCircuit.Relations n) (ts : Fin n → γ) :
    PM.Formula γ :=
  Relations.formula (cSym s) fun k => Term.var (ts k)

/-- “The gate is an input.” -/
def leafF {γ : Type} (g : γ) : PM.Formula γ :=
  cF acIsVar ![g] ⊔ cF acIsOne ![g]

/-- “The gate is an operation.” -/
def opF {γ : Type} (g : γ) : PM.Formula γ :=
  cF acIsAdd ![g] ⊔ cF acIsSub ![g] ⊔ cF acIsMul ![g]

section Sem

variable {A : Type} [Language.arithCircuit.Structure A] [pitB.lang.Structure A]
  [LinearOrder A]

section Numbers

variable [Finite A]

/-- The coordinate of a gate in the random point. -/
noncomputable def xOf (g : A) : ℕ :=
  ((bitsEquiv (P := Lex (Fin 5 → A))).symm fun q =>
    RelMap xRel (Fin.cons g (ofLex q) : Fin 6 → A) : ℕ)

/-- The number a tuple has among the random moduli, less one. -/
noncomputable def uOf (w : Fin 8 → A) : ℕ :=
  ((bitsEquiv (P := Lex (Fin 5 → A))).symm fun q =>
    RelMap uRel (Fin.append w (ofLex q) : Fin 13 → A) : ℕ)

omit [Language.arithCircuit.Structure A] in
theorem xOf_lt (g : A) : xOf g < 2 ^ Nat.card (Lex (Fin 5 → A)) := by
  exact Fin.isLt _

omit [Language.arithCircuit.Structure A] in
theorem uOf_lt (w : Fin 8 → A) : uOf w < 2 ^ Nat.card (Lex (Fin 5 → A)) := by
  exact Fin.isLt _

omit [Language.arithCircuit.Structure A] in
/-- The digits of a coordinate of the point, at a position of `6`
coordinates. -/
theorem tupBits_xOf (g : A) (j : Fin 6 → A) :
    tupBits (xOf g) j ↔ (∀ b : A, j 0 ≤ b) ∧ RelMap xRel (Fin.cons g (Fin.tail j) : Fin 6 → A) := by
  have h := tupBits_cons (xOf_lt g) (j 0) (Fin.tail j)
  rw [Fin.cons_self_tail] at h
  refine h.trans (and_congr Iff.rfl ?_)
  exact bitsOf_bitsEquiv_symm _ _

omit [Language.arithCircuit.Structure A] in
/-- The digits of a modulus less one, at a position of `6` coordinates. -/
theorem tupBits_uOf (w : Fin 8 → A) (j : Fin 6 → A) :
    tupBits (uOf w) j ↔
      (∀ b : A, j 0 ≤ b) ∧ RelMap uRel (Fin.append w (Fin.tail j) : Fin 13 → A) := by
  have h := tupBits_cons (uOf_lt w) (j 0) (Fin.tail j)
  rw [Fin.cons_self_tail] at h
  refine h.trans (and_congr Iff.rfl ?_)
  exact bitsOf_bitsEquiv_symm _ _

end Numbers

variable {γ : Type}

theorem realize_cF {n : ℕ} (s : Language.arithCircuit.Relations n) (ts : Fin n → γ)
    (v : γ → A) : (cF s ts).Realize v ↔ RelMap s fun k => v (ts k) := by
  rw [cF, Formula.realize_rel]
  rfl

theorem realize_leafF (g : γ) (v : γ → A) : (leafF g).Realize v ↔ IsLeaf (v g) := by
  rw [leafF, Formula.realize_sup, realize_cF, realize_cF, IsLeaf]
  refine or_congr (iff_of_eq ?_) (iff_of_eq ?_) <;>
    exact congrArg _ (funext fun k => by fin_cases k; rfl)

theorem realize_opF (g : γ) (v : γ → A) :
    (opF g).Realize v ↔
      RelMap acIsAdd ![v g] ∨ RelMap acIsSub ![v g] ∨ RelMap acIsMul ![v g] := by
  rw [opF, Formula.realize_sup, Formula.realize_sup, realize_cF, realize_cF, realize_cF,
    or_assoc]
  refine or_congr (iff_of_eq ?_) (or_congr (iff_of_eq ?_) (iff_of_eq ?_)) <;>
    exact congrArg _ (funext fun k => by fin_cases k; rfl)

end Sem

/-! ### Numbers as formulas -/

section NumF

variable {N : Language.{0, 0}} (ι : PM →ᴸ N) {γ : Type}

/-- A formula without position, as a number formula. -/
def pf (φ : N.Formula γ) : N.Formula (γ ⊕ Fin 6) :=
  Formula.relabel Sum.inl φ

/-- A number formula, read at a position given by variables. -/
def atPos (ν : N.Formula (γ ⊕ Fin 6)) (ps : Fin 6 → γ) : N.Formula (γ ⊕ Fin 6) :=
  Formula.relabel (Sum.elim Sum.inl (Sum.inl ∘ ps)) ν

/-- **A modulus less one**, as a number formula. -/
noncomputable def uNum (ws : Fin 8 → γ) : N.Formula (γ ⊕ Fin 6) :=
  ι.onFormula (minF (Sum.inr 0) ⊓
    Relations.formula uSym fun k : Fin 13 =>
      Term.var ((Fin.append (Sum.inl ∘ ws : Fin 8 → γ ⊕ Fin 6)
        (fun k : Fin 5 => (Sum.inr k.succ : γ ⊕ Fin 6)) : Fin 13 → γ ⊕ Fin 6) k))

/-- **A modulus**, as a number formula. -/
noncomputable def mNum (ws : Fin 8 → γ) : N.Formula (γ ⊕ Fin 6) :=
  addF ι (uNum ι ws) (ι.onFormula (minTupF Sum.inr))

/-- **The digit of an input**, at a position given by variables. -/
noncomputable def leafBitF (gs : γ) (js : Fin 6 → γ) : N.Formula γ :=
  ι.onFormula ((cF acIsVar ![gs] ⊓ (minF (js 0) ⊓
      Relations.formula xSym fun k : Fin 6 =>
        Term.var ((Fin.cons gs (js ∘ Fin.succ) : Fin 6 → γ) k))) ⊔
    (cF acIsOne ![gs] ⊓ minTupF js))

/-- **Addition modulo a number**, as a formula. -/
noncomputable def addModF (ν₁ ν₂ ν₃ : N.Formula (γ ⊕ Fin 6)) : N.Formula (γ ⊕ Fin 6) :=
  subF ι (addF ι ν₁ ν₂) ν₃ ⊔ (Digits.ltF ι (addF ι ν₁ ν₂) ν₃ ⊓ addF ι ν₁ ν₂)

variable {A : Type} [Language.arithCircuit.Structure A] [pitB.lang.Structure A]
  [LinearOrder A] [N.Structure A] [ι.IsExpansionOn A]

omit [Language.arithCircuit.Structure A] [pitB.lang.Structure A] [LinearOrder A]
  [ι.IsExpansionOn A] in
theorem realize_pf (φ : N.Formula γ) (v : γ → A) (p : Fin 6 → A) :
    (pf φ).Realize (Sum.elim v p) ↔ φ.Realize v := by
  rw [pf, Formula.realize_relabel]
  rfl

omit [Language.arithCircuit.Structure A] [pitB.lang.Structure A] [LinearOrder A]
  [ι.IsExpansionOn A] in
theorem realize_atPos (ν : N.Formula (γ ⊕ Fin 6)) (ps : Fin 6 → γ) (v : γ → A)
    (p : Fin 6 → A) :
    (atPos ν ps).Realize (Sum.elim v p) ↔ ν.Realize (Sum.elim v (v ∘ ps)) := by
  rw [atPos, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext x
  rcases x with x | x <;> rfl

variable [Finite A]

theorem realize_uNum (ws : Fin 8 → γ) (v : γ → A) (p : Fin 6 → A) :
    (uNum ι ws).Realize (Sum.elim v p) ↔ tupBits (uOf (v ∘ ws)) p := by
  rw [uNum, LHom.realize_onFormula, Formula.realize_inf, realize_minF, Formula.realize_rel,
    tupBits_uOf]
  refine and_congr Iff.rfl (iff_of_eq (congrArg (RelMap uRel) ?_))
  exact Digits.comp_append (Sum.elim v p) (Sum.inl ∘ ws) (fun k : Fin 5 => Sum.inr k.succ)

theorem realize_mNum (ws : Fin 8 → γ) (v : γ → A) (p : Fin 6 → A) :
    (mNum ι ws).Realize (Sum.elim v p) ↔ tupBits (uOf (v ∘ ws) + 1) p := by
  rw [mNum, realize_addF, ← addSet_tupBits]
  refine iff_of_eq (congrArg₂ (fun X Y => AddSet X Y p) ?_ ?_)
  · exact funext fun p' => propext (realize_uNum ι ws v p')
  · refine funext fun p' => propext ?_
    rw [LHom.realize_onFormula, realize_minTupF, ← tup_isBot_iff, tupBits_one]
    rfl

theorem realize_leafBitF (gs : γ) (js : Fin 6 → γ) (v : γ → A) :
    (leafBitF ι gs js).Realize v ↔ leafBit xOf (v gs) (v ∘ js) := by
  rw [leafBitF, LHom.realize_onFormula, Formula.realize_sup, Formula.realize_inf,
    Formula.realize_inf, Formula.realize_inf, realize_cF, realize_cF, realize_minF,
    realize_minTupF, Formula.realize_rel, leafBit, tupBits_xOf, ← tup_isBot_iff]
  simp only [Term.realize_var]
  have h1 : (fun k : Fin 1 => v (![gs] k)) = ![v gs] := funext fun k => by fin_cases k; rfl
  have h2 : (fun k : Fin 6 => v ((Fin.cons gs (js ∘ Fin.succ) : Fin 6 → γ) k)) =
      (Fin.cons (v gs) (Fin.tail (v ∘ js)) : Fin 6 → A) :=
    funext fun k => by refine Fin.cases ?_ (fun k => ?_) k <;> rfl
  rw [h1, h2]
  rfl

theorem realize_addModF (ν₁ ν₂ ν₃ : N.Formula (γ ⊕ Fin 6)) (v : γ → A) (p : Fin 6 → A) :
    (addModF ι ν₁ ν₂ ν₃).Realize (Sum.elim v p) ↔
      AddModSet (fun p' => ν₁.Realize (Sum.elim v p')) (fun p' => ν₂.Realize (Sum.elim v p'))
        (fun p' => ν₃.Realize (Sum.elim v p')) p := by
  have hA : (fun p' => (addF ι ν₁ ν₂).Realize (Sum.elim v p')) =
      AddSet (fun p' => ν₁.Realize (Sum.elim v p')) (fun p' => ν₂.Realize (Sum.elim v p')) :=
    funext fun p' => propext (realize_addF ι ν₁ ν₂ v p')
  rw [addModF, Formula.realize_sup, Formula.realize_inf, realize_subF, Digits.realize_ltF, hA,
    realize_addF, AddModSet]

end NumF

/-! ### The gates with a value -/

/-- The block of the first stratum: the gates with a value. -/
@[reducible] def hvB : SOBlock where
  ι := Unit
  arity := fun _ => 1

/-- The symbol of the gates with a value. -/
abbrev hSym : (PM.sum hvB.lang).Relations 1 :=
  Sum.inr ⟨(), rfl⟩

/-- The step of the first stratum: an input, or an operation gate whose
arguments have a value. -/
noncomputable def hvStep : (PM.sum hvB.lang).Formula (Fin 1) :=
  LHom.sumInl.onFormula (leafF 0) ⊔
    Formula.iExs (Fin 2)
      (LHom.sumInl.onFormula
          ((cF acLeft ![Sum.inl 0, Sum.inr 0] ⊓ cF acRight ![Sum.inl 0, Sum.inr 1]) ⊓
            opF (Sum.inl 0)) ⊓
        (Relations.formula hSym ![Term.var (Sum.inr 0)] ⊓
          Relations.formula hSym ![Term.var (Sum.inr 1)]))

/-- **The first stratum**: the gates with a value, as a least fixed point. -/
@[reducible] noncomputable def hvDef : StepDef PM where
  B := hvB
  step := fun _ => hvStep
  out := ⊤

section HasVal

variable {A : Type} [Language.arithCircuit.Structure A] [pitB.lang.Structure A]
  [LinearOrder A]

private theorem next_hvDef (ρ : hvB.Assignment A) (x : Fin 1 → A) :
    hvDef.next ρ () x ↔ IsLeaf (x 0) ∨
      ∃ l r : A, RelMap acLeft ![x 0, l] ∧ RelMap acRight ![x 0, r] ∧
        (RelMap acIsAdd ![x 0] ∨ RelMap acIsSub ![x 0] ∨ RelMap acIsMul ![x 0]) ∧
        ρ () ![l] ∧ ρ () ![r] := by
  let := hvB.structure₁ (L := PM) ρ
  change hvStep.Realize x ↔ _
  rw [hvStep, Formula.realize_sup, LHom.realize_onFormula, realize_leafF,
    Formula.realize_iExs]
  refine or_congr Iff.rfl ⟨fun ⟨u, hu⟩ => ⟨u 0, u 1, ?_⟩, fun ⟨l, r, h⟩ => ⟨![l, r], ?_⟩⟩
  · simp only [Formula.realize_inf, LHom.realize_onFormula, realize_cF, realize_opF,
      Formula.realize_rel] at hu
    obtain ⟨⟨⟨hl, hr⟩, hop⟩, h1, h2⟩ := hu
    refine ⟨(iff_of_eq (congrArg _ (funext fun k => ?_))).mp hl,
      (iff_of_eq (congrArg _ (funext fun k => ?_))).mp hr, hop, ?_, ?_⟩
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · exact (iff_of_eq (congrArg _ (funext fun k => by fin_cases k; rfl))).mp h1
    · exact (iff_of_eq (congrArg _ (funext fun k => by fin_cases k; rfl))).mp h2
  · obtain ⟨hl, hr, hop, h1, h2⟩ := h
    simp only [Formula.realize_inf, LHom.realize_onFormula, realize_cF, realize_opF,
      Formula.realize_rel]
    refine ⟨⟨⟨(iff_of_eq (congrArg _ (funext fun k => ?_))).mp hl,
      (iff_of_eq (congrArg _ (funext fun k => ?_))).mp hr⟩, hop⟩, ?_, ?_⟩
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
    · exact (iff_of_eq (congrArg _ (funext fun k => by fin_cases k; rfl))).mp h1
    · exact (iff_of_eq (congrArg _ (funext fun k => by fin_cases k; rfl))).mp h2

omit [pitB.lang.Structure A] [LinearOrder A] in
private theorem hasVal_zero_iff {g : A} : HasVal 0 g ↔ IsLeaf g := by
  constructor
  · rintro ⟨P, hP⟩
    rcases valAt_zero_iff.mp hP with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, valAt_zero_iff.mpr (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨_, valAt_zero_iff.mpr (Or.inr ⟨h, rfl⟩)⟩

/-- The stages of the first stratum are the stages of the values. -/
theorem hvDef_inflStage (s : ℕ) (x : Fin 1 → A) :
    hvDef.inflStage A (s + 1) () x ↔ HasVal s (x 0) := by
  induction s generalizing x with
  | zero =>
    rw [StepDef.inflStage_succ]
    change False ∨ _ ↔ _
    rw [false_or, next_hvDef, hasVal_zero_iff]
    exact ⟨fun h => h.elim id fun ⟨_, _, _, _, _, h, _⟩ => h.elim, Or.inl⟩
  | succ s ih =>
    rw [StepDef.inflStage_succ]
    change hvDef.inflStage A (s + 1) () x ∨ hvDef.next (hvDef.inflStage A (s + 1)) () x ↔ _
    rw [ih, next_hvDef, hasVal_succ_iff, hasVal_zero_iff]
    constructor
    · rintro (h | h | ⟨l, r, hl, hr, hop, h1, h2⟩)
      · obtain ⟨P, hP⟩ := h
        have h' : HasVal (s + 1) (x 0) := ⟨P, valAt_mono (Nat.le_succ s) hP⟩
        rw [hasVal_succ_iff, hasVal_zero_iff] at h'
        exact h'
      · exact Or.inl h
      · rw [ih] at h1 h2
        exact Or.inr ⟨l, r, hl, hr, h1, h2, hop⟩
    · rintro (h | ⟨l, r, hl, hr, h1, h2, hop⟩)
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨l, r, hl, hr, hop, ?_, ?_⟩)
        · rw [ih]
          exact h1
        · rw [ih]
          exact h2

/-- **The limit of the first stratum**: the gates with a value at stage
`n - 1`. -/
theorem hvDef_inflLimit [Finite A] (x : Fin 1 → A) :
    hvDef.inflLimit A () x ↔ HasVal (Nat.card A - 1) (x 0) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.elim
    | succ n => exact hasVal_pred_card ((hvDef_inflStage n x).mp hn)
  · intro h
    exact ⟨_, (hvDef_inflStage _ x).mpr h⟩

end HasVal

/-! ### The residue sweep -/

/-- The block of the residue sweep: the parameters are a modulus `w`, the
index a stage, a gate and a digit position, then comes the position of the
row. -/
abbrev sB : SOBlock :=
  sweepBlock 8 (2 + 6) 6

/-- The vocabulary of the formulas of the residue sweep. -/
noncomputable abbrev NS : Language.{0, 0} :=
  (PM.sum hvDef.B.lang).sum sB.lang

/-- The ordered expansion, inside the residue sweep. -/
noncomputable abbrev ιS : PM →ᴸ NS :=
  sweepHom hvDef 8 (2 + 6) 6

section RowF

variable {γ : Type}

/-- **The row above**: the row of the next digit position, for the same
modulus, stage and gate. -/
noncomputable def aboveNum (ws : Fin 8 → γ) (us : Fin 2 → γ) (js : Fin 6 → γ) :
    NS.Formula (γ ⊕ Fin 6) :=
  exMid (m := 6)
    (ιS.onFormula (succTupF (L := PK) (Sum.inl ∘ Sum.inl ∘ js) (Sum.inl ∘ Sum.inr)) ⊓
      rowAt (Sum.inl ∘ Sum.inl ∘ ws) (Fin.append (Sum.inl ∘ Sum.inl ∘ us) (Sum.inl ∘ Sum.inr))
        Sum.inr)

/-- **The last row** of a stage and a gate: that of the least position. -/
noncomputable def finNum (ws : Fin 8 → γ) (ds gs : γ) : NS.Formula (γ ⊕ Fin 6) :=
  exMid (m := 6)
    (ιS.onFormula (minTupF (L := PK) (Sum.inl ∘ Sum.inr)) ⊓
      rowAt (Sum.inl ∘ Sum.inl ∘ ws)
        (Fin.append (Sum.inl ∘ Sum.inl ∘ ![ds, gs]) (Sum.inl ∘ Sum.inr)) Sum.inr)

/-- **The row of an operation gate**, from the stage `ds` before and the
arguments `ls`, `rs`. -/
noncomputable def opBodyF (ws : Fin 8 → γ) (us : Fin 2 → γ) (js : Fin 6 → γ)
    (gs ds ls rs : γ) : NS.Formula (γ ⊕ Fin 6) :=
  (pf (ιS.onFormula (cF acIsAdd ![gs])) ⊓
      addModF ιS (finNum ws ds ls) (finNum ws ds rs) (mNum ιS ws)) ⊔
    (pf (ιS.onFormula (∼(cF acIsAdd ![gs]) ⊓ cF acIsSub ![gs])) ⊓
      addModF ιS (finNum ws ds ls) (subF ιS (mNum ιS ws) (finNum ws ds rs)) (mNum ιS ws)) ⊔
    (pf (ιS.onFormula ((∼(cF acIsAdd ![gs]) ⊓ ∼(cF acIsSub ![gs])) ⊓ cF acIsMul ![gs])) ⊓
      addModF ιS (divStepF ιS (aboveNum ws us js) ⊥ (mNum ιS ws))
        (atPos (finNum ws ds ls) js ⊓ finNum ws ds rs) (mNum ιS ws))

/-- The gate of a row. -/
abbrev gV : Fin 8 ⊕ Fin (2 + 6) :=
  Sum.inr (Fin.castAdd 6 1)

/-- The stage of a row. -/
abbrev dV : Fin 8 ⊕ Fin (2 + 6) :=
  Sum.inr (Fin.castAdd 6 0)

/-- **The formula of a row**, realizing `DescriptiveComplexity.Pit.rowPhi`. -/
noncomputable def rowTheta : NS.Formula ((Fin 8 ⊕ Fin (2 + 6)) ⊕ Fin 6) :=
  (pf (ιS.onFormula (leafF gV)) ⊓
      divStepF ιS (aboveNum Sum.inl (Sum.inr ∘ Fin.castAdd 6) (Sum.inr ∘ Fin.natAdd 2))
        (leafBitF ιS gV (Sum.inr ∘ Fin.natAdd 2)) (mNum ιS Sum.inl)) ⊔
    (pf (ιS.onFormula (∼(leafF gV))) ⊓
      exMid (m := 3)
        (pf (ιS.onFormula ((succF (Sum.inr 0) (Sum.inl dV) ⊓
            cF acLeft ![Sum.inl gV, Sum.inr 1]) ⊓ cF acRight ![Sum.inl gV, Sum.inr 2])) ⊓
          opBodyF (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Fin.castAdd 6)
            (Sum.inl ∘ Sum.inr ∘ Fin.natAdd 2) (Sum.inl gV) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)))

end RowF

section RowSem

variable {A : Type} [Language.arithCircuit.Structure A] [pitB.lang.Structure A]
  [LinearOrder A] (ρs : sB.Assignment A) {γ : Type}

/-- The structure the formulas of the residue sweep are read in. -/
noncomputable abbrev sStr : NS.Structure A :=
  @SOBlock.structure₁ (PM.sum hvDef.B.lang) sB A (ctxStr hvDef A) ρs

/-- The rows, as the sweep holds them. -/
def rowsOf (w : Fin 8 → A) : (Fin (2 + 6) → A) → (Fin 6 → A) → Prop :=
  fun i₀ p' => ρs true (j3 w i₀ p')

theorem isExpansionOn_ιS : @LHom.IsExpansionOn _ _ ιS A _ (sStr ρs) := by
  let := hvDef.B.structure (hvDef.inflLimit A)
  let := sB.structure ρs
  exact Digits.isExpansionOn_comp _ _ A

theorem realize_aboveNum (ws : Fin 8 → γ) (us : Fin 2 → γ) (js : Fin 6 → γ) (v : γ → A)
    (p : Fin 6 → A) (i : Fin (2 + 6) → A) (hu : ut i = v ∘ us) (hj : jt i = v ∘ js) :
    @Formula.Realize _ A (sStr ρs) _ (aboveNum ws us js) (Sum.elim v p) ↔
      aboveR i (rowsOf ρs (v ∘ ws)) p := by
  have hrow : ∀ j' : Fin 6 → A,
      @Formula.Realize _ A (sStr ρs) _
        (rowAt (Sum.inl ∘ Sum.inl ∘ ws) (Fin.append (Sum.inl ∘ Sum.inl ∘ us) (Sum.inl ∘ Sum.inr))
          Sum.inr) (Sum.elim (Sum.elim v j') p) ↔ rowsOf ρs (v ∘ ws) (Fin.append (ut i) j') p := by
    intro j'
    refine (@Digits.realize_rowAt (PM.sum hvDef.B.lang) 8 (2 + 6) 6 _ A (ctxStr hvDef A) ρs
      _ _ _ _).trans (iff_of_eq (congrArg (fun x => ρs true (j3 (v ∘ ws) x p)) ?_))
    rw [hu]
    exact Digits.comp_append _ _ _
  let := sStr ρs
  have := isExpansionOn_ιS ρs
  refine (Digits.realize_exMid _ v p).trans (exists_congr fun j' => ?_)
  refine Formula.realize_inf.trans (and_congr ?_ (hrow j'))
  rw [hj]
  exact (LHom.realize_onFormula _ _).trans
    ((realize_succTupF (L := PK) (v := Sum.elim (Sum.elim v j') p) _ _).trans
      (tupSucc_iff_covBy (t := v ∘ js) (t' := j')))

theorem realize_finNum (ws : Fin 8 → γ) (ds gs : γ) (v : γ → A) (p : Fin 6 → A) :
    @Formula.Realize _ A (sStr ρs) _ (finNum ws ds gs) (Sum.elim v p) ↔
      finR (rowsOf ρs (v ∘ ws)) (v ds) (v gs) p := by
  have hrow : ∀ j' : Fin 6 → A,
      @Formula.Realize _ A (sStr ρs) _
        (rowAt (Sum.inl ∘ Sum.inl ∘ ws)
          (Fin.append (Sum.inl ∘ Sum.inl ∘ ![ds, gs]) (Sum.inl ∘ Sum.inr)) Sum.inr)
        (Sum.elim (Sum.elim v j') p) ↔
        rowsOf ρs (v ∘ ws) (Fin.append ![v ds, v gs] j') p := by
    intro j'
    refine (@Digits.realize_rowAt (PM.sum hvDef.B.lang) 8 (2 + 6) 6 _ A (ctxStr hvDef A) ρs
      _ _ _ _).trans (iff_of_eq (congrArg (fun x => ρs true (j3 (v ∘ ws) x p)) ?_))
    refine (Digits.comp_append _ _ _).trans ?_
    congr 1
    funext k
    fin_cases k <;> rfl
  let := sStr ρs
  have := isExpansionOn_ιS ρs
  refine (Digits.realize_exMid _ v p).trans (exists_congr fun j' => ?_)
  refine Formula.realize_inf.trans (and_congr ?_ (hrow j'))
  exact (LHom.realize_onFormula _ _).trans
    ((realize_minTupF (L := PK) (v := Sum.elim (Sum.elim v j') p) _).trans
      (tup_isBot_iff (t := j')).symm)

omit [Language.arithCircuit.Structure A] [pitB.lang.Structure A] [LinearOrder A] in
theorem comp_vec1 (v : γ → A) (g : γ) : (fun k : Fin 1 => v (![g] k)) = ![v g] :=
  funext fun k => by fin_cases k; rfl

omit [Language.arithCircuit.Structure A] [pitB.lang.Structure A] [LinearOrder A] in
theorem comp_vec2 (v : γ → A) (g h : γ) :
    (fun k : Fin 2 => v (![g, h] k)) = ![v g, v h] :=
  funext fun k => by fin_cases k <;> rfl

omit [Language.arithCircuit.Structure A] [pitB.lang.Structure A] in
private theorem covBy_iff' {a b : A} : (a < b ∧ ∀ c : A, ¬(a < c ∧ c < b)) ↔ a ⋖ b :=
  ⟨fun h => ⟨h.1, fun c h1 h2 => h.2 c ⟨h1, h2⟩⟩, fun h => ⟨h.1, fun _ hc => h.2 hc.1 hc.2⟩⟩

variable [Finite A]

theorem realize_opBodyF (ws : Fin 8 → γ) (us : Fin 2 → γ) (js : Fin 6 → γ) (gs ds ls rs : γ)
    (v : γ → A) (p : Fin 6 → A) (i : Fin (2 + 6) → A) (hu : ut i = v ∘ us)
    (hj : jt i = v ∘ js) :
    @Formula.Realize _ A (sStr ρs) _ (opBodyF ws us js gs ds ls rs) (Sum.elim v p) ↔
      opSet (v gs) (v ∘ js) (finR (rowsOf ρs (v ∘ ws)) (v ds) (v ls))
        (finR (rowsOf ρs (v ∘ ws)) (v ds) (v rs)) (aboveR i (rowsOf ρs (v ∘ ws)))
        (tupBits (uOf (v ∘ ws) + 1)) p := by
  let := sStr ρs
  have := isExpansionOn_ιS ρs
  simp only [opBodyF, opSet, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    realize_pf, LHom.realize_onFormula, realize_cF, comp_vec1, realize_addModF, realize_atPos,
    realize_subF, realize_divStepF, Formula.realize_bot, realize_mNum,
    fun v' p' => realize_finNum ρs ws ds ls v' p', fun v' p' => realize_finNum ρs ws ds rs v' p',
    fun p' => realize_aboveNum ρs ws us js v p' i hu hj, and_assoc, or_assoc]

theorem realize_rowTheta (w : Fin 8 → A) (i : Fin (2 + 6) → A) (p : Fin 6 → A) :
    @Formula.Realize _ A (sStr ρs) _ rowTheta (Sum.elim (Sum.elim w i) p) ↔
      rowPhi xOf (uOf w + 1) i (rowsOf ρs w) p := by
  let := sStr ρs
  have := isExpansionOn_ιS ρs
  have hbody : ∀ u : Fin 3 → A,
      Formula.Realize (pf (ιS.onFormula ((succF (Sum.inr 0) (Sum.inl dV) ⊓
            cF acLeft ![Sum.inl gV, Sum.inr 1]) ⊓ cF acRight ![Sum.inl gV, Sum.inr 2])) ⊓
          opBodyF (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ Fin.castAdd 6)
            (Sum.inl ∘ Sum.inr ∘ Fin.natAdd 2) (Sum.inl gV) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2))
        (Sum.elim (Sum.elim (Sum.elim w i) u) p) ↔
      (u 0 ⋖ stg i ∧ RelMap acLeft ![gat i, u 1] ∧ RelMap acRight ![gat i, u 2] ∧
        opSet (gat i) (jt i) (finR (rowsOf ρs w) (u 0) (u 1)) (finR (rowsOf ρs w) (u 0) (u 2))
          (aboveR i (rowsOf ρs w)) (tupBits (uOf w + 1)) p) := by
    intro u
    rw [Formula.realize_inf, realize_opBodyF ρs (Sum.inl ∘ Sum.inl)
      (Sum.inl ∘ Sum.inr ∘ Fin.castAdd 6) (Sum.inl ∘ Sum.inr ∘ Fin.natAdd 2) (Sum.inl gV)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.elim (Sum.elim w i) u) p i rfl rfl, realize_pf,
      LHom.realize_onFormula, Formula.realize_inf, Formula.realize_inf, realize_succF,
      covBy_iff', realize_cF, realize_cF, comp_vec2, comp_vec2, and_assoc, and_assoc]
    rfl
  rw [rowTheta, rowPhi, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf, realize_pf,
    realize_pf, LHom.realize_onFormula, LHom.realize_onFormula, Formula.realize_not,
    realize_leafF, realize_divStepF, realize_leafBitF, Digits.realize_exMid]
  have hab : (fun p' => Formula.Realize
      (aboveNum Sum.inl (Sum.inr ∘ Fin.castAdd 6) (Sum.inr ∘ Fin.natAdd 2))
      (Sum.elim (Sum.elim w i) p')) = aboveR i (rowsOf ρs w) :=
    funext fun p' => propext (realize_aboveNum ρs _ _ _ _ p' i rfl rfl)
  have hM : (fun p' => Formula.Realize (mNum ιS Sum.inl) (Sum.elim (Sum.elim w i) p')) =
      tupBits (uOf w + 1) :=
    funext fun p' => propext (realize_mNum ιS _ _ p')
  rw [hab, hM]
  refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨u, hu⟩ => ?_, fun ⟨d₀, l, r, h⟩ => ?_⟩)
  · exact ⟨u 0, u 1, u 2, (hbody u).mp hu⟩
  · exact ⟨![d₀, l, r], (hbody ![d₀, l, r]).mpr h⟩

end RowSem

end Pit

end DescriptiveComplexity
