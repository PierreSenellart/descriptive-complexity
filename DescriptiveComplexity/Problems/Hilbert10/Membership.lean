/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Hilbert10.Cert
public import DescriptiveComplexity.SecondOrderNewKernel
public import DescriptiveComplexity.RecursivelyEnumerable
import all DescriptiveComplexity.SecondOrderNew

/-!
# `HILBERT10` is in RE

The syntax half of `DescriptiveComplexity.Hilbert10.hilbert10_iff_cert`: the
certificate of a solution is written as an `∃SO[new]` sentence, the logic
defining RE.

* the invented values are the **numeral segment** holding the values of the
  unknowns, so every quantifier of the kernel is guarded either by `¬old` (a
  numeral) or by `old` (an unknown);
* the four components of `DescriptiveComplexity.Hilbert10.Cert` are the
  relation variables of a single existential second-order block
  (`DescriptiveComplexity.Hilbert10.dBlock`);
* the conditions of `DescriptiveComplexity.Hilbert10.CertOK` are the conjuncts
  of the first-order kernel (`DescriptiveComplexity.Hilbert10.kernelS`).

The certificate is a finite object that no function of the instance bounds:
a system of a few equations can have only huge solutions. That is the
difference between `Σ₁` and `∃SO[new]`.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Hilbert10

open FirstOrder

open Language Structure

open CodeHalt (IsZ IsS)

open NewKernel

/-! ### The second-order block -/

/-- The relation variables of the `∃SO[new]` definition of `HILBERT10`. -/
inductive DIx : Type
  /-- The order of the numeral segment. -/
  | le
  /-- Addition on the segment. -/
  | add
  /-- Multiplication on the segment. -/
  | mul
  /-- The value of an unknown. -/
  | val
  deriving DecidableEq

instance : Fintype DIx where
  elems := {DIx.le, DIx.add, DIx.mul, DIx.val}
  complete := by intro i; cases i <;> decide

/-- The single existential block of the definition. -/
def dBlock : SOBlock where
  ι := DIx
  arity
    | .le => 2
    | .add => 3
    | .mul => 3
    | .val => 2

/-- The vocabulary the kernel is written in. -/
abbrev certLang : Language := kLang Language.dioph dBlock

/-- The order symbol. -/
abbrev leSym : certLang.Relations 2 := Sum.inr ⟨DIx.le, rfl⟩

/-- The addition symbol. -/
abbrev addSym : certLang.Relations 3 := Sum.inr ⟨DIx.add, rfl⟩

/-- The multiplication symbol. -/
abbrev mulSym : certLang.Relations 3 := Sum.inr ⟨DIx.mul, rfl⟩

/-- The value symbol. -/
abbrev valSym : certLang.Relations 2 := Sum.inr ⟨DIx.val, rfl⟩

section Structures

variable {A : Type} [Language.dioph.Structure A] {m : ℕ}

/-! ### The certificate an assignment carries -/

section Carried

omit [Language.dioph.Structure A]

variable (ρ : dBlock.Assignment (A ⊕ Fin m))

/-- The certificate an assignment carries: the relation variables read at the
sorts they are meant for. -/
def certOf : Cert A (Fin m) where
  Le x y := ρ DIx.le ![Sum.inr x, Sum.inr y]
  Add x y z := ρ DIx.add ![Sum.inr x, Sum.inr y, Sum.inr z]
  Mul x y z := ρ DIx.mul ![Sum.inr x, Sum.inr y, Sum.inr z]
  Val a d := ρ DIx.val ![Sum.inl a, Sum.inr d]

@[simp] theorem certOf_le (x y : Fin m) :
    (certOf ρ).Le x y ↔ ρ DIx.le ![Sum.inr x, Sum.inr y] := Iff.rfl

@[simp] theorem certOf_add (x y z : Fin m) :
    (certOf ρ).Add x y z ↔ ρ DIx.add ![Sum.inr x, Sum.inr y, Sum.inr z] := Iff.rfl

@[simp] theorem certOf_mul (x y z : Fin m) :
    (certOf ρ).Mul x y z ↔ ρ DIx.mul ![Sum.inr x, Sum.inr y, Sum.inr z] := Iff.rfl

@[simp] theorem certOf_val (a : A) (d : Fin m) :
    (certOf ρ).Val a d ↔ ρ DIx.val ![Sum.inl a, Sum.inr d] := Iff.rfl

end Carried

variable {ρ : dBlock.Assignment (A ⊕ Fin m)} {γ : Type}

/-! ### The atoms of the relation variables -/

/-- The numeral `x` is at most the numeral `y`. -/
noncomputable def leF (x y : γ) : certLang.Formula γ :=
  leSym.formula₂ (Term.var x) (Term.var y)

/-- `x + y = z`. -/
noncomputable def addF (x y z : γ) : certLang.Formula γ :=
  addSym.formula ![Term.var x, Term.var y, Term.var z]

/-- `x * y = z`. -/
noncomputable def mulF (x y z : γ) : certLang.Formula γ :=
  mulSym.formula ![Term.var x, Term.var y, Term.var z]

/-- The unknown `a` has the value `d`. -/
noncomputable def valF (a d : γ) : certLang.Formula γ :=
  valSym.formula₂ (Term.var a) (Term.var d)

@[simp]
theorem realize_leF (x y : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize certLang _ (kStr ρ) γ (leF x y) v ↔ ρ DIx.le ![v x, v y] := by
  let : certLang.Structure (A ⊕ Fin m) := kStr ρ
  rw [leF, Formula.realize_rel₂]
  exact Iff.rfl

@[simp]
theorem realize_addF (x y z : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize certLang _ (kStr ρ) γ (addF x y z) v ↔ ρ DIx.add ![v x, v y, v z] := by
  let : certLang.Structure (A ⊕ Fin m) := kStr ρ
  rw [addF, realize_rel₃]
  exact Iff.rfl

@[simp]
theorem realize_mulF (x y z : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize certLang _ (kStr ρ) γ (mulF x y z) v ↔ ρ DIx.mul ![v x, v y, v z] := by
  let : certLang.Structure (A ⊕ Fin m) := kStr ρ
  rw [mulF, realize_rel₃]
  exact Iff.rfl

@[simp]
theorem realize_valF (a d : γ) (v : γ → A ⊕ Fin m) :
    @Formula.Realize certLang _ (kStr ρ) γ (valF a d) v ↔ ρ DIx.val ![v a, v d] := by
  let : certLang.Structure (A ⊕ Fin m) := kStr ρ
  rw [valF, Formula.realize_rel₂]
  exact Iff.rfl

/-! ### The kernel -/

/-- Equality of two variables. -/
noncomputable abbrev eqD (x y : γ) : certLang.Formula γ := eqF Language.dioph dBlock x y

/-- `x` is the least numeral. -/
noncomputable def isZF (x : γ) : certLang.Formula γ := allNewF (leF (up x) vr0)

/-- `y` is the numeral just above `x`. -/
noncomputable def isSF (x y : γ) : certLang.Formula γ :=
  leF x y ⊓ ∼(eqD x y) ⊓
    allNewF (leF (up x) vr0 ⟹ leF vr0 (up y) ⟹ (eqD vr0 (up x) ⊔ eqD vr0 (up y)))

/-- The numeral segment is linearly ordered. -/
noncomputable def linS : certLang.Sentence :=
  allNewF (leF vr0 vr0) ⊓
    (allNewF (allNewF (allNewF (leF vr2 vr1 ⟹ leF vr1 vr0 ⟹ leF vr2 vr0))) ⊓
      (allNewF (allNewF (leF vr1 vr0 ⟹ leF vr0 vr1 ⟹ eqD vr1 vr0)) ⊓
        allNewF (allNewF (leF vr1 vr0 ⊔ leF vr0 vr1))))

/-- Every addition fact is justified by the recurrence. -/
noncomputable def addOkS : certLang.Sentence :=
  allNewF (allNewF (allNewF (addF vr2 vr1 vr0 ⟹
    (isZF vr1 ⊓ eqD vr0 vr2) ⊔
      exNewF (exNewF (isSF vr1 vr3 ⊓ isSF vr0 vr2 ⊓ addF vr4 vr1 vr0)))))

/-- Every multiplication fact is justified by the recurrence. -/
noncomputable def mulOkS : certLang.Sentence :=
  allNewF (allNewF (allNewF (mulF vr2 vr1 vr0 ⟹
    (isZF vr1 ⊓ isZF vr0) ⊔
      exNewF (exNewF (isSF vr1 vr3 ⊓ mulF vr4 vr1 vr0 ⊓ addF vr0 vr4 vr2)))))

/-- Every unknown has a value. -/
noncomputable def valTotalS : certLang.Sentence :=
  allOldF (exNewF (valF vr1 vr0))

/-- The equations `a = 1` hold of the values. -/
noncomputable def oneS : certLang.Sentence :=
  allOldF (allNewF (instF₁ dBlock dOne vr1 ⟹ valF vr1 vr0 ⟹
    exNewF (isZF vr0 ⊓ isSF vr0 vr1)))

/-- The equations `a + b = c` hold of the values. -/
noncomputable def addS : certLang.Sentence :=
  allOldF (allOldF (allOldF (allNewF (allNewF (allNewF
    (instF₃ dBlock dAdd vr5 vr4 vr3 ⟹ valF vr5 vr2 ⟹ valF vr4 vr1 ⟹ valF vr3 vr0 ⟹
      addF vr2 vr1 vr0))))))

/-- The equations `a * b = c` hold of the values. -/
noncomputable def mulS : certLang.Sentence :=
  allOldF (allOldF (allOldF (allNewF (allNewF (allNewF
    (instF₃ dBlock dMul vr5 vr4 vr3 ⟹ valF vr5 vr2 ⟹ valF vr4 vr1 ⟹ valF vr3 vr0 ⟹
      mulF vr2 vr1 vr0))))))

/-- **The kernel**: the conditions of
`DescriptiveComplexity.Hilbert10.CertOK`. -/
noncomputable def kernelS : certLang.Sentence :=
  linS ⊓ (addOkS ⊓ (mulOkS ⊓ (valTotalS ⊓ (oneS ⊓ (addS ⊓ mulS)))))

variable (ρ)

/-- **The kernel says that the assignment carries a certificate.** -/
theorem realize_kernelS :
    @Sentence.Realize certLang (A ⊕ Fin m) (kStr ρ) kernelS ↔ CertOK (certOf ρ) := by
  have key : @Sentence.Realize certLang (A ⊕ Fin m) (kStr ρ) kernelS ↔
      IsLinOrd (certOf ρ).Le ∧
      (∀ x y z, (certOf ρ).Add x y z → (IsZ (certOf ρ).Le y ∧ z = x) ∨
        ∃ y' z', IsS (certOf ρ).Le y' y ∧ IsS (certOf ρ).Le z' z ∧ (certOf ρ).Add x y' z') ∧
      (∀ x y z, (certOf ρ).Mul x y z → (IsZ (certOf ρ).Le y ∧ IsZ (certOf ρ).Le z) ∨
        ∃ y' z', IsS (certOf ρ).Le y' y ∧ (certOf ρ).Mul x y' z' ∧ (certOf ρ).Add z' x z) ∧
      (∀ a, ∃ d, (certOf ρ).Val a d) ∧
      (∀ a d, DOne a → (certOf ρ).Val a d →
        ∃ z, IsZ (certOf ρ).Le z ∧ IsS (certOf ρ).Le z d) ∧
      (∀ a b e d₁ d₂ d₃, DAdd a b e → (certOf ρ).Val a d₁ → (certOf ρ).Val b d₂ →
        (certOf ρ).Val e d₃ → (certOf ρ).Add d₁ d₂ d₃) ∧
      (∀ a b e d₁ d₂ d₃, DMul a b e → (certOf ρ).Val a d₁ → (certOf ρ).Val b d₂ →
        (certOf ρ).Val e d₃ → (certOf ρ).Mul d₁ d₂ d₃) := by
    simp only [kernelS, linS, addOkS, mulOkS, valTotalS, oneS, addS, mulS, isZF, isSF, IsZ, IsS,
      IsLinOrd, DOne, DAdd, DMul, Sentence.Realize, Formula.realize_inf, Formula.realize_imp,
      Formula.realize_sup, Formula.realize_not, realize_allNewF, realize_exNewF,
      realize_allOldF, realize_instF₁, realize_instF₃, realize_addF,
      realize_mulF, realize_valF, realize_leF, realize_eqF, relMap_inl₁, relMap_inl₃,
      Sum.elim_inl, Sum.elim_inr, certOf_add, certOf_mul, certOf_val, certOf_le, Sum.inr.injEq,
      ne_eq, and_assoc]
  rw [key]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.le_lin, h.add_ok, h.mul_ok, h.val_total, h.one, h.add, h.mul⟩⟩

/-! ### The assignment a certificate induces -/

omit [Language.dioph.Structure A] in
/-- The assignment a certificate induces. Read back by
`DescriptiveComplexity.Hilbert10.certOf`, it is the certificate again. -/
def certAssign (c : Cert A (Fin m)) : dBlock.Assignment (A ⊕ Fin m) := fun i =>
  match i with
  | DIx.le => fun x =>
    Sum.elim (fun _ => False)
      (fun a => Sum.elim (fun _ => False) (c.Le a) (x (1 : Fin 2))) (x (0 : Fin 2))
  | DIx.add => fun x =>
    Sum.elim (fun _ => False) (fun a =>
      Sum.elim (fun _ => False) (fun b =>
        Sum.elim (fun _ => False) (c.Add a b) (x (2 : Fin 3))) (x (1 : Fin 3))) (x (0 : Fin 3))
  | DIx.mul => fun x =>
    Sum.elim (fun _ => False) (fun a =>
      Sum.elim (fun _ => False) (fun b =>
        Sum.elim (fun _ => False) (c.Mul a b) (x (2 : Fin 3))) (x (1 : Fin 3))) (x (0 : Fin 3))
  | DIx.val => fun x =>
    Sum.elim (fun a => Sum.elim (fun _ => False) (c.Val a) (x (1 : Fin 2)))
      (fun _ => False) (x (0 : Fin 2))

omit [Language.dioph.Structure A] in
@[simp]
theorem certOf_certAssign (c : Cert A (Fin m)) : certOf (certAssign c) = c := rfl

end Structures

end Hilbert10

/-! ### The theorems -/

/-- **`HILBERT10` is definable in `∃SO[new]`**: the invented values are a
numeral segment holding a solution, with the addition and multiplication
tables the equations are read through. -/
theorem hilbert10_sigmaSONewDefinable : SigmaSONewDefinable HILBERT10 := by
  refine ⟨Hilbert10.dBlock, Hilbert10.kernelS, ?_⟩
  intro A _ _ _
  rw [Hilbert10.hilbert10_iff_cert]
  constructor
  · rintro ⟨m, c, hc⟩
    refine ⟨m, ?_⟩
    rw [sorealize_singleton]
    refine ⟨Hilbert10.certAssign c,
      (Hilbert10.realize_kernelS (Hilbert10.certAssign c)).mpr ?_⟩
    rwa [Hilbert10.certOf_certAssign]
  · rintro ⟨m, hm⟩
    rw [sorealize_singleton] at hm
    obtain ⟨ρ, hρ⟩ := hm
    exact ⟨m, Hilbert10.certOf ρ, (Hilbert10.realize_kernelS ρ).mp hρ⟩

/-- **`HILBERT10` is in RE.** The certificate is a solution, written in unary
on invented values together with the arithmetic that checks it. -/
theorem hilbert10_mem_RE : HILBERT10 ∈ RE := hilbert10_sigmaSONewDefinable

end DescriptiveComplexity
