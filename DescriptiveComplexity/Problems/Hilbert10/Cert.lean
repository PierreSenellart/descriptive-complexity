/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Hilbert10.Defs
public import DescriptiveComplexity.Problems.CodeHalt.Numerals
import all DescriptiveComplexity.Numbers.BinRel
import all DescriptiveComplexity.Problems.CodeHalt.Numerals

/-!
# A solution of a system, read off as a finite certificate

The mathematics of `DescriptiveComplexity.HILBERT10 ∈ RE`, with no formula in
it. A solution assigns natural numbers to the unknowns, and no function of
the size of the system bounds them; but a solution is a finite object, and
`DescriptiveComplexity.Hilbert10.Cert` is that object written with relations
only, over a set `D` of values meant to be the initial segment `0, …, N` of
`ℕ`:

* an order `Le` of the segment, read as in
  `DescriptiveComplexity.Problems.CodeHalt.Numerals`;
* a table `Add` of additions and a table `Mul` of multiplications;
* the value `Val` of each unknown.

`DescriptiveComplexity.Hilbert10.CertOK` lists what a first-order kernel can
check. The tables are not asked to be the operations, only to be
**contained** in them, which a recurrence along the successor enforces:
an addition fact `x + y = z` is `y = 0 ∧ z = x` or follows from
`x + (y - 1) = z - 1`, and a multiplication fact `x * y = z` is
`y = 0 ∧ z = 0` or follows from `x * (y - 1) = z'` and `z' + x = z`. That is
all soundness needs, the equations of the system being read through the
tables. For completeness the segment goes up to the largest value of the
solution and the tables are the true ones: the recurrences only ever mention
smaller numbers.

`DescriptiveComplexity.Hilbert10.hilbert10_iff_cert` is the equivalence.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Hilbert10

open FirstOrder

open Language Structure

open CodeHalt

/-- **A solution of a system, as relations on a numeral segment.** -/
structure Cert (A D : Type) where
  /-- The order of the numeral segment. -/
  Le : D → D → Prop
  /-- `Add x y z`: `x + y = z`. -/
  Add : D → D → D → Prop
  /-- `Mul x y z`: `x * y = z`. -/
  Mul : D → D → D → Prop
  /-- `Val a d`: the unknown `a` has the value `d`. -/
  Val : A → D → Prop

variable {A D : Type} [Language.dioph.Structure A]

/-- **What the kernel checks of a certificate.** -/
structure CertOK (c : Cert A D) : Prop where
  /-- The segment is linearly ordered. -/
  le_lin : IsLinOrd c.Le
  /-- Every addition fact is justified by the recurrence. -/
  add_ok : ∀ x y z, c.Add x y z →
    (IsZ c.Le y ∧ z = x) ∨ ∃ y' z', IsS c.Le y' y ∧ IsS c.Le z' z ∧ c.Add x y' z'
  /-- Every multiplication fact is justified by the recurrence. -/
  mul_ok : ∀ x y z, c.Mul x y z →
    (IsZ c.Le y ∧ IsZ c.Le z) ∨ ∃ y' z', IsS c.Le y' y ∧ c.Mul x y' z' ∧ c.Add z' x z
  /-- Every unknown has a value. -/
  val_total : ∀ a, ∃ d, c.Val a d
  /-- The equations `a = 1`. -/
  one : ∀ a d, DOne a → c.Val a d → ∃ z, IsZ c.Le z ∧ IsS c.Le z d
  /-- The equations `a + b = c`. -/
  add : ∀ a b e d₁ d₂ d₃, DAdd a b e → c.Val a d₁ → c.Val b d₂ → c.Val e d₃ → c.Add d₁ d₂ d₃
  /-- The equations `a * b = c`. -/
  mul : ∀ a b e d₁ d₂ d₃, DMul a b e → c.Val a d₁ → c.Val b d₂ → c.Val e d₃ → c.Mul d₁ d₂ d₃

/-! ### From a certificate to a solution -/

section Sound

variable [Finite D] {c : Cert A D} (h : CertOK c)
include h

private theorem add_sound : ∀ (Y : ℕ) (x y z : D), numOf c.Le y = Y → c.Add x y z →
    numOf c.Le x + numOf c.Le y = numOf c.Le z := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    rintro x y z rfl hadd
    rcases h.add_ok x y z hadd with ⟨hz, rfl⟩ | ⟨y', z', hy', hz', hadd'⟩
    · rw [(isZ_iff h.le_lin).mp hz]
      omega
    · have h1 := (isS_iff h.le_lin).mp hy'
      have h2 := (isS_iff h.le_lin).mp hz'
      have h3 := ih (numOf c.Le y') (by omega) x y' z' rfl hadd'
      omega

private theorem mul_sound : ∀ (Y : ℕ) (x y z : D), numOf c.Le y = Y → c.Mul x y z →
    numOf c.Le x * numOf c.Le y = numOf c.Le z := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    rintro x y z rfl hmul
    rcases h.mul_ok x y z hmul with ⟨hy, hz⟩ | ⟨y', z', hy', hmul', hadd⟩
    · rw [(isZ_iff h.le_lin).mp hy, (isZ_iff h.le_lin).mp hz, Nat.mul_zero]
    · have h1 := (isS_iff h.le_lin).mp hy'
      have h2 := ih (numOf c.Le y') (by omega) x y' z' rfl hmul'
      have h3 := add_sound h _ z' x z rfl hadd
      rw [h1, Nat.mul_succ, h2, h3]

/-- **A certificate carries a solution**: the numbers its values stand for. -/
theorem CertOK.exists_isSolution : ∃ ν : A → ℕ, IsSolution ν := by
  choose d hd using h.val_total
  refine ⟨fun a => numOf c.Le (d a), fun a ha => ?_, fun a b e he => ?_, fun a b e he => ?_⟩
  · obtain ⟨z, hz, hs⟩ := h.one a (d a) ha (hd a)
    exact ((isS_iff h.le_lin).mp hs).trans (by rw [(isZ_iff h.le_lin).mp hz])
  · exact add_sound h _ _ _ _ rfl (h.add a b e _ _ _ he (hd a) (hd b) (hd e))
  · exact mul_sound h _ _ _ _ rfl (h.mul a b e _ _ _ he (hd a) (hd b) (hd e))

end Sound

/-! ### From a solution to a certificate -/

/-- The certificate of a solution bounded by `N`: the segment `0, …, N` with
its true tables. -/
def finCert (ν : A → ℕ) (N : ℕ) : Cert A (Fin (N + 1)) where
  Le x y := x ≤ y
  Add x y z := (x : ℕ) + (y : ℕ) = (z : ℕ)
  Mul x y z := (x : ℕ) * (y : ℕ) = (z : ℕ)
  Val a d := ν a = (d : ℕ)

private theorem fin_isLinOrd (N : ℕ) : IsLinOrd fun x y : Fin (N + 1) => x ≤ y :=
  ⟨le_refl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩

theorem finCert_ok {ν : A → ℕ} (hν : IsSolution ν) {N : ℕ} (hN : ∀ a, ν a ≤ N) :
    CertOK (finCert ν N) where
  le_lin := fin_isLinOrd N
  add_ok x y z hadd := by
    change (x : ℕ) + (y : ℕ) = (z : ℕ) at hadd
    rcases Nat.eq_zero_or_pos (y : ℕ) with hy | hy
    · exact Or.inl ⟨isZ_fin.mpr hy, Fin.ext (by omega)⟩
    · refine Or.inr ⟨⟨(y : ℕ) - 1, by omega⟩, ⟨(z : ℕ) - 1, by omega⟩, isS_fin.mpr ?_,
        isS_fin.mpr ?_, ?_⟩
      · change (y : ℕ) = (y : ℕ) - 1 + 1
        omega
      · change (z : ℕ) = (z : ℕ) - 1 + 1
        omega
      · change (x : ℕ) + ((y : ℕ) - 1) = (z : ℕ) - 1
        omega
  mul_ok x y z hmul := by
    change (x : ℕ) * (y : ℕ) = (z : ℕ) at hmul
    rcases Nat.eq_zero_or_pos (y : ℕ) with hy | hy
    · refine Or.inl ⟨isZ_fin.mpr hy, isZ_fin.mpr ?_⟩
      rw [← hmul, hy, Nat.mul_zero]
    · have hsplit : (x : ℕ) * ((y : ℕ) - 1) + (x : ℕ) = (z : ℕ) := by
        rw [← hmul, ← Nat.mul_succ]
        congr 1
        omega
      refine Or.inr ⟨⟨(y : ℕ) - 1, by omega⟩, ⟨(x : ℕ) * ((y : ℕ) - 1), by omega⟩,
        isS_fin.mpr ?_, rfl, hsplit⟩
      change (y : ℕ) = (y : ℕ) - 1 + 1
      omega
  val_total a := ⟨⟨ν a, Nat.lt_succ_of_le (hN a)⟩, rfl⟩
  one a d ha hd := by
    have h1 : (d : ℕ) = 1 := (Eq.symm hd).trans (hν.one a ha)
    exact ⟨⟨0, Nat.succ_pos N⟩, isZ_fin.mpr rfl, isS_fin.mpr h1⟩
  add a b e d₁ d₂ d₃ he h₁ h₂ h₃ := by
    change (d₁ : ℕ) + (d₂ : ℕ) = (d₃ : ℕ)
    rw [← h₁, ← h₂, ← h₃]
    exact hν.add a b e he
  mul a b e d₁ d₂ d₃ he h₁ h₂ h₃ := by
    change (d₁ : ℕ) * (d₂ : ℕ) = (d₃ : ℕ)
    rw [← h₁, ← h₂, ← h₃]
    exact hν.mul a b e he

/-- **A system has a solution exactly when it has a certificate.** -/
theorem hilbert10_iff_cert [Finite A] :
    HILBERT10 A ↔ ∃ (m : ℕ) (c : Cert A (Fin m)), CertOK c := by
  constructor
  · rintro ⟨ν, hν⟩
    have := Fintype.ofFinite A
    exact ⟨Finset.univ.sup ν + 1, finCert ν _,
      finCert_ok hν fun a => Finset.le_sup (f := ν) (Finset.mem_univ a)⟩
  · rintro ⟨m, c, hc⟩
    exact hc.exists_isSolution

end Hilbert10

end DescriptiveComplexity
