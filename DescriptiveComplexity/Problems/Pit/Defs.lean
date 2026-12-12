/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Interpretation
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Card
import DescriptiveComplexity.Vocabulary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic circuit identity testing: definition

An instance is an **arithmetic circuit**: its gates are elements, each an
input variable, the constant `1`, or a sum, difference or product of the gates
it takes as `left` and `right` arguments, and some gates are outputs. Each
variable gate is a variable of its own, so a gate computes a polynomial with
integer coefficients in the variables `X g`. The question (ACIT,
`DescriptiveComplexity.ACIT`) is whether every output computes the zero
polynomial.

The values are computed in stages (`DescriptiveComplexity.Pit.ValAt`): the
inputs have a value at stage `0`, and an operation gate has one at stage
`d + 1` when both its arguments have one at stage `d`; the value of a gate is
read at stage `n`, the number of elements. On an acyclic circuit this is the
usual value of every gate, each gate getting its value at its depth; a gate
on a cycle gets none, and an output without value computes nothing, which counts
as zero.

The well-formedness condition (`DescriptiveComplexity.Pit.WellFormed`) asks
each gate to be of at most one kind and to have at most one argument on each
side, so that a gate has at most one value at each stage
(`DescriptiveComplexity.Pit.valAt_unique`). An instance that is not well formed
is a yes-instance, which keeps the problem in coRP without asking the
randomized test to see it.

Two bounds feed the randomized test of `DescriptiveComplexity.Randomized.PIT`:
the value at stage `d` has degree at most `2 ^ d`
(`DescriptiveComplexity.Pit.totalDegree_le_of_valAt`), and, at a point whose
coordinates are below `2 ^ a`, absolute value below `2 ^ (a · 2 ^ d)`
(`DescriptiveComplexity.Pit.natAbs_eval_lt_of_valAt`). The second is doubly
exponential, by repeated squaring, which is why the test reduces the value
modulo random numbers rather than computing it.
-/

@[expose] public section

namespace FirstOrder

namespace Language

/-- The relational language of arithmetic circuits. -/
fo_language arithCircuit with ac where
  /-- `isVar g`: the gate `g` is an input, the variable `X g`. -/
  isVar : 1
  /-- `isOne g`: the gate `g` is the constant `1`. -/
  isOne : 1
  /-- `isAdd g`: the gate `g` adds its two arguments. -/
  isAdd : 1
  /-- `isSub g`: the gate `g` subtracts its right argument from its left one. -/
  isSub : 1
  /-- `isMul g`: the gate `g` multiplies its two arguments. -/
  isMul : 1
  /-- `out g`: the gate `g` is an output. -/
  out : 1
  /-- `left g x`: the gate `g` takes `x` as its left argument. -/
  left : 2
  /-- `right g x`: the gate `g` takes `x` as its right argument. -/
  right : 2

end Language

end FirstOrder

namespace DescriptiveComplexity

open FirstOrder

open Language Structure MvPolynomial

namespace Pit

/-! ### Values -/

section Semantics

variable {A : Type} [Language.arithCircuit.Structure A]

/-- **The value of a gate at a stage**: the inputs have their value from stage
`0` on, and an operation gate has the sum, difference or product of the values
of its arguments at the previous stage. -/
def ValAt : ℕ → A → MvPolynomial A ℤ → Prop
  | 0, g, P => (RelMap acIsVar ![g] ∧ P = X g) ∨ (RelMap acIsOne ![g] ∧ P = 1)
  | d + 1, g, P => ValAt 0 g P ∨
      ∃ l r Pl Pr, RelMap acLeft ![g, l] ∧ RelMap acRight ![g, r] ∧
        ValAt d l Pl ∧ ValAt d r Pr ∧
        ((RelMap acIsAdd ![g] ∧ P = Pl + Pr) ∨ (RelMap acIsSub ![g] ∧ P = Pl - Pr) ∨
          (RelMap acIsMul ![g] ∧ P = Pl * Pr))

theorem valAt_zero_iff {g : A} {P : MvPolynomial A ℤ} :
    ValAt 0 g P ↔ (RelMap acIsVar ![g] ∧ P = X g) ∨ (RelMap acIsOne ![g] ∧ P = 1) := by
  rw [ValAt]

theorem valAt_succ_iff {d : ℕ} {g : A} {P : MvPolynomial A ℤ} :
    ValAt (d + 1) g P ↔ ValAt 0 g P ∨
      ∃ l r Pl Pr, RelMap acLeft ![g, l] ∧ RelMap acRight ![g, r] ∧
        ValAt d l Pl ∧ ValAt d r Pr ∧
        ((RelMap acIsAdd ![g] ∧ P = Pl + Pr) ∨ (RelMap acIsSub ![g] ∧ P = Pl - Pr) ∨
          (RelMap acIsMul ![g] ∧ P = Pl * Pr)) := by
  conv_lhs => rw [ValAt]

variable (A) in
/-- **Well-formedness**: every gate is of at most one kind, and has at most one
left and one right argument. -/
def WellFormed : Prop :=
  (∀ g : A, ¬ (RelMap acIsVar ![g] ∧ RelMap acIsOne ![g])) ∧
    (∀ g : A, (RelMap acIsVar ![g] ∨ RelMap acIsOne ![g]) →
      ¬ (RelMap acIsAdd ![g] ∨ RelMap acIsSub ![g] ∨ RelMap acIsMul ![g])) ∧
    (∀ g : A, ¬ (RelMap acIsAdd ![g] ∧ RelMap acIsSub ![g])) ∧
    (∀ g : A, ¬ (RelMap acIsAdd ![g] ∧ RelMap acIsMul ![g])) ∧
    (∀ g : A, ¬ (RelMap acIsSub ![g] ∧ RelMap acIsMul ![g])) ∧
    (∀ g l l' : A, RelMap acLeft ![g, l] → RelMap acLeft ![g, l'] → l = l') ∧
    (∀ g r r' : A, RelMap acRight ![g, r] → RelMap acRight ![g, r'] → r = r')

/-- **A gate has at most one value at each stage**, in a well-formed circuit. -/
theorem valAt_unique (hwf : WellFormed A) :
    ∀ (d : ℕ) (g : A) (P Q : MvPolynomial A ℤ), ValAt d g P → ValAt d g Q → P = Q := by
  obtain ⟨h1, h2, h3, h4, h5, hl, hr⟩ := hwf
  have base : ∀ (g : A) (P Q : MvPolynomial A ℤ), ValAt 0 g P → ValAt 0 g Q → P = Q := by
    intro g P Q hP hQ
    rw [valAt_zero_iff] at hP hQ
    rcases hP with ⟨hv, rfl⟩ | ⟨ho, rfl⟩ <;> rcases hQ with ⟨hv', rfl⟩ | ⟨ho', rfl⟩
    · rfl
    · exact absurd ⟨hv, ho'⟩ (h1 g)
    · exact absurd ⟨hv', ho⟩ (h1 g)
    · rfl
  have leaf : ∀ (g : A) (P : MvPolynomial A ℤ), ValAt 0 g P →
      RelMap acIsVar ![g] ∨ RelMap acIsOne ![g] := by
    intro g P hP
    rw [valAt_zero_iff] at hP
    rcases hP with ⟨hv, -⟩ | ⟨ho, -⟩
    · exact Or.inl hv
    · exact Or.inr ho
  intro d
  induction d with
  | zero => exact base
  | succ d ih =>
    intro g P Q hP hQ
    rw [valAt_succ_iff] at hP hQ
    rcases hP with hP | ⟨l, r, Pl, Pr, hlg, hrg, hPl, hPr, hop⟩ <;>
      rcases hQ with hQ | ⟨l', r', Ql, Qr, hlg', hrg', hQl, hQr, hop'⟩
    · exact base g P Q hP hQ
    · exact absurd (by rcases hop' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
        (h2 g (leaf g P hP))
    · exact absurd (by rcases hop with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
        (h2 g (leaf g Q hQ))
    · obtain rfl := hl g l l' hlg hlg'
      obtain rfl := hr g r r' hrg hrg'
      obtain rfl := ih l Pl Ql hPl hQl
      obtain rfl := ih r Pr Qr hPr hQr
      rcases hop with ⟨ha, rfl⟩ | ⟨hs, rfl⟩ | ⟨hm, rfl⟩ <;>
        rcases hop' with ⟨ha', rfl⟩ | ⟨hs', rfl⟩ | ⟨hm', rfl⟩
      all_goals first
        | rfl
        | exact absurd ⟨‹_›, ‹_›⟩ (h3 g)
        | exact absurd ⟨‹_›, ‹_›⟩ (h4 g)
        | exact absurd ⟨‹_›, ‹_›⟩ (h5 g)

/-- **The degree of a value at stage `d` is at most `2 ^ d`.** -/
theorem totalDegree_le_of_valAt :
    ∀ (d : ℕ) (g : A) (P : MvPolynomial A ℤ), ValAt d g P → P.totalDegree ≤ 2 ^ d := by
  have base : ∀ (g : A) (P : MvPolynomial A ℤ), ValAt 0 g P → P.totalDegree ≤ 1 := by
    intro g P hP
    rw [valAt_zero_iff] at hP
    rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact (totalDegree_X g).le
    · simp
  intro d
  induction d with
  | zero => simpa using base
  | succ d ih =>
    intro g P hP
    rw [valAt_succ_iff] at hP
    rcases hP with hP | ⟨l, r, Pl, Pr, -, -, hPl, hPr, hop⟩
    · exact (base g P hP).trans (Nat.one_le_two_pow)
    · have hl := ih l Pl hPl
      have hr := ih r Pr hPr
      rw [pow_succ]
      rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
      · exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
      · exact (totalDegree_mul _ _).trans (by omega)

/-- **The value at stage `d`, at a point of the box `[0, 2 ^ a) ^ A`, is below
`2 ^ (a · 2 ^ d)` in absolute value**, for `a ≥ 1`. -/
theorem natAbs_eval_lt_of_valAt {a : ℕ} (ha : 1 ≤ a) {x : A → ℤ}
    (hx : ∀ g, 0 ≤ x g ∧ x g < 2 ^ a) :
    ∀ (d : ℕ) (g : A) (P : MvPolynomial A ℤ), ValAt d g P →
      (eval x P).natAbs < 2 ^ (a * 2 ^ d) := by
  have base : ∀ (g : A) (P : MvPolynomial A ℤ), ValAt 0 g P →
      (eval x P).natAbs < 2 ^ a := by
    intro g P hP
    rw [valAt_zero_iff] at hP
    rcases hP with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [eval_X]
      obtain ⟨h0, h1⟩ := hx g
      have : ((x g).natAbs : ℤ) < 2 ^ a := by rw [Int.natAbs_of_nonneg h0]; exact h1
      exact_mod_cast this
    · rw [map_one, Int.natAbs_one]
      exact Nat.one_lt_two_pow (by omega)
  intro d
  induction d with
  | zero => simpa using base
  | succ d ih =>
    intro g P hP
    rw [valAt_succ_iff] at hP
    have hmono : 2 ^ (a * 2 ^ d) ≤ 2 ^ (a * 2 ^ (d + 1)) :=
      Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos d.le_succ))
    rcases hP with hP | ⟨l, r, Pl, Pr, -, -, hPl, hPr, hop⟩
    · refine (base g P hP).trans_le ?_
      exact Nat.pow_le_pow_right two_pos
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · have hl := ih l Pl hPl
      have hr := ih r Pr hPr
      have hsq : 2 ^ (a * 2 ^ (d + 1)) = 2 ^ (a * 2 ^ d) * 2 ^ (a * 2 ^ d) := by
        rw [← pow_add]; ring_nf
      have hone : 2 ≤ 2 ^ (a * 2 ^ d) :=
        Nat.le_self_pow (Nat.mul_ne_zero (by omega) (Nat.two_pow_pos d).ne') 2
      rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [map_add]
        refine (Int.natAbs_add_le _ _).trans_lt ?_
        rw [hsq]
        nlinarith
      · rw [map_sub]
        refine (Int.natAbs_sub_le _ _).trans_lt ?_
        rw [hsq]
        nlinarith
      · rw [map_mul, Int.natAbs_mul, hsq]
        exact Nat.mul_lt_mul'' hl hr


/-! ### Stages -/

/-- A value at a stage is a value at every later stage. -/
theorem valAt_succ_of_valAt :
    ∀ (d : ℕ) (g : A) (P : MvPolynomial A ℤ), ValAt d g P → ValAt (d + 1) g P := by
  intro d
  induction d with
  | zero => exact fun g P h => valAt_succ_iff.mpr (Or.inl h)
  | succ d ih =>
    intro g P h
    rw [valAt_succ_iff] at h ⊢
    rcases h with h | ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, hop⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, r, Pl, Pr, hl, hr, ih l Pl hPl, ih r Pr hPr, hop⟩

theorem valAt_mono {d d' : ℕ} (hd : d ≤ d') {g : A} {P : MvPolynomial A ℤ}
    (h : ValAt d g P) : ValAt d' g P := by
  induction hd with
  | refl => exact h
  | step _ ih => exact valAt_succ_of_valAt _ _ _ ih

/-- The gates with a value at a stage. -/
def HasVal (d : ℕ) (g : A) : Prop :=
  ∃ P, ValAt d g P

theorem hasVal_succ_iff {d : ℕ} {g : A} :
    HasVal (d + 1) g ↔ HasVal 0 g ∨
      ∃ l r, RelMap acLeft ![g, l] ∧ RelMap acRight ![g, r] ∧ HasVal d l ∧ HasVal d r ∧
        (RelMap acIsAdd ![g] ∨ RelMap acIsSub ![g] ∨ RelMap acIsMul ![g]) := by
  constructor
  · rintro ⟨P, hP⟩
    rcases valAt_succ_iff.mp hP with h | ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, hop⟩
    · exact Or.inl ⟨P, h⟩
    · refine Or.inr ⟨l, r, hl, hr, ⟨Pl, hPl⟩, ⟨Pr, hPr⟩, ?_⟩
      rcases hop with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro (⟨P, h⟩ | ⟨l, r, hl, hr, ⟨Pl, hPl⟩, ⟨Pr, hPr⟩, hop⟩)
    · exact ⟨P, valAt_succ_iff.mpr (Or.inl h)⟩
    · rcases hop with h | h | h
      · exact ⟨Pl + Pr, valAt_succ_iff.mpr
          (Or.inr ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, Or.inl ⟨h, rfl⟩⟩)⟩
      · exact ⟨Pl - Pr, valAt_succ_iff.mpr
          (Or.inr ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, Or.inr (Or.inl ⟨h, rfl⟩)⟩)⟩
      · exact ⟨Pl * Pr, valAt_succ_iff.mpr
          (Or.inr ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, Or.inr (Or.inr ⟨h, rfl⟩)⟩)⟩

/-- Once the gates with a value stop changing, they never change again. -/
private theorem hasVal_stable {k : ℕ} (hk : ∀ g : A, HasVal (k + 1) g ↔ HasVal k g) :
    ∀ j, ∀ g : A, HasVal (k + j) g ↔ HasVal k g := by
  intro j
  induction j with
  | zero => exact fun g => Iff.rfl
  | succ j ih =>
    intro g
    have : ∀ g : A, HasVal (k + j + 1) g ↔ HasVal (k + 1) g := by
      intro g
      rw [hasVal_succ_iff, hasVal_succ_iff]
      refine or_congr Iff.rfl (exists_congr fun l => exists_congr fun r => ?_)
      rw [ih l, ih r]
    rw [← Nat.add_assoc, this g, hk g]

/-- While the gates with a value keep changing, there are more of them than
stages. -/
private theorem le_ncard_hasVal [Finite A] (h0 : ∃ g : A, HasVal 0 g) :
    ∀ k, (∀ j < k, ∃ g : A, HasVal (j + 1) g ∧ ¬HasVal j g) →
      k + 1 ≤ {g : A | HasVal k g}.ncard := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨g, hg⟩ := h0
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨g, hg⟩
  | succ k ih =>
    intro hch
    have hk := ih fun j hj => hch j (Nat.lt_succ_of_lt hj)
    obtain ⟨g, hg1, hg0⟩ := hch k (Nat.lt_succ_self k)
    have hsub : {g : A | HasVal k g} ⊂ {g : A | HasVal (k + 1) g} :=
      ⟨fun g' (hg' : HasVal k g') => (show HasVal (k + 1) g' from
          let ⟨P, hP⟩ := hg'; ⟨P, valAt_succ_of_valAt _ _ _ hP⟩),
        fun hs => hg0 (hs hg1)⟩
    have := Set.ncard_lt_ncard hsub
    omega

/-- **The depth of a circuit**: a gate with a value at some stage has it at
stage `n - 1`, `n` being the number of gates. -/
theorem hasVal_pred_card [Finite A] {d : ℕ} {g : A} (h : HasVal d g) :
    HasVal (Nat.card A - 1) g := by
  by_cases hle : d ≤ Nat.card A - 1
  · obtain ⟨P, hP⟩ := h
    exact ⟨P, valAt_mono hle hP⟩
  -- the gates with a value stabilize before stage `n - 1`
  have hstab : ∃ k ≤ Nat.card A - 1, ∀ g' : A, HasVal (k + 1) g' ↔ HasVal k g' := by
    by_cases h0 : ∃ g' : A, HasVal 0 g'
    · by_contra hcon
      have hch : ∀ j < Nat.card A, ∃ g' : A, HasVal (j + 1) g' ∧ ¬HasVal j g' := by
        intro j hj
        obtain ⟨g', hg'⟩ := not_forall.mp fun hall => hcon ⟨j, by omega, hall⟩
        by_cases h1 : HasVal (j + 1) g'
        · exact ⟨g', h1, fun h2 => hg' ⟨fun _ => h2, fun _ => h1⟩⟩
        · refine absurd ⟨fun h => absurd h h1, fun h => ?_⟩ hg'
          obtain ⟨P, hP⟩ := h
          exact ⟨P, valAt_succ_of_valAt _ _ _ hP⟩
      have := le_ncard_hasVal h0 (Nat.card A) hch
      have := Set.ncard_le_card {g' : A | HasVal (Nat.card A) g'}
      omega
    · refine ⟨0, Nat.zero_le _, fun g' => ?_⟩
      rw [hasVal_succ_iff]
      constructor
      · rintro (h | ⟨l, -, -, -, hl, -⟩)
        · exact h
        · exact absurd ⟨l, hl⟩ h0
      · exact Or.inl
  obtain ⟨k, hk, hst⟩ := hstab
  have h1 := hasVal_stable hst (d - k) g
  have h2 := hasVal_stable hst (Nat.card A - 1 - k) g
  rw [Nat.add_sub_cancel' (by omega)] at h1 h2
  exact h2.mpr (h1.mp h)

end Semantics

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Language.arithCircuit.Structure A] [Language.arithCircuit.Structure B]

/-- Values travel along isomorphisms, the variables renamed. -/
theorem valAt_equiv (e : A ≃[Language.arithCircuit] B) :
    ∀ (d : ℕ) (g : A) (P : MvPolynomial A ℤ),
      ValAt d (e g) (rename e P) ↔ ValAt d g P := by
  have hinj : Function.Injective (rename (R := ℤ) e) := rename_injective _ e.injective
  have hsurj : ∀ Q : MvPolynomial B ℤ, ∃ P, rename e P = Q := fun Q =>
    let ⟨P, h⟩ := (renameEquiv ℤ e.toEquiv).surjective Q
    ⟨P, h⟩
  have base : ∀ (g : A) (P : MvPolynomial A ℤ), ValAt 0 (e g) (rename e P) ↔ ValAt 0 g P := by
    intro g P
    rw [valAt_zero_iff, valAt_zero_iff]
    rw [← relMap_equiv₁ e, ← relMap_equiv₁ e, ← rename_X (R := ℤ) (f := e) g,
      ← map_one (rename (R := ℤ) e), hinj.eq_iff, hinj.eq_iff]
  intro d
  induction d with
  | zero => exact base
  | succ d ih =>
    intro g P
    rw [valAt_succ_iff, valAt_succ_iff]
    refine or_congr (base g P) ⟨?_, ?_⟩
    · rintro ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, hop⟩
      obtain ⟨l, rfl⟩ := e.toEquiv.surjective l
      obtain ⟨r, rfl⟩ := e.toEquiv.surjective r
      obtain ⟨Pl, rfl⟩ := hsurj Pl
      obtain ⟨Pr, rfl⟩ := hsurj Pr
      refine ⟨l, r, Pl, Pr, (relMap_equiv₂ e _ g l).mpr hl, (relMap_equiv₂ e _ g r).mpr hr,
        (ih l Pl).mp hPl, (ih r Pr).mp hPr, ?_⟩
      rw [← relMap_equiv₁ e, ← relMap_equiv₁ e, ← relMap_equiv₁ e, ← map_add, ← map_sub,
        ← map_mul, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff] at hop
      exact hop
    · rintro ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, hop⟩
      refine ⟨e l, e r, rename e Pl, rename e Pr, (relMap_equiv₂ e _ g l).mp hl,
        (relMap_equiv₂ e _ g r).mp hr, (ih l Pl).mpr hPl, (ih r Pr).mpr hPr, ?_⟩
      rw [← relMap_equiv₁ e, ← relMap_equiv₁ e, ← relMap_equiv₁ e, ← map_add, ← map_sub,
        ← map_mul, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]
      exact hop

/-- Well-formedness is isomorphism-invariant. -/
theorem wellFormed_equiv (e : A ≃[Language.arithCircuit] B) : WellFormed A ↔ WellFormed B := by
  have h1 : ∀ (R : Language.arithCircuit.Relations 1) (g : A),
      (RelMap R ![e.toEquiv g] : Prop) ↔ RelMap R ![g] := fun R g => (relMap_equiv₁ e R g).symm
  have h2 : ∀ (R : Language.arithCircuit.Relations 2) (g x : A),
      (RelMap R ![e.toEquiv g, e.toEquiv x] : Prop) ↔ RelMap R ![g, x] :=
    fun R g x => (relMap_equiv₂ e R g x).symm
  simp only [WellFormed, e.toEquiv.forall_congr_right.symm, h1, h2,
    e.toEquiv.injective.eq_iff]

variable (A) in
/-- **The circuit computes zero**: every value of an output gate is the zero
polynomial, or the circuit is not well formed. -/
def ComputesZero : Prop :=
  ¬WellFormed A ∨ ∀ g : A, RelMap acOut ![g] → ∀ (d : ℕ) (P : MvPolynomial A ℤ),
    ValAt d g P → P = 0

theorem computesZero_equiv (e : A ≃[Language.arithCircuit] B) :
    ComputesZero A ↔ ComputesZero B := by
  have hinj : Function.Injective (rename (R := ℤ) e) := rename_injective _ e.injective
  have hsurj : ∀ Q : MvPolynomial B ℤ, ∃ P, rename e P = Q := fun Q =>
    let ⟨P, h⟩ := (renameEquiv ℤ e.toEquiv).surjective Q
    ⟨P, h⟩
  refine or_congr (not_congr (wellFormed_equiv e)) ⟨fun h g' hg' d P' hP' => ?_,
    fun h g hg d P hP => ?_⟩
  · obtain ⟨g, rfl⟩ := e.toEquiv.surjective g'
    obtain ⟨P, rfl⟩ := hsurj P'
    rw [h g ((relMap_equiv₁ e _ g).mpr hg') d P ((valAt_equiv e d g P).mp hP'), map_zero]
  · refine hinj ((h (e g) ((relMap_equiv₁ e _ g).mp hg) d (rename e P)
      ((valAt_equiv e d g P).mpr hP)).trans (map_zero _).symm)

end Iso

end Pit

/-- **Arithmetic circuit identity testing** (ACIT): does every output of an
arithmetic circuit compute the zero polynomial? -/
def ACIT : DecisionProblem Language.arithCircuit where
  Holds := fun A _ => Pit.ComputesZero A
  iso_invariant := fun e => Pit.computesZero_equiv e

end DescriptiveComplexity
