/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Digits.Closure
import Mathlib.Data.Nat.Bitwise
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.OrderWalk

/-!
# Comparison and truncated subtraction of numbers computed by a tower

Addition, doubling and the products built from them are exact modulo
`2 ^ |P|`, `P` being the set of positions, which is why
`DescriptiveComplexity.Digits.Dig` asks for no bound on the numbers. Comparison
and truncated subtraction are not: neither can be read off the low digits of
two numbers. Both are therefore stated for numbers **below `2 ^ |P|`**, which
their digits determine.

* **Comparison** (`DescriptiveComplexity.Digits.ltSet_tupBits`): `M < N` when,
  at the highest position where the two differ, `N` has the digit `1`.
* **Truncated subtraction** (`DescriptiveComplexity.Digits.subSet_tupBits`):
  when `N ≤ M`, the difference is `M + (2 ^ |P| - 1 - N) + 1` modulo
  `2 ^ |P|`, and the digits of `2 ^ |P| - 1 - N` are those of `N`, complemented.
  So a difference costs two additions and a comparison, and no new induction.

`DescriptiveComplexity.Digits.Dig.tsub` is the resulting closure property of
the numbers computed by a tower.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace Digits

/-! ### Comparison, digit by digit -/

/-- **Two numbers of `c` digits are compared at the highest digit where they
differ.** -/
theorem lt_iff_exists_testBit {M N c : ℕ} (hM : M < 2 ^ c) (hN : N < 2 ^ c) :
    M < N ↔ ∃ i, i < c ∧ N.testBit i = true ∧ M.testBit i = false ∧
      ∀ j, i < j → j < c → M.testBit j = N.testBit j := by
  have high : ∀ {X : ℕ}, X < 2 ^ c → ∀ j, c ≤ j → X.testBit j = false := fun hX j hj =>
    Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) hj))
  constructor
  · intro hlt
    obtain ⟨i₀, hi₀⟩ := Nat.exists_testBit_ne_of_ne hlt.ne
    have hi₀c : i₀ ≤ c := by
      by_contra h
      exact hi₀ ((high hM i₀ (by omega)).trans (high hN i₀ (by omega)).symm)
    have hspec := Nat.findGreatest_spec (P := fun i => M.testBit i ≠ N.testBit i) hi₀c hi₀
    set i := Nat.findGreatest (fun i => M.testBit i ≠ N.testBit i) c with hi
    have hic : i < c := by
      by_contra h
      exact hspec ((high hM i (by omega)).trans (high hN i (by omega)).symm)
    have hgt : ∀ j, i < j → j < c → M.testBit j = N.testBit j := fun j hj hjc => by
      by_contra h
      exact Nat.findGreatest_is_greatest (P := fun i => M.testBit i ≠ N.testBit i) hj hjc.le h
    have hall : ∀ j, i < j → M.testBit j = N.testBit j := fun j hj => by
      by_cases hjc : j < c
      · exact hgt j hj hjc
      · exact (high hM j (by omega)).trans (high hN j (by omega)).symm
    cases hNi : N.testBit i with
    | true =>
      refine ⟨i, hic, hNi, ?_, hgt⟩
      cases hMi : M.testBit i with
      | false => rfl
      | true => exact absurd (hMi.trans hNi.symm) hspec
    | false =>
      have hMi : M.testBit i = true := by
        cases hMi : M.testBit i with
        | true => rfl
        | false => exact absurd (hMi.trans hNi.symm) hspec
      exact absurd (Nat.lt_of_testBit i hNi hMi fun j hj => (hall j hj).symm) hlt.asymm
  · rintro ⟨i, _, hNi, hMi, hall⟩
    refine Nat.lt_of_testBit i hMi hNi fun j hj => ?_
    by_cases hjc : j < c
    · exact hall j hj hjc
    · exact (high hM j (by omega)).trans (high hN j (by omega)).symm

/-! ### Sets of positions -/

section Sem

variable {A : Type} [LinearOrder A] {ℓ : ℕ}

/-- The comparison of two sets of positions: at some position the second has
a digit the first has not, and they agree above it. -/
def LtSet (X Y : (Fin ℓ → A) → Prop) : Prop :=
  ∃ q : Fin ℓ → A, Y q ∧ ¬X q ∧ ∀ r : Fin ℓ → A, toLex q < toLex r → (X r ↔ Y r)

/-- The truncated difference of two sets of positions: empty when the first
is below the second, and otherwise the first plus the complement of the
second, plus one. -/
def SubSet (X Y : (Fin ℓ → A) → Prop) (p : Fin ℓ → A) : Prop :=
  ¬LtSet X Y ∧ AddSet (AddSet X fun r => ¬Y r) (tupBits 1) p

variable [Finite A]

theorem ltSet_tupBits {M N : ℕ} (hM : M < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    LtSet (tupBits M : (Fin ℓ → A) → Prop) (tupBits N) ↔ M < N := by
  rw [lt_iff_exists_testBit hM hN]
  constructor
  · rintro ⟨q, hNq, hMq, hall⟩
    refine ⟨orank (toLex q), orank_lt_card _, hNq, by simpa [tupBits, bitsOf] using hMq,
      fun j hj hjc => ?_⟩
    obtain ⟨x, rfl⟩ := exists_orank_eq hjc
    exact Bool.eq_iff_iff.mpr (hall (ofLex x) (orank_lt_iff.mp hj))
  · rintro ⟨i, hic, hNi, hMi, hall⟩
    obtain ⟨x, rfl⟩ := exists_orank_eq hic
    refine ⟨ofLex x, hNi, by simp [tupBits, bitsOf, hMi], fun r hr => ?_⟩
    exact Bool.eq_iff_iff.mp (hall _ (orank_lt_iff.mpr hr) (orank_lt_card _))

/-- The complement of the digits of a number of `|P|` digits. -/
private theorem compl_tupBits {N : ℕ} (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    (fun r : Fin ℓ → A => ¬tupBits N r) =
      tupBits (2 ^ Nat.card (Lex (Fin ℓ → A)) - (N + 1)) := by
  funext r
  refine propext ?_
  have h := Nat.testBit_two_pow_sub_succ hN (orank (toLex r))
  have hr : orank (toLex r) < Nat.card (Lex (Fin ℓ → A)) := orank_lt_card _
  simp only [tupBits, bitsOf, h, hr, decide_true, Bool.true_and, Bool.not_eq_true',
    Bool.not_eq_true]

theorem subSet_tupBits {M N : ℕ} (hM : M < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    SubSet (tupBits M : (Fin ℓ → A) → Prop) (tupBits N) = tupBits (M - N) := by
  funext p
  refine propext ?_
  rw [SubSet, ltSet_tupBits hM hN]
  by_cases hlt : M < N
  · rw [Nat.sub_eq_zero_of_le hlt.le]
    exact iff_of_false (fun h => h.1 hlt) (bitsOf_zero _)
  · rw [compl_tupBits hN, addSet_tupBits, addSet_tupBits]
    refine (and_iff_right hlt).trans (iff_of_eq (congrFun (tupBits_congr ?_) p))
    generalize 2 ^ Nat.card (Lex (Fin ℓ → A)) = T at hM hN ⊢
    have : M + (T - (N + 1)) + 1 = M - N + T := by omega
    rw [this, Nat.add_mod_right]

end Sem

/-! ### The formulas -/

section Formulas

variable {K N : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {ℓ : ℕ} {γ : Type}

/-- **The comparison of two numbers**, as a formula; the position variables
are not read. -/
noncomputable def ltF (ν₁ ν₂ : N.Formula (γ ⊕ Fin ℓ)) : N.Formula (γ ⊕ Fin ℓ) :=
  Formula.iExs (Fin ℓ)
    ((atQ ν₂ ⊓ ∼(atQ ν₁)) ⊓
      Formula.iAlls (Fin ℓ)
        ((ι.onFormula (lexSelLtF (Sum.inl ∘ Sum.inr) Sum.inr)).imp
          ((atR ν₁).iff (atR ν₂))))

/-- **The truncated difference of two numbers.** -/
noncomputable def subF (ν₁ ν₂ : N.Formula (γ ⊕ Fin ℓ)) : N.Formula (γ ⊕ Fin ℓ) :=
  ∼(ltF ι ν₁ ν₂) ⊓ addF ι (addF ι ν₁ (∼ν₂)) (ι.onFormula (minTupF Sum.inr))

variable {A : Type} [K.Structure A] [LinearOrder A] [N.Structure A] [ι.IsExpansionOn A]

theorem realize_ltF (ν₁ ν₂ : N.Formula (γ ⊕ Fin ℓ)) (g : γ → A) (p : Fin ℓ → A) :
    (ltF ι ν₁ ν₂).Realize (Sum.elim g p) ↔
      LtSet (fun p' => ν₁.Realize (Sum.elim g p')) (fun p' => ν₂.Realize (Sum.elim g p')) := by
  rw [ltF, Formula.realize_iExs]
  refine exists_congr fun q => ?_
  rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_not, realize_atQ, realize_atQ,
    Formula.realize_iAlls, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun r => ?_))
  rw [Formula.realize_imp, realize_lift, realize_lexSelLtF, Formula.realize_iff, realize_atR,
    realize_atR]
  rfl

theorem realize_subF [Finite A] (ν₁ ν₂ : N.Formula (γ ⊕ Fin ℓ)) (g : γ → A) (p : Fin ℓ → A) :
    (subF ι ν₁ ν₂).Realize (Sum.elim g p) ↔
      SubSet (fun p' => ν₁.Realize (Sum.elim g p')) (fun p' => ν₂.Realize (Sum.elim g p')) p := by
  rw [subF, Formula.realize_inf, Formula.realize_not, realize_ltF, realize_addF, SubSet]
  refine and_congr Iff.rfl (iff_of_eq (congrArg₂ (fun X Y => AddSet X Y p) ?_ ?_))
  · funext p'
    exact propext ((realize_addF ι ν₁ (∼ν₂) g p').trans (iff_of_eq (congrArg
      (fun Y => AddSet (fun p' => ν₁.Realize (Sum.elim g p')) Y p')
      (funext fun r => propext Formula.realize_not))))
  · funext p'
    exact propext ((realize_oneF ι g p').trans (tupBits_one p').symm)

end Formulas

/-! ### Closure of the numbers computed by a tower -/

section Dig

variable {K : Language.{0, 0}} {e₀ : StepDef (K.sum Language.order)} {ℓ : ℕ}

/-- **Closure under truncated subtraction**, for numbers their digits
determine. -/
theorem Dig.tsub {a : ℕ} {F G : Fam K a} (hF : Dig e₀ ℓ F) (hG : Dig e₀ ℓ G)
    (bF : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      F A w < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (bG : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      G A w < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    Dig e₀ ℓ (fun A _ _ w => F A w - G A w) := by
  intro e x
  obtain ⟨e₁, y₁, jF, hjF⟩ := hF e x
  obtain ⟨e₂, y₂, jG, hjG⟩ := hG e₁ (x.trans y₁)
  have hjF' := hjF.ext y₂
  obtain ⟨e₃, y₃, j, hj⟩ := exists_ext_of_num e₂
    (subF LHom.sumInl (numAt (y₂.sym jF) id) (numAt jG id)) (fun A _ _ w => F A w - G A w)
    (fun A _ _ _ _ w p => by
      have h1 := fun p' => realize_numAt hjF' A id w p'
      have h2 := fun p' => realize_numAt hjG A id w p'
      let := e₂.B.structure (e₂.inflLimit A)
      refine (realize_subF (K := K) LHom.sumInl _ _ w p).trans ?_
      rw [← subSet_tupBits (bF A w) (bG A w)]
      exact iff_of_eq (congrArg₂ (fun X Y => SubSet X Y p)
        (funext fun p' => propext (h1 p')) (funext fun p' => propext (h2 p'))))
  exact ⟨e₃, (y₁.trans y₂).trans y₃, j, hj⟩

end Dig

end Digits

end DescriptiveComplexity
