/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Digits.Sub
public import DescriptiveComplexity.Counting.Digits.SumSweep
import Mathlib.Data.Nat.Bitwise
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.Counting.Digits.Sub
import all DescriptiveComplexity.OrderWalk

/-!
# Quotient and remainder of numbers computed by a tower

`DescriptiveComplexity.Digits.Dig.div` and
`DescriptiveComplexity.Digits.Dig.mod`: the numbers computed by a tower are
closed under the quotient and the remainder of the division, for numbers
**below `2 ^ |P|`**, `P` being the set of positions, as for comparison and
truncated subtraction (`DescriptiveComplexity.Digits.Dig.tsub`). The
conventions are those of `ℕ`: `M / 0 = 0` and `M % 0 = M`.

The division of `M` by `N` is the long division, most significant digit first:
a sweep (`DescriptiveComplexity.Digits.sweep`) along the positions, **from the
greatest down**, whose row at the position of rank `k` holds the digits of the
remainder of `M / 2 ^ k` by `N`
(`DescriptiveComplexity.Digits.remFam`). With `r` the row of the position
above – zero at the greatest position – and `b` the digit of `M` at the
position, the row is `t - N` if `N ≤ t` and `t` otherwise, where
`t = 2 * r + b` (`DescriptiveComplexity.Digits.div_two_pow_mod`), and the
digit of the quotient is `1` exactly when `N ≤ t`
(`DescriptiveComplexity.Digits.testBit_div_iff`). This holds for `N = 0` as
well, as far as the rows are concerned.

The number `t` may have one digit more than there are positions, and no wider
number is needed for all that:

* `N ≤ t` when the digit of `r` at the greatest position is `1`, as then
  `2 * r ≥ 2 ^ |P| > N`; and otherwise `t < 2 ^ |P|`, and the comparison is
  that of the digits (`DescriptiveComplexity.Digits.geSet_tupBits`);
* the subtraction is exact modulo `2 ^ |P|`, which is all the digits of
  `t - N` depend on (`DescriptiveComplexity.Digits.stepSet_tupBits`).

The remainder is the row of the least position; the quotient is defined by a
formula over the rows, one digit at each position.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace Digits

/-! ### One step of the long division -/

/-- The digit of rank `k` of a number: the parity of its quotient by
`2 ^ k`. -/
private theorem div_two_pow_eq (M k : ℕ) :
    M / 2 ^ k = 2 * (M / 2 ^ (k + 1)) + (M.testBit k).toNat := by
  rw [Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- One step of the long division, for a divisor that is not zero. -/
private theorem div_step (M k : ℕ) {N : ℕ} (hN : 0 < N) :
    ∃ d, M / 2 ^ k = 2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat + N * (2 * d) ∧
      2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat < 2 * N := by
  have hx := div_two_pow_eq M k
  have hb := Bool.toNat_le (M.testBit k)
  have hs := Nat.mod_lt (M / 2 ^ (k + 1)) hN
  have hy := Nat.div_add_mod (M / 2 ^ (k + 1)) N
  refine ⟨M / 2 ^ (k + 1) / N, ?_, by omega⟩
  rw [hx, Nat.mul_left_comm N 2]
  omega

/-- **The remainders of the long division**: the remainder of `M / 2 ^ k` is
obtained from that of `M / 2 ^ (k + 1)` by doubling it, adding the digit of
rank `k` of `M`, and subtracting the divisor if it can be. -/
theorem div_two_pow_mod (M N k : ℕ) :
    M / 2 ^ k % N =
      if N ≤ 2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat then
        2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat - N
      else 2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.mod_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact div_two_pow_eq M k
  · obtain ⟨d, hd, ht⟩ := div_step M k hN
    rw [hd, Nat.add_mul_mod_self_left]
    generalize 2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat = t at ht ⊢
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)

/-- **The digits of the quotient**: the digit of rank `k` is `1` when the
divisor can be subtracted at that step of the long division. -/
theorem testBit_div_iff (M k : ℕ) {N : ℕ} (hN : 0 < N) :
    (M / N).testBit k = true ↔ N ≤ 2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat := by
  obtain ⟨d, hd, ht⟩ := div_step M k hN
  have h1 : M / N / 2 ^ k = M / 2 ^ k / N := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, h1, hd,
    Nat.add_mul_div_left _ _ hN]
  generalize 2 * (M / 2 ^ (k + 1) % N) + (M.testBit k).toNat = t at ht ⊢
  by_cases h : N ≤ t
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    exact iff_of_true (by omega) h
  · rw [Nat.div_eq_of_lt (by omega)]
    exact iff_of_false (by omega) h

/-! ### Sets of positions -/

section Sem

variable {A : Type} [LinearOrder A] {ℓ : ℕ}

/-- The double of a set of positions, plus one digit: the set itself, shifted
by one position, with the digit at the least position. -/
def ShiftSet (R : (Fin ℓ → A) → Prop) (b : Prop) : (Fin ℓ → A) → Prop :=
  AddSet (DblSet R) fun p => (∀ c : Lex (Fin ℓ → A), toLex p ≤ c) ∧ b

/-- “The divisor can be subtracted”: the shifted set has a digit beyond the
greatest position, or it is not below the divisor. -/
def GeSet (R : (Fin ℓ → A) → Prop) (b : Prop) (Y : (Fin ℓ → A) → Prop) : Prop :=
  (∃ q : Fin ℓ → A, (∀ c : Lex (Fin ℓ → A), c ≤ toLex q) ∧ R q) ∨ ¬LtSet (ShiftSet R b) Y

/-- One step of the long division: the shifted set, minus the divisor if it
can be subtracted. -/
def StepSet (R : (Fin ℓ → A) → Prop) (b : Prop) (Y : (Fin ℓ → A) → Prop) (p : Fin ℓ → A) :
    Prop :=
  (GeSet R b Y ∧ AddSet (AddSet (ShiftSet R b) fun r => ¬Y r) (tupBits 1) p) ∨
    (¬GeSet R b Y ∧ ShiftSet R b p)

variable [Finite A]

theorem shiftSet_tupBits (r : ℕ) (b : Bool) :
    ShiftSet (tupBits r) (b = true) = (tupBits (2 * r + b.toNat) : (Fin ℓ → A) → Prop) := by
  have hb : (fun p : Fin ℓ → A => (∀ c : Lex (Fin ℓ → A), toLex p ≤ c) ∧ b = true) =
      tupBits b.toNat := by
    funext p
    refine propext ?_
    cases b
    · exact iff_of_false (fun h => Bool.false_ne_true h.2) (bitsOf_zero _)
    · exact (and_iff_left rfl).trans (tupBits_one p).symm
  rw [ShiftSet, dblSet_tupBits, hb, addSet_tupBits]

/-- A number of `|P|` digits has a digit at some position, unless it is
zero. -/
theorem exists_tupBits_iff {N : ℕ} (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    (∃ q : Fin ℓ → A, tupBits N q) ↔ 0 < N := by
  constructor
  · rintro ⟨q, hq⟩
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd hq (bitsOf_zero _)
    · exact h
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne h.ne'
    rw [Nat.zero_testBit, ne_eq, Bool.not_eq_false] at hi
    have hic : i < Nat.card (Lex (Fin ℓ → A)) := by
      by_contra hc
      have := Nat.testBit_lt_two_pow
        (hN.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
      exact Bool.false_ne_true (this.symm.trans hi)
    obtain ⟨x, rfl⟩ := exists_orank_eq hic
    exact ⟨ofLex x, hi⟩

variable [Nonempty A]

theorem geSet_tupBits {r N : ℕ} (b : Bool) (hr : r < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    GeSet (tupBits r : (Fin ℓ → A) → Prop) (b = true) (tupBits N) ↔ N ≤ 2 * r + b.toNat := by
  rw [GeSet, shiftSet_tupBits]
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  obtain ⟨c, hc⟩ : ∃ c, Nat.card (Lex (Fin ℓ → A)) = c + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Nat.card_pos).symm⟩
  have hpow : 2 ^ Nat.card (Lex (Fin ℓ → A)) = 2 * 2 ^ c := by rw [hc, pow_succ, Nat.mul_comm]
  by_cases htop : ∃ q : Fin ℓ → A, (∀ c : Lex (Fin ℓ → A), c ≤ toLex q) ∧ tupBits r q
  · obtain ⟨q, hq, hrq⟩ := htop
    have hge : 2 ^ c ≤ r := by
      have := Nat.ge_two_pow_of_testBit hrq
      rwa [orank_isTop hq, hc, Nat.add_sub_cancel] at this
    exact iff_of_true (Or.inl ⟨q, hq, hrq⟩) (by omega)
  · have hlt : r < 2 ^ c := by
      refine Nat.lt_pow_two_of_testBit r fun j hj => ?_
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · by_contra h
        rw [Bool.not_eq_false] at h
        obtain ⟨q, hq⟩ := Finite.exists_max (id : Lex (Fin ℓ → A) → Lex (Fin ℓ → A))
        have hq' : ∀ x : Lex (Fin ℓ → A), x ≤ q := hq
        refine htop ⟨ofLex q, hq', ?_⟩
        have : orank q = c := by rw [orank_isTop hq', hc, Nat.add_sub_cancel]
        rw [← this] at h
        exact h
      · exact Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by norm_num)
          (by omega)))
    rw [ltSet_tupBits (by omega) hN]
    exact (or_iff_right htop).trans not_lt

theorem stepSet_tupBits {r N : ℕ} (b : Bool) (hr : r < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    StepSet (tupBits r) (b = true) (tupBits N) =
      (tupBits (if N ≤ 2 * r + b.toNat then 2 * r + b.toNat - N else 2 * r + b.toNat) :
        (Fin ℓ → A) → Prop) := by
  funext p
  refine propext ?_
  rw [StepSet, geSet_tupBits b hr hN, shiftSet_tupBits]
  split_ifs with h
  · rw [compl_tupBits hN, addSet_tupBits, addSet_tupBits]
    refine (or_iff_left fun h' => h'.1 h).trans
      ((and_iff_right h).trans (iff_of_eq (congrFun (tupBits_congr ?_) p)))
    generalize 2 ^ Nat.card (Lex (Fin ℓ → A)) = T at hN ⊢
    have : 2 * r + b.toNat + (T - (N + 1)) + 1 = 2 * r + b.toNat - N + T := by omega
    rw [this, Nat.add_mod_right]
  · exact (or_iff_right fun h' => h h'.1).trans (and_iff_right h)

omit [Nonempty A] in
/-- **The row above a position**, in a family of rows holding the remainders
of the long division above it: the remainder of one digit less. Above the
greatest position, it is zero. -/
theorem above_tupBits {M N : ℕ} (hM : M < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    {R : Lex (Fin ℓ → A) → (Fin ℓ → A) → Prop} {u : Lex (Fin ℓ → A)}
    (hR : ∀ u', u < u' → R u' = tupBits (M / 2 ^ orank u' % N)) :
    (fun p => ∃ u₀, u ⋖ u₀ ∧ R u₀ p) = tupBits (M / 2 ^ (orank u + 1) % N) := by
  funext p
  refine propext ?_
  by_cases h : ∃ u₀, u ⋖ u₀
  · obtain ⟨u₀, h₀⟩ := h
    rw [← orank_covBy h₀, ← hR u₀ h₀.lt]
    constructor
    · rintro ⟨u₁, h₁, hs⟩
      rwa [h₀.unique_right h₁]
    · exact fun hs => ⟨u₀, h₀, hs⟩
  · have htop : ∀ c, c ≤ u := by
      by_contra hn
      obtain ⟨w, hw⟩ := exists_covBy_of_not_min (z := OrderDual.toDual u)
        fun ha => hn fun c => ha (OrderDual.toDual c)
      exact h ⟨OrderDual.ofDual w, toDual_covBy_toDual_iff.mp hw⟩
    have hc : orank u + 1 = Nat.card (Lex (Fin ℓ → A)) := by
      have : 0 < Nat.card (Lex (Fin ℓ → A)) := (Nat.zero_le _).trans_lt (orank_lt_card u)
      rw [orank_isTop htop]
      omega
    rw [hc, Nat.div_eq_of_lt hM, Nat.zero_mod]
    exact iff_of_false (fun ⟨u₀, h₀, _⟩ => h ⟨u₀, h₀⟩) (bitsOf_zero _)

/-- The row above a position is a number of `|P|` digits. -/
private theorem rem_lt {M N : ℕ} {T : ℕ} (hM : M < T) (hN : N < T) (k : ℕ) :
    M / 2 ^ k % N < T := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · rw [Nat.mod_zero]
    exact (Nat.div_le_self _ _).trans_lt hM
  · exact (Nat.mod_lt _ h).trans hN

/-- **The rows of the long division**: a step from the row above a position
gives the remainder at that position. -/
theorem stepSet_above {M N : ℕ} (hM : M < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    {R : Lex (Fin ℓ → A) → (Fin ℓ → A) → Prop} {u : Lex (Fin ℓ → A)}
    (hR : ∀ u', u < u' → R u' = tupBits (M / 2 ^ orank u' % N)) :
    StepSet (fun p => ∃ u₀, u ⋖ u₀ ∧ R u₀ p) (tupBits M (ofLex u)) (tupBits N) =
      tupBits (M / 2 ^ orank u % N) := by
  rw [above_tupBits hM hR]
  exact (stepSet_tupBits (M.testBit (orank u)) (rem_lt hM hN _) hN).trans
    (congrArg tupBits (div_two_pow_mod M N (orank u)).symm)

/-- **The digits of the quotient**, read off the rows of the long
division. -/
theorem geSet_above {M N : ℕ} (hM : M < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) (hpos : 0 < N) (u : Lex (Fin ℓ → A)) :
    GeSet (fun p : Fin ℓ → A => ∃ u₀ : Lex (Fin ℓ → A), u ⋖ u₀ ∧
          tupBits (M / 2 ^ orank u₀ % N) p)
        (tupBits M (ofLex u : Fin ℓ → A)) (tupBits N) ↔
      tupBits (M / N) (ofLex u : Fin ℓ → A) := by
  rw [above_tupBits (R := fun u₀ : Lex (Fin ℓ → A) => tupBits (M / 2 ^ orank u₀ % N)) hM
    fun _ _ => rfl]
  exact (geSet_tupBits (M.testBit (orank u)) (rem_lt hM hN _) hN).trans
    (testBit_div_iff M (orank u) hpos).symm

end Sem

/-! ### The formulas -/

section Formulas

variable {K N : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {ℓ : ℕ} {γ : Type}

/-- **The double of a number, plus a digit**: the digit is a formula of the
other variables. -/
noncomputable def shiftF (ν : N.Formula (γ ⊕ Fin ℓ)) (β : N.Formula γ) :
    N.Formula (γ ⊕ Fin ℓ) :=
  addF ι (dblF ι ν) (ι.onFormula (minTupF Sum.inr) ⊓ Formula.relabel Sum.inl β)

/-- **“The divisor can be subtracted”**, as a formula; the position variables
are not read. -/
noncomputable def geF (ν : N.Formula (γ ⊕ Fin ℓ)) (β : N.Formula γ)
    (ν₂ : N.Formula (γ ⊕ Fin ℓ)) : N.Formula (γ ⊕ Fin ℓ) :=
  Formula.iExs (Fin ℓ) (ι.onFormula (maxTupF Sum.inr) ⊓ atQ ν) ⊔
    ∼(ltF ι (shiftF ι ν β) ν₂)

/-- **One step of the long division.** -/
noncomputable def divStepF (ν : N.Formula (γ ⊕ Fin ℓ)) (β : N.Formula γ)
    (ν₂ : N.Formula (γ ⊕ Fin ℓ)) : N.Formula (γ ⊕ Fin ℓ) :=
  (geF ι ν β ν₂ ⊓ addF ι (addF ι (shiftF ι ν β) (∼ν₂)) (ι.onFormula (minTupF Sum.inr))) ⊔
    (∼(geF ι ν β ν₂) ⊓ shiftF ι ν β)

/-- **The row above a position**, the rows being given by a formula of an
index and a position. -/
noncomputable def aboveF (ρ : N.Formula (((γ ⊕ Fin ℓ) ⊕ Fin ℓ) ⊕ Fin ℓ)) :
    N.Formula ((γ ⊕ Fin ℓ) ⊕ Fin ℓ) :=
  exMid (ι.onFormula (succTupF (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ⊓ ρ)

variable {A : Type} [K.Structure A] [LinearOrder A] [N.Structure A] [ι.IsExpansionOn A]

theorem realize_shiftF (ν : N.Formula (γ ⊕ Fin ℓ)) (β : N.Formula γ) (g : γ → A)
    (p : Fin ℓ → A) :
    (shiftF ι ν β).Realize (Sum.elim g p) ↔
      ShiftSet (fun p' => ν.Realize (Sum.elim g p')) (β.Realize g) p := by
  rw [shiftF, realize_addF, ShiftSet]
  refine iff_of_eq (congrArg₂ (fun X Y => AddSet X Y p) ?_ ?_)
  · funext p'
    exact propext (realize_dblF ι ν g p')
  · funext p'
    exact propext (Formula.realize_inf.trans
      (and_congr (realize_oneF ι g p') Formula.realize_relabel))

theorem realize_geF (ν : N.Formula (γ ⊕ Fin ℓ)) (β : N.Formula γ)
    (ν₂ : N.Formula (γ ⊕ Fin ℓ)) (g : γ → A) (p : Fin ℓ → A) :
    (geF ι ν β ν₂).Realize (Sum.elim g p) ↔
      GeSet (fun p' => ν.Realize (Sum.elim g p')) (β.Realize g)
        (fun p' => ν₂.Realize (Sum.elim g p')) := by
  rw [geF, Formula.realize_sup, Formula.realize_not, realize_ltF, GeSet]
  refine or_congr ?_ (not_congr (iff_of_eq (congrArg
    (fun X => LtSet X fun p' => ν₂.Realize (Sum.elim g p'))
    (funext fun p' => propext (realize_shiftF ι ν β g p')))))
  refine Formula.realize_iExs.trans (exists_congr fun q => ?_)
  refine Formula.realize_inf.trans (and_congr ?_ (realize_atQ ν g p q))
  exact (realize_lift ι _ _).trans
    ((realize_maxTupF (L := K) (v := Sum.elim (Sum.elim g p) q) Sum.inr).trans
      (tup_isTop_iff (t := q)).symm)

theorem realize_divStepF [Finite A] (ν : N.Formula (γ ⊕ Fin ℓ)) (β : N.Formula γ)
    (ν₂ : N.Formula (γ ⊕ Fin ℓ)) (g : γ → A) (p : Fin ℓ → A) :
    (divStepF ι ν β ν₂).Realize (Sum.elim g p) ↔
      StepSet (fun p' => ν.Realize (Sum.elim g p')) (β.Realize g)
        (fun p' => ν₂.Realize (Sum.elim g p')) p := by
  have hs : (fun p' => (shiftF ι ν β).Realize (Sum.elim g p')) =
      ShiftSet (fun p' => ν.Realize (Sum.elim g p')) (β.Realize g) :=
    funext fun p' => propext (realize_shiftF ι ν β g p')
  rw [divStepF, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf,
    Formula.realize_not, realize_geF, realize_shiftF, realize_addF, StepSet]
  refine or_congr (and_congr Iff.rfl (iff_of_eq (congrArg₂ (fun X Y => AddSet X Y p) ?_ ?_)))
    Iff.rfl
  · funext p'
    exact propext ((realize_addF ι (shiftF ι ν β) (∼ν₂) g p').trans (iff_of_eq (congrArg₂
      (fun X Y => AddSet X Y p') hs (funext fun r => propext Formula.realize_not))))
  · funext p'
    exact propext ((realize_oneF ι g p').trans (tupBits_one p').symm)

theorem realize_aboveF (ρ : N.Formula (((γ ⊕ Fin ℓ) ⊕ Fin ℓ) ⊕ Fin ℓ)) (g : γ → A)
    (u p : Fin ℓ → A) :
    (aboveF ι ρ).Realize (Sum.elim (Sum.elim g u) p) ↔
      ∃ u₀ : Fin ℓ → A, toLex u ⋖ toLex u₀ ∧
        ρ.Realize (Sum.elim (Sum.elim (Sum.elim g u) u₀) p) := by
  refine (realize_exMid _ (Sum.elim g u) p).trans (exists_congr fun u₀ => ?_)
  refine Formula.realize_inf.trans (and_congr ?_ Iff.rfl)
  exact (realize_lift ι _ _).trans
    ((realize_succTupF (L := K) (v := Sum.elim (Sum.elim (Sum.elim g u) u₀) p)
      (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)).trans
      (tupSucc_iff_covBy (t := u) (t' := u₀)))

section Above

variable {ρ : N.Formula (((γ ⊕ Fin ℓ) ⊕ Fin ℓ) ⊕ Fin ℓ)} {ν₁ ν₂ : N.Formula (γ ⊕ Fin ℓ)}
  {g : γ → A} {R : Lex (Fin ℓ → A) → (Fin ℓ → A) → Prop} {X Y : (Fin ℓ → A) → Prop}

/-- The row above a position, for rows given by a formula. -/
private theorem above_eq
    (hρ : ∀ u u₀ p' : Fin ℓ → A,
      ρ.Realize (Sum.elim (Sum.elim (Sum.elim g u) u₀) p') ↔ R (toLex u₀) p')
    (u : Fin ℓ → A) :
    (fun p' => (aboveF ι ρ).Realize (Sum.elim (Sum.elim g u) p')) =
      fun p' => ∃ u₀ : Lex (Fin ℓ → A), toLex u ⋖ u₀ ∧ R u₀ p' :=
  funext fun p' => propext ((realize_aboveF ι ρ g u p').trans
    ⟨fun ⟨u₀, h, hr⟩ => ⟨toLex u₀, h, (hρ u u₀ p').mp hr⟩,
      fun ⟨u₀, h, hr⟩ => ⟨ofLex u₀, h, (hρ u (ofLex u₀) p').mpr hr⟩⟩)

/-- **A step of the long division from the row above**: the dividend and the
divisor are numbers of the parameters, and the digit added is that of the
dividend at the index. -/
theorem realize_divStepF_above [Finite A]
    (hρ : ∀ u u₀ p' : Fin ℓ → A,
      ρ.Realize (Sum.elim (Sum.elim (Sum.elim g u) u₀) p') ↔ R (toLex u₀) p')
    (h₁ : ∀ p' : Fin ℓ → A, ν₁.Realize (Sum.elim g p') ↔ X p')
    (h₂ : ∀ p' : Fin ℓ → A, ν₂.Realize (Sum.elim g p') ↔ Y p') (u p : Fin ℓ → A) :
    (divStepF ι (aboveF ι ρ) ν₁ (weaken ν₂)).Realize (Sum.elim (Sum.elim g u) p) ↔
      StepSet (fun p' => ∃ u₀ : Lex (Fin ℓ → A), toLex u ⋖ u₀ ∧ R u₀ p') (X u) Y p := by
  have hy : (fun p' => (weaken ν₂ : N.Formula ((γ ⊕ Fin ℓ) ⊕ Fin ℓ)).Realize
      (Sum.elim (Sum.elim g u) p')) = Y :=
    funext fun p' => propext ((realize_weaken ν₂ g u p').trans (h₂ p'))
  refine (realize_divStepF ι _ _ _ (Sum.elim g u) p).trans ?_
  rw [above_eq ι hρ u, hy, propext (h₁ u)]

/-- **The comparison of a step of the long division from the row above.** -/
theorem realize_geF_above
    (hρ : ∀ u u₀ p' : Fin ℓ → A,
      ρ.Realize (Sum.elim (Sum.elim (Sum.elim g u) u₀) p') ↔ R (toLex u₀) p')
    (h₁ : ∀ p' : Fin ℓ → A, ν₁.Realize (Sum.elim g p') ↔ X p')
    (h₂ : ∀ p' : Fin ℓ → A, ν₂.Realize (Sum.elim g p') ↔ Y p') (u p : Fin ℓ → A) :
    (geF ι (aboveF ι ρ) ν₁ (weaken ν₂)).Realize (Sum.elim (Sum.elim g u) p) ↔
      GeSet (fun p' => ∃ u₀ : Lex (Fin ℓ → A), toLex u ⋖ u₀ ∧ R u₀ p') (X u) Y := by
  have hy : (fun p' => (weaken ν₂ : N.Formula ((γ ⊕ Fin ℓ) ⊕ Fin ℓ)).Realize
      (Sum.elim (Sum.elim g u) p')) = Y :=
    funext fun p' => propext ((realize_weaken ν₂ g u p').trans (h₂ p'))
  refine (realize_geF ι _ _ _ (Sum.elim g u) p).trans ?_
  rw [above_eq ι hρ u, hy, propext (h₁ u)]

end Above

end Formulas

/-! ### The positions from the greatest down, as sweep data -/

variable {K : Language.{0, 0}}

section RevData

variable {e : StepDef (K.sum Language.order)} {ℓ : ℕ}

variable (e ℓ) in
/-- “The position is the greatest one.” -/
noncomputable def revBotF : ((K.sum Language.order).sum e.B.lang).Formula (Fin ℓ) :=
  LHom.sumInl.onFormula (maxTupF id)

variable (e ℓ) in
/-- “The first position covers the second.” -/
noncomputable def revCovF : ((K.sum Language.order).sum e.B.lang).Formula (Fin ℓ ⊕ Fin ℓ) :=
  LHom.sumInl.onFormula (succTupF Sum.inr Sum.inl)

variable {A : Type} [K.Structure A] [LinearOrder A]

/-- The positions, in the reverse of the lexicographic order. -/
def revIx (A : Type) (ℓ : ℕ) : (Fin ℓ → A) ≃ (Lex (Fin ℓ → A))ᵒᵈ :=
  toLex.trans OrderDual.toDual

private theorem realize_revBotF (i : Fin ℓ → A) :
    (@Formula.Realize _ A (ctxStr e A) _ (revBotF e ℓ) i) ↔
      ∀ c : (Lex (Fin ℓ → A))ᵒᵈ, revIx A ℓ i ≤ c := by
  let := e.B.structure (e.inflLimit A)
  exact ((LHom.realize_onFormula
    (LHom.sumInl : K.sum Language.order →ᴸ (K.sum Language.order).sum e.B.lang) _).trans
    ((realize_maxTupF (L := K) (v := i) id).trans (tup_isTop_iff (t := i)).symm)).trans
    ⟨fun h c => h (OrderDual.ofDual c), fun h c => h (OrderDual.toDual c)⟩

private theorem realize_revCovF (i₀ i : Fin ℓ → A) :
    (@Formula.Realize _ A (ctxStr e A) _ (revCovF e ℓ) (Sum.elim i₀ i)) ↔
      revIx A ℓ i₀ ⋖ revIx A ℓ i := by
  let := e.B.structure (e.inflLimit A)
  exact ((LHom.realize_onFormula
    (LHom.sumInl : K.sum Language.order →ᴸ (K.sum Language.order).sum e.B.lang) _).trans
    ((realize_succTupF (L := K) (v := Sum.elim i₀ i) Sum.inr Sum.inl).trans
      (tupSucc_iff_covBy (t := i) (t' := i₀)))).trans toDual_covBy_toDual_iff.symm

end RevData

/-! ### The rows: the remainders of the long division -/

/-- **The remainders of the long division** of `F` by `G`: a family with a
position as further parameters, whose value is the remainder by `G` of the
quotient of `F` by the power of two of the rank of the position. -/
noncomputable def remFam {a : ℕ} (ℓ : ℕ) (F G : Fam K a) : Fam K (a + ℓ) :=
  fun A _ _ x => F A (fun k => x (Fin.castAdd ℓ k)) /
    2 ^ orank (toLex fun k => x (Fin.natAdd a k)) % G A fun k => x (Fin.castAdd ℓ k)

section Theta

variable {e : StepDef (K.sum Language.order)} {a ℓ : ℕ}

/-- **The row of a position**: a step of the long division from the row of
the position above. -/
noncomputable def divTheta (jF jG : e.B.lang.Relations (a + ℓ)) :
    (((K.sum Language.order).sum e.B.lang).sum (sweepBlock a ℓ ℓ).lang).Formula
      ((Fin a ⊕ Fin ℓ) ⊕ Fin ℓ) :=
  divStepF (sweepHom e a ℓ ℓ)
    (aboveF (sweepHom e a ℓ ℓ)
      (rowAt (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr))
    (LHom.sumInl.onFormula (numAt jF id)) (weaken (LHom.sumInl.onFormula (numAt jG id)))

private theorem realize_divTheta {jF jG : e.B.lang.Relations (a + ℓ)} {F G : Fam K a}
    (hjF : e.Computes jF (digRel ℓ F)) (hjG : e.Computes jG (digRel ℓ G)) (A : Type)
    [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
    (ρ : (sweepBlock a ℓ ℓ).Assignment A) (w : Fin a → A) (i p : Fin ℓ → A) :
    (@Formula.Realize _ A
        (@SOBlock.structure₁ ((K.sum Language.order).sum e.B.lang) (sweepBlock a ℓ ℓ) A
          (ctxStr e A) ρ) _ (divTheta jF jG) (Sum.elim (Sum.elim w i) p)) ↔
      StepSet (fun p' => ∃ u₀ : Lex (Fin ℓ → A), toLex i ⋖ u₀ ∧ ρ true (j3 w (ofLex u₀) p'))
        (tupBits (F A w) i) (tupBits (G A w)) p := by
  have hF := fun p' : Fin ℓ → A => realize_numAt hjF A id w p'
  have hG := fun p' : Fin ℓ → A => realize_numAt hjG A id w p'
  have hrow := fun (u u₀ p' : Fin ℓ → A) =>
    @realize_rowAt ((K.sum Language.order).sum e.B.lang) a ℓ ℓ _ A (ctxStr e A) ρ
      (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr
      (Sum.elim (Sum.elim (Sum.elim w u) u₀) p')
  let := e.B.structure (e.inflLimit A)
  let := (sweepBlock a ℓ ℓ).structure ρ
  have : (sweepHom e a ℓ ℓ).IsExpansionOn A := isExpansionOn_comp _ _ A
  have hl : ∀ {α : Type} (φ : ((K.sum Language.order).sum e.B.lang).Formula α) (v : α → A),
      ((LHom.sumInl : (K.sum Language.order).sum e.B.lang →ᴸ
        ((K.sum Language.order).sum e.B.lang).sum (sweepBlock a ℓ ℓ).lang).onFormula φ).Realize
          v ↔ φ.Realize v :=
    fun φ v => LHom.realize_onFormula _ φ
  exact realize_divStepF_above (sweepHom e a ℓ ℓ)
    (R := fun u₀ p' => ρ true (j3 w (ofLex u₀) p')) hrow
    (fun p' => (hl _ _).trans (hF p')) (fun p' => (hl _ _).trans (hG p')) i p

end Theta

/-! ### Closure of the numbers computed by a tower -/

section Dig

variable {e₀ : StepDef (K.sum Language.order)} {ℓ : ℕ}

/-- **The remainders of the long division are computed by a tower**, for
numbers their digits determine. -/
theorem Dig.remFam {a : ℕ} {F G : Fam K a} (hF : Dig e₀ ℓ F) (hG : Dig e₀ ℓ G)
    (bF : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      F A w < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (bG : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      G A w < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    Dig e₀ ℓ (remFam ℓ F G) := by
  intro e x
  obtain ⟨e₁, y₁, jF, hjF⟩ := hF e x
  obtain ⟨e₂, y₂, jG, hjG⟩ := hG e₁ (x.trans y₁)
  have hjF' := hjF.ext y₂
  obtain ⟨e₃, y₃, jR, hjR⟩ := exists_ext_of_sweep e₂ (revBotF e₂ ℓ) (revCovF e₂ ℓ)
    (divTheta (y₂.sym jF) jG) (digRel ℓ (Digits.remFam ℓ F G)) (fun A _ _ _ _ w i p => by
      have key := @inflLimit_sweep _ a ℓ ℓ A (ctxStr e₂ A) (Lex (Fin ℓ → A))ᵒᵈ _ _
        (revIx A ℓ) (revBotF e₂ ℓ) (revCovF e₂ ℓ) (divTheta (y₂.sym jF) jG)
        realize_revBotF realize_revCovF
        (fun w u R p => StepSet
          (fun p' => ∃ u₀ : Lex (Fin ℓ → A), OrderDual.ofDual u ⋖ u₀ ∧
            R (OrderDual.toDual u₀) p')
          (tupBits (F A w) (ofLex (OrderDual.ofDual u))) (tupBits (G A w)) p)
        (fun w u => tupBits (F A w / 2 ^ orank (OrderDual.ofDual u) % G A w))
        (fun w u R hR => stepSet_above (bF A w) (bG A w)
          (R := fun u' => R (OrderDual.toDual u')) (u := OrderDual.ofDual u)
          fun u' hu' => hR (OrderDual.toDual u') (OrderDual.toDual_lt_toDual.mpr hu'))
        (fun ρ w i p => realize_divTheta hjF' hjG A ρ w i p)
        w i p
      refine key.trans (iff_of_eq ?_)
      simp only [digRel, Digits.remFam, j3, Fin.append_left, Fin.append_right]
      rfl)
  exact ⟨e₃, (y₁.trans y₂).trans y₃, jR, hjR⟩

/-- A row of the long division, read in a tower that computes the rows. -/
private theorem realize_remRow {e : StepDef (K.sum Language.order)} {a : ℕ} {F G : Fam K a}
    {jR : e.B.lang.Relations (a + ℓ + ℓ)} (hjR : e.Computes jR (digRel ℓ (remFam ℓ F G)))
    {γ : Type} (ws : Fin a → γ) (us ps : Fin ℓ → γ) (A : Type) [K.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] (v : γ → A) :
    (@Formula.Realize _ A (ctxStr e A) _ (ctxAt jR (Fin.append (Fin.append ws us) ps)) v) ↔
      tupBits (F A (v ∘ ws) / 2 ^ orank (toLex (v ∘ us)) % G A (v ∘ ws)) (v ∘ ps) := by
  refine (realize_ctxAt hjR A _ _).trans (iff_of_eq ?_)
  have hx : (fun k => v (Fin.append (Fin.append ws us) ps k)) = j3 (v ∘ ws) (v ∘ us) (v ∘ ps) :=
    (comp_append _ _ _).trans (congrArg (fun f => Fin.append f _) (comp_append _ _ _))
  rw [hx]
  simp only [digRel, remFam, j3, Fin.append_left, Fin.append_right]

/-- **Closure under the remainder of the division**, for numbers their digits
determine: the remainder is the last row of the long division. -/
theorem Dig.mod {a : ℕ} {F G : Fam K a} (hF : Dig e₀ ℓ F) (hG : Dig e₀ ℓ G)
    (bF : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      F A w < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (bG : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      G A w < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    Dig e₀ ℓ (fun A _ _ w => F A w % G A w) := by
  intro e x
  obtain ⟨e₁, y₁, jR, hjR⟩ := Dig.remFam hF hG bF bG e x
  obtain ⟨e₂, y₂, j, hj⟩ := exists_ext_of_num e₁
    (Formula.iExs (Fin ℓ) (LHom.sumInl.onFormula (minTupF Sum.inr) ⊓
      ctxAt jR (Fin.append (Fin.append (fun k => Sum.inl (Sum.inl k)) Sum.inr)
        fun k => Sum.inl (Sum.inr k))))
    (fun A _ _ w => F A w % G A w)
    (fun A _ _ _ _ w p => by
      have hrow := fun u : Fin ℓ → A => realize_remRow hjR
        (fun k => Sum.inl (Sum.inl k)) Sum.inr (fun k => Sum.inl (Sum.inr k)) A
        (Sum.elim (Sum.elim w p) u)
      let := e₁.B.structure (e₁.inflLimit A)
      refine Formula.realize_iExs.trans ?_
      have hmin : ∀ u : Fin ℓ → A,
          ((LHom.sumInl : K.sum Language.order →ᴸ
            (K.sum Language.order).sum e₁.B.lang).onFormula (minTupF Sum.inr)).Realize
              (Sum.elim (Sum.elim w p) u) ↔ ∀ c : Lex (Fin ℓ → A), toLex u ≤ c := fun u =>
        (LHom.realize_onFormula _ _).trans
          ((realize_minTupF (L := K) (v := Sum.elim (Sum.elim w p) u) Sum.inr).trans
            (tup_isBot_iff (t := u)).symm)
      have hzero : ∀ u : Fin ℓ → A, (∀ c : Lex (Fin ℓ → A), toLex u ≤ c) →
          F A w / 2 ^ orank (toLex u) % G A w = F A w % G A w := fun u hu => by
        rw [orank_eq_zero hu, pow_zero, Nat.div_one]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨h1, h2⟩ := Formula.realize_inf.mp hu
        have := (hrow u).mp h2
        rwa [← hzero u ((hmin u).mp h1)]
      · intro h
        obtain ⟨u, hu⟩ := Finite.exists_min (id : Lex (Fin ℓ → A) → Lex (Fin ℓ → A))
        have hu' : ∀ c : Lex (Fin ℓ → A), toLex (ofLex u) ≤ c := hu
        refine ⟨ofLex u, Formula.realize_inf.mpr ⟨(hmin _).mpr hu', (hrow _).mpr ?_⟩⟩
        rw [← hzero _ hu'] at h
        exact h)
  exact ⟨e₂, y₁.trans y₂, j, hj⟩

/-- **Closure under the quotient of the division**, for numbers their digits
determine: the digit of the quotient at a position is `1` when the divisor,
which is not zero, can be subtracted at that step of the long division. -/
theorem Dig.div {a : ℕ} {F G : Fam K a} (hF : Dig e₀ ℓ F) (hG : Dig e₀ ℓ G)
    (bF : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      F A w < 2 ^ Nat.card (Lex (Fin ℓ → A)))
    (bG : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A),
      G A w < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    Dig e₀ ℓ (fun A _ _ w => F A w / G A w) := by
  intro e x
  obtain ⟨e₁, y₁, jF, hjF⟩ := hF e x
  obtain ⟨e₂, y₂, jG, hjG⟩ := hG e₁ (x.trans y₁)
  obtain ⟨e₃, y₃, jR, hjR⟩ := Dig.remFam hF hG bF bG e₂ ((x.trans y₁).trans y₂)
  have hjF' := (hjF.ext y₂).ext y₃
  have hjG' := hjG.ext y₃
  obtain ⟨e₄, y₄, j, hj⟩ := exists_ext_of_num e₃
    (Formula.iExs (Fin ℓ) (atQ (numAt (y₃.sym jG) id)) ⊓
      Formula.relabel (Sum.elim id Sum.inr)
        (geF LHom.sumInl
          (aboveF LHom.sumInl
            (ctxAt jR (Fin.append (Fin.append (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
              Sum.inr)))
          (numAt (y₃.sym (y₂.sym jF)) id) (weaken (numAt (y₃.sym jG) id))))
    (fun A _ _ w => F A w / G A w)
    (fun A _ _ _ _ w p => by
      have h1 := fun p' => realize_numAt hjF' A id w p'
      have h2 := fun p' => realize_numAt hjG' A id w p'
      have hrow := fun u u₀ p' : Fin ℓ → A => realize_remRow hjR
        (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr A
        (Sum.elim (Sum.elim (Sum.elim w u) u₀) p')
      let := e₃.B.structure (e₃.inflLimit A)
      have hge := realize_geF_above (K := K) LHom.sumInl
        (R := fun u₀ p' => tupBits (F A w / 2 ^ orank u₀ % G A w) p') hrow h1 h2 p p
      have hpos : (∃ q : Fin ℓ → A, tupBits (G A w) q) ↔ 0 < G A w :=
        exists_tupBits_iff (bG A w)
      refine Formula.realize_inf.trans ((and_congr
        ((Formula.realize_iExs.trans (exists_congr fun q =>
          (realize_atQ _ w p q).trans (h2 q))).trans hpos)
        (Formula.realize_relabel.trans ((iff_of_eq (congrArg _ ?_)).trans hge))).trans ?_)
      · funext y
        rcases y with y | y <;> rfl
      · constructor
        · rintro ⟨hN, h⟩
          exact (geSet_above (bF A w) (bG A w) hN (toLex p)).mp h
        · intro h
          have hN : 0 < G A w := by
            rcases Nat.eq_zero_or_pos (G A w) with h0 | h0
            · rw [h0, Nat.div_zero] at h
              exact absurd h (bitsOf_zero _)
            · exact h0
          exact ⟨hN, (geSet_above (bF A w) (bG A w) hN (toLex p)).mpr h⟩)
  exact ⟨e₄, ((y₁.trans y₂).trans y₃).trans y₄, j, hj⟩

end Dig

end Digits

end DescriptiveComplexity
