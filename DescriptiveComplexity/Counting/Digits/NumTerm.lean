/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.PostArith
public import DescriptiveComplexity.Counting.Digits.NormalForm
public import DescriptiveComplexity.Numbers.Primes
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.NatCard
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.Counting.Digits.NormalForm

/-!
# Numbers coded by tuples, as arithmetic terms

An arithmetic term (`DescriptiveComplexity.ATerm`) sums and multiplies over
tuples of elements. To sum over *numbers* – the candidate divisors of a
number, the primes of an interval – a number is coded by a tuple: a **code**
is a pair of an index `i < c₀` and an `ℓ`-tuple `p̄`, and its value
(`DescriptiveComplexity.ATerm.codeVal`) is `i * |A| ^ ℓ` plus the rank of `p̄`
in the lexicographic order. The codes are in bijection with the numbers below
`c₀ * |A| ^ ℓ`; the indices are what leaves more than one number at a
one-element structure.

This file gives the terms that compute with codes:

* tests with values `0` and `1` (`DescriptiveComplexity.ATerm.ltT`,
  `DescriptiveComplexity.ATerm.eqT`) and the choice between two terms
  (`DescriptiveComplexity.ATerm.iteT`), all written with the truncated
  difference;
* the value of a code (`DescriptiveComplexity.ATerm.codeT`), and sums and
  products over all the codes (`DescriptiveComplexity.ATerm.codeSum`,
  `DescriptiveComplexity.ATerm.codeProd`);
* **primality** of the value of a code, by trial division
  (`DescriptiveComplexity.ATerm.primeT`);
* the **factorial** of a term (`DescriptiveComplexity.ATerm.factT`), and a
  family of terms read at the code a given amount below the code at hand
  (`DescriptiveComplexity.ATerm.shiftT`);
* **Chinese remaindering** (`DescriptiveComplexity.ATerm.crtT`): the number
  below the product of a definable set of primes whose residues modulo these
  primes are given by a term. The inverses the formula needs are found by a
  search over the codes below the prime. With the primes of an interval
  `(a, a²]` as moduli (`DescriptiveComplexity.ATerm.primeInT`), the term
  computes any number with few enough binary digits
  (`DescriptiveComplexity.ATerm.eval_crtT_primeInT`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ATerm

variable {N : Language.{0, 0}} {α : Type}

/-! ### Tests -/

/-- `1` if the term is positive, `0` otherwise. -/
def posT (t : ATerm N α) : ATerm N α :=
  sub t (sub t (const 1))

/-- `1` if the term is zero, `0` otherwise. -/
def zeroT (t : ATerm N α) : ATerm N α :=
  sub (const 1) t

/-- `1` if the first term is less than the second, `0` otherwise. -/
def ltT (s t : ATerm N α) : ATerm N α :=
  posT (sub t s)

/-- `1` if the two terms are equal, `0` otherwise. -/
def eqT (s t : ATerm N α) : ATerm N α :=
  mul (zeroT (sub s t)) (zeroT (sub t s))

/-- The first term where the test is `1`, the second where it is `0`. -/
def iteT (b s t : ATerm N α) : ATerm N α :=
  add (mul b s) (mul (zeroT b) t)

section Tests

variable {A : Type} [N.Structure A] (v : α → A)

theorem eval_posT (t : ATerm N α) : (posT t).eval v = if 0 < t.eval v then 1 else 0 := by
  simp only [posT, eval]
  split_ifs <;> omega

theorem eval_zeroT (t : ATerm N α) : (zeroT t).eval v = if t.eval v = 0 then 1 else 0 := by
  simp only [zeroT, eval]
  split_ifs <;> omega

theorem eval_ltT (s t : ATerm N α) :
    (ltT s t).eval v = if s.eval v < t.eval v then 1 else 0 := by
  simp only [ltT, eval_posT, eval, Nat.sub_pos_iff_lt]

theorem eval_eqT (s t : ATerm N α) :
    (eqT s t).eval v = if s.eval v = t.eval v then 1 else 0 := by
  simp only [eqT, eval, eval_zeroT, Nat.sub_eq_zero_iff_le]
  rcases lt_trichotomy (s.eval v) (t.eval v) with h | h | h
  · simp [h.le, h.ne, h.not_ge]
  · simp [h]
  · simp [h.le, h.ne', h.not_ge]

theorem eval_iteT (b s t : ATerm N α) {P : Prop} [Decidable P]
    (hb : b.eval v = if P then 1 else 0) :
    (iteT b s t).eval v = if P then s.eval v else t.eval v := by
  simp only [iteT, eval, eval_zeroT, hb]
  split_ifs <;> simp_all

end Tests

/-! ### Codes -/

section Codes

variable {K : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {γ : Type} (c₀ ℓ : ℕ)

/-- The rank of a tuple of variables in the lexicographic order: the number
of tuples below it. -/
noncomputable def rankT (f : Fin ℓ → γ) : ATerm N γ :=
  sum ℓ (ind (ι.onFormula (lexSelLtF Sum.inr (Sum.inl ∘ f))))

/-- **The value of a code**, as a term: the index times the number of tuples,
plus the rank of the tuple. -/
noncomputable def codeT (i : ℕ) (f : Fin ℓ → γ) : ATerm N γ :=
  add (mul (const i) (sum ℓ (const 1))) (rankT ι ℓ f)

/-- The sum of a family of terms over all the codes. -/
noncomputable def codeSum (t : Fin c₀ → ATerm N (γ ⊕ Fin ℓ)) : ATerm N γ :=
  listSum ((List.finRange c₀).map fun i => sum ℓ (t i))

/-- The product of a family of terms over all the codes. -/
noncomputable def codeProd (t : Fin c₀ → ATerm N (γ ⊕ Fin ℓ)) : ATerm N γ :=
  listProd ((List.finRange c₀).map fun i => prod ℓ (t i))

variable {c₀ ℓ} {A : Type} [LinearOrder A]

variable (c₀) in
/-- **The value of a code**: the index times the number of tuples, plus the
rank of the tuple in the lexicographic order. -/
noncomputable def codeVal (c : Fin c₀ × (Fin ℓ → A)) : ℕ :=
  c.1 * Nat.card A ^ ℓ + orank (toLex c.2)

theorem codeVal_lt [Finite A] (c : Fin c₀ × (Fin ℓ → A)) :
    codeVal c₀ c < c₀ * Nat.card A ^ ℓ := by
  have h := orank_lt_card (toLex c.2)
  rw [Digits.card_lex_tuple] at h
  have hi : (c.1 : ℕ) + 1 ≤ c₀ := c.1.isLt
  calc codeVal c₀ c < c.1 * Nat.card A ^ ℓ + Nat.card A ^ ℓ := by
        rw [codeVal]
        omega
    _ = (c.1 + 1) * Nat.card A ^ ℓ := by ring
    _ ≤ c₀ * Nat.card A ^ ℓ := Nat.mul_le_mul_right _ hi

theorem codeVal_injective [Finite A] :
    Function.Injective (codeVal c₀ : Fin c₀ × (Fin ℓ → A) → ℕ) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  have hp := orank_lt_card (toLex p)
  have hq := orank_lt_card (toLex q)
  rw [Digits.card_lex_tuple] at hp hq
  simp only [codeVal] at h
  have hpos : 0 < Nat.card A ^ ℓ := by omega
  have hij : (i : ℕ) = j := by
    have h₁ := congrArg (· / Nat.card A ^ ℓ) h
    simp only [Nat.add_comm _ (orank _), Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hq, zero_add] at h₁
    exact h₁
  have hr : orank (toLex p) = orank (toLex q) := by
    rw [hij] at h
    omega
  rw [Prod.mk.injEq]
  exact ⟨Fin.ext hij, toLex.injective (orank_inj hr)⟩

/-- Every number below `c₀ * |A| ^ ℓ` is the value of a code. -/
theorem exists_codeVal_eq [Finite A] {n : ℕ} (h : n < c₀ * Nat.card A ^ ℓ) :
    ∃ c : Fin c₀ × (Fin ℓ → A), codeVal c₀ c = n := by
  have hpos : 0 < Nat.card A ^ ℓ := by
    rcases Nat.eq_zero_or_pos (Nat.card A ^ ℓ) with h0 | h0
    · rw [h0] at h
      omega
    · exact h0
  have hi : n / Nat.card A ^ ℓ < c₀ := (Nat.div_lt_iff_lt_mul hpos).mpr h
  obtain ⟨q, hq⟩ := exists_orank_eq (A := Lex (Fin ℓ → A)) (m := n % Nat.card A ^ ℓ)
    (by rw [Digits.card_lex_tuple]; exact Nat.mod_lt _ hpos)
  refine ⟨(⟨n / Nat.card A ^ ℓ, hi⟩, ofLex q), ?_⟩
  simp only [codeVal, toLex_ofLex, hq]
  exact Nat.div_add_mod' n _

/-- Codes compare as their values do: by the index first, then by the tuple
in the lexicographic order. -/
theorem codeVal_lt_codeVal_iff [Finite A] {c c' : Fin c₀ × (Fin ℓ → A)} :
    codeVal c₀ c < codeVal c₀ c' ↔ c.1 < c'.1 ∨ c.1 = c'.1 ∧ toLex c.2 < toLex c'.2 := by
  have hp := orank_lt_card (toLex c.2)
  have hq := orank_lt_card (toLex c'.2)
  rw [Digits.card_lex_tuple] at hp hq
  simp only [codeVal]
  rcases lt_trichotomy c.1 c'.1 with h | h | h
  · have h' : (c.1 : ℕ) + 1 ≤ c'.1 := h
    have := Nat.mul_le_mul_right (Nat.card A ^ ℓ) h'
    rw [Nat.succ_mul] at this
    exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
  · rw [h]
    simp only [lt_self_iff_false, true_and, false_or, Nat.add_lt_add_iff_left]
    exact ⟨fun hlt => lt_of_not_ge fun hle => absurd (orank_le_orank hle) (by omega),
      orank_lt_orank⟩
  · have h' : (c'.1 : ℕ) + 1 ≤ c.1 := h
    have := Nat.mul_le_mul_right (Nat.card A ^ ℓ) h'
    rw [Nat.succ_mul] at this
    refine ⟨fun _ => by omega, ?_⟩
    rintro (h'' | ⟨h'', -⟩)
    · exact absurd h'' (lt_asymm h)
    · exact absurd h'' (ne_of_gt h)

/-- The code of value `0` has index `0` and the least tuple. -/
theorem codeVal_pos_iff [Finite A] {c : Fin c₀ × (Fin ℓ → A)} :
    0 < codeVal c₀ c ↔ 0 < (c.1 : ℕ) ∨ ∃ q : Fin ℓ → A, toLex q < toLex c.2 := by
  simp only [codeVal]
  constructor
  · intro h
    by_contra hcon
    rw [not_or, not_exists] at hcon
    have h0 : orank (toLex c.2) = 0 :=
      orank_eq_zero fun a => not_lt.mp (hcon.2 (ofLex a))
    have h1 : (c.1 : ℕ) = 0 := by omega
    rw [h0, h1] at h
    omega
  · rintro (h | ⟨q, hq⟩)
    · have hpos : 0 < Nat.card A ^ ℓ := by
        have := orank_lt_card (toLex c.2)
        rw [Digits.card_lex_tuple] at this
        omega
      exact lt_of_lt_of_le (Nat.mul_pos h hpos) (Nat.le_add_right _ _)
    · have := orank_lt_orank hq
      omega

/-- There are `n` codes with a value below `n`. -/
theorem card_codeVal_lt [Finite A] {n : ℕ} (hn : n ≤ c₀ * Nat.card A ^ ℓ) :
    Nat.card {c : Fin c₀ × (Fin ℓ → A) // codeVal c₀ c < n} = n := by
  classical
  have e : {c : Fin c₀ × (Fin ℓ → A) // codeVal c₀ c < n} ≃ Finset.range n :=
    Equiv.ofBijective (fun c => ⟨codeVal c₀ c.val, Finset.mem_range.mpr c.property⟩)
      ⟨fun c c' h => Subtype.ext (codeVal_injective (Subtype.ext_iff.mp h)), fun t => by
        obtain ⟨c, hc⟩ := exists_codeVal_eq (c₀ := c₀) (ℓ := ℓ) (A := A)
          (lt_of_lt_of_le (Finset.mem_range.mp t.property) hn)
        exact ⟨⟨c, hc ▸ Finset.mem_range.mp t.property⟩, Subtype.ext hc⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_range]

/-- There are `n - 1` codes with a value strictly between `0` and `n`. -/
theorem card_codeVal_between [Finite A] {n : ℕ} (hn : n ≤ c₀ * Nat.card A ^ ℓ) :
    Nat.card {c : Fin c₀ × (Fin ℓ → A) // 0 < codeVal c₀ c ∧ codeVal c₀ c < n} = n - 1 := by
  classical
  have e : {c : Fin c₀ × (Fin ℓ → A) // 0 < codeVal c₀ c ∧ codeVal c₀ c < n} ≃
      Finset.Ioo 0 n :=
    Equiv.ofBijective (fun c => ⟨codeVal c₀ c.val, Finset.mem_Ioo.mpr c.property⟩)
      ⟨fun c c' h => Subtype.ext (codeVal_injective (Subtype.ext_iff.mp h)), fun t => by
        obtain ⟨c, hc⟩ := exists_codeVal_eq (c₀ := c₀) (ℓ := ℓ) (A := A)
          (lt_of_lt_of_le (Finset.mem_Ioo.mp t.property).2 hn)
        exact ⟨⟨c, hc ▸ Finset.mem_Ioo.mp t.property⟩, Subtype.ext hc⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ioo]
  omega

variable [K.Structure A] [N.Structure A] [ι.IsExpansionOn A] [Finite A]

theorem eval_rankT (f : Fin ℓ → γ) (v : γ → A) :
    (rankT ι ℓ f).eval v = orank (toLex (v ∘ f)) := by
  classical
  have hlt : ∀ q : Fin ℓ → A,
      (ι.onFormula (lexSelLtF (L := K) Sum.inr (Sum.inl ∘ f)) :
        N.Formula (γ ⊕ Fin ℓ)).Realize (Sum.elim v q) ↔ toLex q < toLex (v ∘ f) := fun q =>
    (LHom.realize_onFormula ι _).trans
      (realize_lexSelLtF (L := K) (v := Sum.elim v q) Sum.inr (Sum.inl ∘ f))
  let := Fintype.ofFinite (Fin ℓ → A)
  have hcard : (Finset.univ.filter fun q : Fin ℓ → A => toLex q < toLex (v ∘ f)).card =
      orank (toLex (v ∘ f)) := by
    rw [orank, ← Nat.card_coe_set_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (toLex.subtypeEquiv fun q => Iff.rfl)
  simp only [rankT, eval, hlt]
  rw [finsum_eq_sum_of_fintype, ← hcard, Finset.card_filter]

omit [LinearOrder A] in
theorem eval_cardPow (v : γ → A) :
    (sum ℓ (const 1) : ATerm N γ).eval v = Nat.card A ^ ℓ := by
  let := Fintype.ofFinite (Fin ℓ → A)
  simp only [eval]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]

theorem eval_codeT (i : Fin c₀) (f : Fin ℓ → γ) (v : γ → A) :
    (codeT ι ℓ i f).eval v = codeVal c₀ (i, v ∘ f) := by
  change (i : ℕ) * (sum ℓ (const 1) : ATerm N γ).eval v + (rankT ι ℓ f).eval v = _
  rw [eval_cardPow, eval_rankT]
  rfl

omit [LinearOrder A] [K.Structure A] in
theorem eval_codeSum (t : Fin c₀ → ATerm N (γ ⊕ Fin ℓ)) (v : γ → A) :
    letI := Fintype.ofFinite (Fin ℓ → A)
    (codeSum c₀ ℓ t).eval v = ∑ c : Fin c₀ × (Fin ℓ → A), (t c.1).eval (Sum.elim v c.2) := by
  let := Fintype.ofFinite (Fin ℓ → A)
  rw [codeSum, eval_listSum, List.map_map, Fintype.sum_prod_type, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, eval]
  exact finsum_eq_sum_of_fintype _

omit [LinearOrder A] [K.Structure A] in
theorem eval_codeProd (t : Fin c₀ → ATerm N (γ ⊕ Fin ℓ)) (v : γ → A) :
    letI := Fintype.ofFinite (Fin ℓ → A)
    (codeProd c₀ ℓ t).eval v = ∏ c : Fin c₀ × (Fin ℓ → A), (t c.1).eval (Sum.elim v c.2) := by
  let := Fintype.ofFinite (Fin ℓ → A)
  rw [codeProd, eval_listProd, List.map_map, Fintype.prod_prod_type, Fin.prod_univ_def]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, eval]
  exact finprod_eq_prod_of_fintype _

end Codes

/-! ### Primality -/

section Prime

variable {K : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {γ : Type} (c₀ : ℕ) {ℓ : ℕ}

/-- **`1` if the value of a code is prime, `0` otherwise**, by trial
division: the value is at least `2`, and no code with a value from `2` to
below it divides it. -/
noncomputable def primeT (i : ℕ) (f : Fin ℓ → γ) : ATerm N γ :=
  mul (ltT (const 1) (codeT ι ℓ i f))
    (zeroT (codeSum c₀ ℓ fun j =>
      mul (mul (ltT (const 1) (codeT ι ℓ j Sum.inr))
        (ltT (codeT ι ℓ j Sum.inr) (codeT ι ℓ i (Sum.inl ∘ f))))
        (zeroT (mod (codeT ι ℓ i (Sum.inl ∘ f)) (codeT ι ℓ j Sum.inr)))))

variable {c₀} {A : Type} [LinearOrder A] [K.Structure A] [N.Structure A] [ι.IsExpansionOn A]
  [Finite A]

open Classical in
theorem eval_primeT (i : Fin c₀) (f : Fin ℓ → γ) (v : γ → A) :
    (primeT ι c₀ i f).eval v = if (codeVal c₀ (i, v ∘ f)).Prime then 1 else 0 := by
  let := Fintype.ofFinite (Fin ℓ → A)
  obtain ⟨n, hn⟩ : ∃ n, n = codeVal c₀ (i, v ∘ f) := ⟨_, rfl⟩
  have hsum : (codeSum c₀ ℓ fun j =>
      mul (mul (ltT (const 1) (codeT ι ℓ j Sum.inr))
        (ltT (codeT ι ℓ j Sum.inr) (codeT ι ℓ i (Sum.inl ∘ f))))
        (zeroT (mod (codeT ι ℓ i (Sum.inl ∘ f)) (codeT ι ℓ j Sum.inr)))).eval v =
      ∑ d : Fin c₀ × (Fin ℓ → A),
        if 1 < codeVal c₀ d ∧ codeVal c₀ d < n ∧ n % codeVal c₀ d = 0 then 1 else 0 := by
    rw [eval_codeSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h₁ : (codeT ι ℓ d.1 Sum.inr : ATerm N (γ ⊕ Fin ℓ)).eval (Sum.elim v d.2) =
        codeVal c₀ d := eval_codeT ι d.1 Sum.inr _
    have h₂ : (codeT ι ℓ i (Sum.inl ∘ f) : ATerm N (γ ⊕ Fin ℓ)).eval (Sum.elim v d.2) = n :=
      (eval_codeT ι i (Sum.inl ∘ f) _).trans hn.symm
    simp only [eval, eval_ltT, eval_zeroT, h₁, h₂]
    by_cases ha : 1 < codeVal c₀ d <;> by_cases hb : codeVal c₀ d < n <;>
      by_cases hc : n % codeVal c₀ d = 0 <;> simp [ha, hb, hc]
  have hmain : (primeT ι c₀ i f).eval v = (if 1 < n then 1 else 0) *
      if (∑ d : Fin c₀ × (Fin ℓ → A),
        if 1 < codeVal c₀ d ∧ codeVal c₀ d < n ∧ n % codeVal c₀ d = 0 then 1 else 0) = 0
        then 1 else 0 := by
    rw [← hsum, primeT]
    simp only [eval, eval_ltT, eval_zeroT, eval_codeT ι i f v, ← hn]
  rw [hmain, ← hn]
  have hiff : n.Prime ↔ 1 < n ∧ (∑ d : Fin c₀ × (Fin ℓ → A),
      if 1 < codeVal c₀ d ∧ codeVal c₀ d < n ∧ n % codeVal c₀ d = 0 then 1 else 0) = 0 := by
    rw [prime_iff_forall_mod_ne_zero, Finset.sum_eq_zero_iff]
    refine and_congr Iff.rfl ⟨fun h d _ => ?_, fun h d hd hdn hmod => ?_⟩
    · rw [ite_eq_right_iff]
      rintro ⟨h1, h2, h3⟩
      exact absurd h3 (h _ h1 h2)
    · obtain ⟨c, hc⟩ := exists_codeVal_eq (c₀ := c₀) (ℓ := ℓ) (A := A)
        (lt_trans hdn (hn ▸ codeVal_lt (i, v ∘ f)))
      have := h c (Finset.mem_univ c)
      rw [ite_eq_right_iff, hc] at this
      exact absurd (this ⟨hd, hdn, hmod⟩) one_ne_zero
  by_cases hp : n.Prime
  · obtain ⟨h1, h2⟩ := hiff.mp hp
    simp [hp, h1, h2]
  · by_cases h1 : 1 < n
    · rw [ite_eq_right fun h => hp (hiff.mpr ⟨h1, h⟩), mul_zero, ite_eq_right hp]
    · simp [hp, h1]

end Prime

/-! ### Factorials, and reading a term at a shifted code -/

section Factorial

variable {K : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {γ : Type} (ℓ : ℕ)

/-- **The factorial of the value of a term**, for a value at most the number
of `ℓ`-tuples: the product of the successors of the ranks below it. -/
noncomputable def factT (t : ATerm N γ) : ATerm N γ :=
  prod ℓ (iteT (ltT (rankT ι ℓ Sum.inr) (t.relabel Sum.inl))
    (add (rankT ι ℓ Sum.inr) (const 1)) (const 1))

variable {ℓ} {A : Type} [LinearOrder A] [K.Structure A] [N.Structure A] [ι.IsExpansionOn A]
  [Finite A]

theorem eval_factT (t : ATerm N γ) (v : γ → A) (h : t.eval v ≤ Nat.card A ^ ℓ) :
    (factT ι ℓ t).eval v = (t.eval v).factorial := by
  classical
  let := Fintype.ofFinite (Fin ℓ → A)
  have hterm : ∀ q : Fin ℓ → A,
      (iteT (ltT (rankT ι ℓ Sum.inr) (t.relabel Sum.inl))
        (add (rankT ι ℓ Sum.inr) (const 1)) (const 1) : ATerm N (γ ⊕ Fin ℓ)).eval
          (Sum.elim v q) =
        if orank (toLex q) < t.eval v then orank (toLex q) + 1 else 1 := by
    intro q
    have hr : (rankT ι ℓ Sum.inr : ATerm N (γ ⊕ Fin ℓ)).eval (Sum.elim v q) =
        orank (toLex q) := eval_rankT ι Sum.inr _
    have ht : (t.relabel Sum.inl : ATerm N (γ ⊕ Fin ℓ)).eval (Sum.elim v q) = t.eval v := by
      rw [eval_relabel]
      rfl
    refine (eval_iteT (P := orank (toLex q) < t.eval v) _ _ _ _ ?_).trans ?_
    · rw [eval_ltT, hr, ht]
    · simp only [eval, hr]
  have himg : (Finset.univ : Finset (Fin ℓ → A)).image (fun q => orank (toLex q)) =
      Finset.range (Nat.card A ^ ℓ) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      have := orank_lt_card (toLex q)
      rwa [Digits.card_lex_tuple] at this
    · intro hj
      obtain ⟨x, hx⟩ := exists_orank_eq (A := Lex (Fin ℓ → A)) (m := j)
        (by rwa [Digits.card_lex_tuple])
      exact ⟨ofLex x, hx⟩
  simp only [factT, eval, hterm]
  rw [finprod_eq_prod_of_fintype,
    ← Finset.prod_image (s := Finset.univ) (g := fun q : Fin ℓ → A => orank (toLex q))
      (f := fun j => if j < t.eval v then j + 1 else 1)
      (fun q _ q' _ hqq => toLex.injective (orank_inj hqq)),
    himg, ← Finset.prod_filter]
  have hfil : (Finset.range (Nat.card A ^ ℓ)).filter (fun j => j < t.eval v) =
      Finset.range (t.eval v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hj => hj.2, fun hj => ⟨lt_of_lt_of_le hj h, hj⟩⟩
  rw [hfil, Finset.prod_range_add_one_eq_factorial]

end Factorial

section Shift

variable {K : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {c₀ ℓ : ℕ}

/-- **A family of terms read at the code whose value is `k` less** than that
of the code at hand: the sum, over the codes, of the terms at those whose
value plus `k` is the value of the code. -/
noncomputable def shiftT (k : ATerm N Empty) (i : ℕ) (t : Fin c₀ → ATerm N (Empty ⊕ Fin ℓ)) :
    ATerm N (Empty ⊕ Fin ℓ) :=
  codeSum c₀ ℓ fun j =>
    mul (eqT (add (codeT ι ℓ j Sum.inr) (k.relabel fun e => e.elim))
        (codeT ι ℓ i (Sum.inl ∘ Sum.inr)))
      ((t j).relabel (Sum.elim (fun e => e.elim) Sum.inr))

variable {A : Type} [LinearOrder A] [K.Structure A] [N.Structure A] [ι.IsExpansionOn A]
  [Finite A]

theorem eval_shiftT (k : ATerm N Empty) (t : Fin c₀ → ATerm N (Empty ⊕ Fin ℓ))
    (c d : Fin c₀ × (Fin ℓ → A))
    (h : codeVal c₀ d + k.eval (default : Empty → A) = codeVal c₀ c) :
    (shiftT ι k c.1 t).eval (Sum.elim (default : Empty → A) c.2) =
      (t d.1).eval (Sum.elim (default : Empty → A) d.2) := by
  classical
  let := Fintype.ofFinite (Fin ℓ → A)
  rw [shiftT, eval_codeSum]
  have hterm : ∀ d' : Fin c₀ × (Fin ℓ → A),
      (mul (eqT (add (codeT ι ℓ d'.1 Sum.inr) (k.relabel fun e => e.elim))
          (codeT ι ℓ c.1 (Sum.inl ∘ Sum.inr)))
        ((t d'.1).relabel (Sum.elim (fun e => e.elim) Sum.inr)) :
          ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
            (Sum.elim (Sum.elim (default : Empty → A) c.2) d'.2) =
        if codeVal c₀ d' + k.eval (default : Empty → A) = codeVal c₀ c then
          (t d'.1).eval (Sum.elim (default : Empty → A) d'.2) else 0 := by
    intro d'
    have h₁ : (codeT ι ℓ d'.1 Sum.inr : ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
        (Sum.elim (Sum.elim (default : Empty → A) c.2) d'.2) = codeVal c₀ d' :=
      eval_codeT ι d'.1 Sum.inr _
    have h₂ : (codeT ι ℓ c.1 (Sum.inl ∘ Sum.inr) : ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
        (Sum.elim (Sum.elim (default : Empty → A) c.2) d'.2) = codeVal c₀ c :=
      eval_codeT ι c.1 (Sum.inl ∘ Sum.inr) _
    have h₃ : (k.relabel fun e => e.elim : ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
        (Sum.elim (Sum.elim (default : Empty → A) c.2) d'.2) =
          k.eval (default : Empty → A) := by
      rw [eval_relabel]
      exact congrArg k.eval (funext fun e => e.elim)
    have h₄ : ((t d'.1).relabel (Sum.elim (fun e => e.elim) Sum.inr) :
        ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
          (Sum.elim (Sum.elim (default : Empty → A) c.2) d'.2) =
        (t d'.1).eval (Sum.elim (default : Empty → A) d'.2) := by
      rw [eval_relabel]
      exact congrArg (t d'.1).eval (funext fun x => by rcases x with e | s <;> [exact e.elim; rfl])
    simp only [eval, eval_eqT, h₁, h₂, h₃, h₄]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun d' _ => hterm d', Finset.sum_eq_single d]
  · rw [ite_eq_left h]
  · intro d' _ hd'
    rw [ite_eq_right fun h' => hd' (codeVal_injective (by omega))]
  · intro hd
    exact absurd (Finset.mem_univ d) hd

end Shift

/-! ### Chinese remaindering -/

section CRT

variable {K : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {c₀ ℓ : ℕ}
  (used res : Fin c₀ → ATerm N (Empty ⊕ Fin ℓ))

/-- The product of the moduli: the values of the codes that are used. -/
noncomputable def crtModT : ATerm N Empty :=
  codeProd c₀ ℓ fun i => iteT (used i) (codeT ι ℓ i Sum.inr) (const 1)

/-- The cofactor of a modulus: the product of the moduli divided by it. -/
noncomputable def crtCoT (i : Fin c₀) : ATerm N (Empty ⊕ Fin ℓ) :=
  div ((crtModT ι used).relabel Sum.inl) (codeT ι ℓ i Sum.inr)

/-- The inverse of the cofactor of a modulus, modulo it: the sum of the values
of the codes below the modulus whose product with the cofactor is `1` modulo
it. There is one such code when the modulus is prime. -/
noncomputable def crtInvT (i : Fin c₀) : ATerm N (Empty ⊕ Fin ℓ) :=
  codeSum c₀ ℓ fun j =>
    mul (mul (ltT (codeT ι ℓ j Sum.inr) (codeT ι ℓ i (Sum.inl ∘ Sum.inr)))
      (eqT (mod (mul (codeT ι ℓ j Sum.inr) ((crtCoT ι used i).relabel Sum.inl))
        (codeT ι ℓ i (Sum.inl ∘ Sum.inr))) (const 1)))
      (codeT ι ℓ j Sum.inr)

/-- **Chinese remaindering**: the number below the product of the moduli whose
residue modulo each modulus is that of the term `res`. The moduli are the
values of the codes at which `used` is `1`. -/
noncomputable def crtT : ATerm N Empty :=
  mod (codeSum c₀ ℓ fun i => mul (used i)
    (mul (mul (mod (res i) (codeT ι ℓ i Sum.inr)) (crtCoT ι used i)) (crtInvT ι used i)))
    (crtModT ι used)

variable {A : Type} [LinearOrder A] [K.Structure A] [N.Structure A] [ι.IsExpansionOn A]
  [Finite A]

/-- Summing over the codes below a number is summing over the numbers below
it. -/
private theorem sum_codeVal_lt [Fintype (Fin ℓ → A)] {n : ℕ} (hn : n ≤ c₀ * Nat.card A ^ ℓ)
    (f : ℕ → ℕ) :
    (∑ d : Fin c₀ × (Fin ℓ → A), if codeVal c₀ d < n then f (codeVal c₀ d) else 0) =
      ∑ t ∈ Finset.range n, f t := by
  classical
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun d : Fin c₀ × (Fin ℓ → A) => codeVal c₀ d < n).image
      (codeVal c₀) = Finset.range n := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro ht
      obtain ⟨d, hd⟩ := exists_codeVal_eq (c₀ := c₀) (ℓ := ℓ) (A := A) (lt_of_lt_of_le ht hn)
      exact ⟨d, hd ▸ ht, hd⟩
  rw [← himg, Finset.sum_image fun x _ y _ h => codeVal_injective h]

/-- **Chinese remaindering computes the number it is asked for**: when the
codes that are used have distinct prime values, the term `res` is congruent
to `x` modulo each of them, and `x` is below their product, the value of the
term is `x`. -/
theorem eval_crtT (U : Fin c₀ × (Fin ℓ → A) → Prop) (x : ℕ)
    (hused : ∀ c : Fin c₀ × (Fin ℓ → A),
      (used c.1).eval (Sum.elim (default : Empty → A) c.2) = 1 ∨
        (used c.1).eval (Sum.elim (default : Empty → A) c.2) = 0)
    (hU : ∀ c : Fin c₀ × (Fin ℓ → A),
      (used c.1).eval (Sum.elim (default : Empty → A) c.2) = 1 ↔ U c)
    (hprime : ∀ c, U c → (codeVal c₀ c).Prime)
    (hres : ∀ c, U c →
      (res c.1).eval (Sum.elim (default : Empty → A) c.2) ≡ x [MOD codeVal c₀ c])
    (hx : x < ∏ᶠ (c : Fin c₀ × (Fin ℓ → A)) (_ : U c), codeVal c₀ c) :
    (crtT ι used res).eval (default : Empty → A) = x := by
  classical
  let := Fintype.ofFinite (Fin ℓ → A)
  set S : Finset (Fin c₀ × (Fin ℓ → A)) := Finset.univ.filter U with hS
  set M : ℕ := ∏ c ∈ S, codeVal c₀ c with hMdef
  have hite : ∀ c : Fin c₀ × (Fin ℓ → A),
      (used c.1).eval (Sum.elim (default : Empty → A) c.2) = if U c then 1 else 0 := by
    intro c
    by_cases h : U c
    · rw [ite_eq_left h]
      exact (hU c).mpr h
    · rw [ite_eq_right h]
      exact (hused c).resolve_left fun h1 => h ((hU c).mp h1)
  have hcode : ∀ (i : Fin c₀) (p : Fin ℓ → A) (w : Empty → A),
      (codeT ι ℓ i Sum.inr : ATerm N (Empty ⊕ Fin ℓ)).eval (Sum.elim w p) =
        codeVal c₀ (i, p) := fun i p w => eval_codeT ι i Sum.inr (Sum.elim w p)
  -- the product of the moduli
  have hM : (crtModT ι used).eval (default : Empty → A) = M := by
    rw [crtModT, eval_codeProd, hMdef, hS, Finset.prod_filter]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [eval_iteT _ _ _ _ (hite c), hcode]
    rfl
  -- the cofactors
  have hCo : ∀ c : Fin c₀ × (Fin ℓ → A),
      (crtCoT ι used c.1).eval (Sum.elim (default : Empty → A) c.2) = M / codeVal c₀ c := by
    intro c
    rw [crtCoT]
    change ((crtModT ι used).relabel Sum.inl).eval (Sum.elim (default : Empty → A) c.2) /
      (codeT ι ℓ c.1 Sum.inr : ATerm N (Empty ⊕ Fin ℓ)).eval (Sum.elim default c.2) = _
    rw [eval_relabel, hcode, Subsingleton.elim (Sum.elim (default : Empty → A) c.2 ∘ Sum.inl)
      default, hM]
  -- the inverses
  have hInv : ∀ c : Fin c₀ × (Fin ℓ → A),
      (crtInvT ι used c.1).eval (Sum.elim (default : Empty → A) c.2) =
        ∑ t ∈ Finset.range (codeVal c₀ c),
          if t * (M / codeVal c₀ c) % codeVal c₀ c = 1 then t else 0 := by
    intro c
    rw [crtInvT, eval_codeSum,
      ← sum_codeVal_lt (c₀ := c₀) (ℓ := ℓ) (A := A) (codeVal_lt c).le fun t =>
        if t * (M / codeVal c₀ c) % codeVal c₀ c = 1 then t else 0]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h₁ : (codeT ι ℓ d.1 Sum.inr : ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
        (Sum.elim (Sum.elim (default : Empty → A) c.2) d.2) = codeVal c₀ d :=
      eval_codeT ι d.1 Sum.inr _
    have h₂ : (codeT ι ℓ c.1 (Sum.inl ∘ Sum.inr) : ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
        (Sum.elim (Sum.elim (default : Empty → A) c.2) d.2) = codeVal c₀ c :=
      eval_codeT ι c.1 (Sum.inl ∘ Sum.inr) _
    have h₃ : ((crtCoT ι used c.1).relabel Sum.inl : ATerm N ((Empty ⊕ Fin ℓ) ⊕ Fin ℓ)).eval
        (Sum.elim (Sum.elim (default : Empty → A) c.2) d.2) = M / codeVal c₀ c :=
      (eval_relabel _ _ _).trans (hCo c)
    simp only [eval, eval_ltT, eval_eqT, h₁, h₂, h₃]
    split_ifs <;> simp_all
  -- the sum
  have hsum : (codeSum c₀ ℓ fun i => mul (used i)
      (mul (mul (mod (res i) (codeT ι ℓ i Sum.inr)) (crtCoT ι used i))
        (crtInvT ι used i))).eval (default : Empty → A) =
      ∑ c ∈ S, (res c.1).eval (Sum.elim (default : Empty → A) c.2) % codeVal c₀ c *
        (M / codeVal c₀ c) *
        ∑ t ∈ Finset.range (codeVal c₀ c),
          if t * (M / codeVal c₀ c) % codeVal c₀ c = 1 then t else 0 := by
    rw [eval_codeSum, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [eval, hite c, hCo c, hInv c, hcode]
    split_ifs <;> simp
  have hSU : ∀ c, c ∈ S ↔ U c := fun c => by simp [hS]
  have hinj : Set.InjOn (codeVal c₀ : Fin c₀ × (Fin ℓ → A) → ℕ) S :=
    fun _ _ _ _ h => codeVal_injective h
  have hxM : x < M := by
    rwa [finprod_cond_eq_prod_of_cond_iff (t := S) _ fun {c} _ => (hSU c).symm] at hx
  rw [crtT]
  change (codeSum c₀ ℓ fun i => mul (used i)
      (mul (mul (mod (res i) (codeT ι ℓ i Sum.inr)) (crtCoT ι used i))
        (crtInvT ι used i))).eval (default : Empty → A) %
      (crtModT ι used).eval (default : Empty → A) = x
  rw [hsum, hM]
  refine crt_sum S (codeVal c₀) _ _ x (fun c hc => hprime c ((hSU c).mp hc)) hinj
    (fun c hc => hres c ((hSU c).mp hc)) (fun c hc => ?_) hxM
  exact sum_inverse_mul_modEq (hprime c ((hSU c).mp hc))
    (not_dvd_prod_div S (codeVal c₀) (fun c hc => hprime c ((hSU c).mp hc)) hinj hc)

end CRT

/-! ### The primes of an interval -/

section Interval

variable {K : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) (c₀ : ℕ) {ℓ : ℕ}

/-- **`1` at the codes whose value is a prime of the interval `(lo, hi]`**,
and `0` at the others. -/
noncomputable def primeInT (lo hi : ATerm N Empty) (i : ℕ) : ATerm N (Empty ⊕ Fin ℓ) :=
  mul (primeT ι c₀ i Sum.inr)
    (mul (ltT (lo.relabel Sum.inl) (codeT ι ℓ i Sum.inr))
      (ltT (codeT ι ℓ i Sum.inr) (add (hi.relabel Sum.inl) (const 1))))

variable {c₀} {A : Type} [LinearOrder A] [K.Structure A] [N.Structure A] [ι.IsExpansionOn A]
  [Finite A]

/-- **Chinese remaindering over the primes of an interval `(a, a²]`**: when
the term `res` is congruent to `x` modulo every prime of the interval, the
interval lies within the values of the codes, and `x` has `t` binary digits
with `2 * a + 2 * t < a ^ 2`, the value of the term is `x`. -/
theorem eval_crtT_primeInT (lo hi : ATerm N Empty) (res : Fin c₀ → ATerm N (Empty ⊕ Fin ℓ))
    {a t x : ℕ} (hlo : lo.eval (default : Empty → A) = a)
    (hhi : hi.eval (default : Empty → A) = a ^ 2) (ha : 16 ≤ a)
    (hcodes : a ^ 2 < c₀ * Nat.card A ^ ℓ) (ht : 2 * a + 2 * t < a ^ 2) (hx : x < 2 ^ t)
    (hres : ∀ c : Fin c₀ × (Fin ℓ → A), (codeVal c₀ c).Prime → a < codeVal c₀ c →
      codeVal c₀ c ≤ a ^ 2 →
      (res c.1).eval (Sum.elim (default : Empty → A) c.2) ≡ x [MOD codeVal c₀ c]) :
    (crtT ι (fun i => primeInT ι c₀ lo hi i) res).eval (default : Empty → A) = x := by
  classical
  have hev : ∀ c : Fin c₀ × (Fin ℓ → A),
      (primeInT ι c₀ lo hi c.1 : ATerm N (Empty ⊕ Fin ℓ)).eval
          (Sum.elim (default : Empty → A) c.2) =
        if (codeVal c₀ c).Prime ∧ a < codeVal c₀ c ∧ codeVal c₀ c ≤ a ^ 2 then 1 else 0 := by
    intro c
    have h₁ : (codeT ι ℓ c.1 Sum.inr : ATerm N (Empty ⊕ Fin ℓ)).eval
        (Sum.elim (default : Empty → A) c.2) = codeVal c₀ c := eval_codeT ι c.1 Sum.inr _
    have h₂ : (primeT ι c₀ c.1 Sum.inr : ATerm N (Empty ⊕ Fin ℓ)).eval
        (Sum.elim (default : Empty → A) c.2) = if (codeVal c₀ c).Prime then 1 else 0 :=
      eval_primeT ι c.1 Sum.inr _
    have h₃ : ∀ s : ATerm N Empty, (s.relabel Sum.inl : ATerm N (Empty ⊕ Fin ℓ)).eval
        (Sum.elim (default : Empty → A) c.2) = s.eval (default : Empty → A) := fun s => by
      rw [eval_relabel]
      exact congrArg s.eval (funext fun e => e.elim)
    simp only [primeInT, eval, eval_ltT, h₁, h₂, h₃, hlo, hhi, Nat.lt_succ_iff]
    by_cases h1 : (codeVal c₀ c).Prime <;> by_cases h2 : a < codeVal c₀ c <;>
      by_cases h3 : codeVal c₀ c ≤ a ^ 2 <;> simp [h1, h2, h3]
  refine eval_crtT ι (fun i => primeInT ι c₀ lo hi i) res
    (fun c => (codeVal c₀ c).Prime ∧ a < codeVal c₀ c ∧ codeVal c₀ c ≤ a ^ 2) x
    (fun c => ?_) (fun c => ?_) (fun c hc => hc.1) (fun c hc => hres c hc.1 hc.2.1 hc.2.2) ?_
  · rw [hev c]
    split_ifs <;> simp
  · rw [hev c]
    split_ifs with h <;> simp [h]
  · refine lt_of_lt_of_le (lt_trans hx (two_pow_lt_prod_primes ha ht)) (le_of_eq ?_)
    have himg : (codeVal c₀ : Fin c₀ × (Fin ℓ → A) → ℕ) ''
        {c | (codeVal c₀ c).Prime ∧ a < codeVal c₀ c ∧ codeVal c₀ c ≤ a ^ 2} =
        ↑((Finset.Ioc a (a ^ 2)).filter Nat.Prime) := by
      ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨c, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨⟨h2, h3⟩, h1⟩
      · rintro ⟨⟨h2, h3⟩, h1⟩
        obtain ⟨c, hc⟩ := exists_codeVal_eq (c₀ := c₀) (ℓ := ℓ) (A := A)
          (lt_of_le_of_lt h3 hcodes)
        exact ⟨c, hc ▸ ⟨h1, h2, h3⟩, hc⟩
    rw [← finprod_mem_coe_finset, ← himg,
      finprod_mem_image fun _ _ _ _ h => codeVal_injective h]
    rfl

end Interval

end ATerm

end DescriptiveComplexity
