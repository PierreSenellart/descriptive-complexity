/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.NumberTheory.Dioph
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Binomial coefficients, factorials and a product are Diophantine

Three functions the elimination of a bounded universal quantifier
(`DescriptiveComplexity.Diophantine.BoundedForall`) is written with, each
obtained from Mathlib's `Dioph.pow_dioph` – Matiyasevich's theorem that
exponentiation is Diophantine – by the classical identities of
[Davis 1973][davis1973hilbert]:

* `DescriptiveComplexity.choose_dioph` – the binomial coefficient is a digit:
  `n.choose k = (u + 1) ^ n / u ^ k % u` as soon as `2 ^ n < u`;
* `DescriptiveComplexity.factorial_dioph` – the factorial is a quotient:
  `n ! = r ^ n / r.choose n` for `r` large enough;
* `DescriptiveComplexity.prodMod_dioph` – the product
  `∏ k < y, (1 + (k + 1) * t)` of an arithmetic progression is a residue of
  `t ^ y * y ! * (q + y).choose y`, where `q` inverts `t` modulo a number
  exceeding the product.
-/

@[expose] public section

namespace DescriptiveComplexity

open Nat Finset Dioph

open scoped Dioph

/-! ### Transport along pointwise equality -/

/-- A function pointwise equal to a Diophantine one is Diophantine. -/
theorem diophFn_congr {α : Type} {f g : (α → ℕ) → ℕ} (h : DiophFn f) (e : ∀ v, f v = g v) :
    DiophFn g :=
  Dioph.ext h fun v => by
    change f (v ∘ some) = v none ↔ g (v ∘ some) = v none
    rw [e]

/-! ### The binomial coefficient -/

/-- The `k`-th digit of a number written with digits `f i < u` in base `u`. -/
private theorem digit_sum {u : ℕ} (hu : 0 < u) : ∀ (k N : ℕ) (f : ℕ → ℕ), (∀ i, f i < u) →
    (∑ i ∈ range N, f i * u ^ i) / u ^ k % u = if k < N then f k else 0 := by
  have hshift : ∀ (N : ℕ) (f : ℕ → ℕ), ∑ i ∈ range N, f (i + 1) * u ^ (i + 1) =
      u * ∑ i ∈ range N, f (i + 1) * u ^ i := by
    intro N f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  intro k
  induction k with
  | zero =>
    intro N f hf
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', hshift]
      simp only [pow_zero, Nat.div_one, mul_one, Nat.zero_lt_succ, ite_true]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hf 0)]
  | succ k ih =>
    intro N f hf
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', hshift, pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, mul_one,
        Nat.mul_add_div hu, Nat.div_eq_of_lt (hf 0), add_zero,
        ih N (fun i => f (i + 1)) (fun i => hf _)]
      simp

/-- **The binomial coefficient is a digit** of `(u + 1) ^ n` in base `u`, for
`u` beyond `2 ^ n`. -/
theorem choose_eq_div_mod {n u : ℕ} (hu : 2 ^ n < u) (k : ℕ) :
    n.choose k = (u + 1) ^ n / u ^ k % u := by
  have hpos : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hu
  have hsum : (u + 1) ^ n = ∑ i ∈ range (n + 1), n.choose i * u ^ i := by
    rw [add_pow]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [hsum, digit_sum hpos k (n + 1) _ fun i => lt_of_le_of_lt (Nat.choose_le_two_pow n i) hu]
  split_ifs with h
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega)

/-- **The binomial coefficient is Diophantine.** -/
theorem choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => (f v).choose (g v) := by
  have du : DiophFn fun v => 2 ^ f v + 1 := pow_dioph (D.2) df D+ D.1
  have h : DiophFn fun v =>
      (2 ^ f v + 1 + 1) ^ f v / (2 ^ f v + 1) ^ g v % (2 ^ f v + 1) :=
    mod_dioph (div_dioph (pow_dioph (du D+ D.1) df) (pow_dioph du dg)) du
  exact diophFn_congr h fun v => (choose_eq_div_mod (Nat.lt_succ_self _) _).symm

/-! ### The factorial -/

private theorem add_pow_le (a b : ℕ) : ∀ n, (a + b) ^ n ≤ a ^ n + n * b * (a + b) ^ (n - 1)
  | 0 => by simp
  | n + 1 => by
    have ih := add_pow_le a b n
    have h1 : a ^ n ≤ (a + b) ^ n := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    have h2 : n * b * (a + b) ^ (n - 1) * (a + b) ≤ n * b * (a + b) ^ n := by
      rcases n with _ | m
      · simp
      · simp [pow_succ, mul_assoc]
    calc (a + b) ^ (n + 1) = (a + b) ^ n * (a + b) := pow_succ _ _
      _ ≤ (a ^ n + n * b * (a + b) ^ (n - 1)) * (a + b) := Nat.mul_le_mul_right _ ih
      _ = a ^ n * a + a ^ n * b + n * b * (a + b) ^ (n - 1) * (a + b) := by ring
      _ ≤ a ^ n * a + (a + b) ^ n * b + n * b * (a + b) ^ n :=
          Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ h1)) h2
      _ = a ^ (n + 1) + (n + 1) * b * (a + b) ^ (n + 1 - 1) := by
          rw [Nat.add_sub_cancel]; ring

/-- **The factorial is a quotient** of a power by a binomial coefficient. -/
theorem factorial_eq_div (n : ℕ) :
    n ! = (n + (n + 1) ^ (2 * n + 2)) ^ n / (n + (n + 1) ^ (2 * n + 2)).choose n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  generalize hB : (n + 1) ^ (2 * n + 2) = B
  have hF : (n + B).descFactorial n = n ! * (n + B).choose n :=
    Nat.descFactorial_eq_factorial_mul_choose _ n
  have h1 : (B + 1) ^ n ≤ (n + B).descFactorial n := by
    have := Nat.pow_sub_le_descFactorial (n + B) n
    rwa [show n + B + 1 - n = B + 1 by omega] at this
  symm
  apply Nat.div_eq_of_lt_le
  · rw [← hF]; exact Nat.descFactorial_le_pow _ n
  · have hfac : 0 < n ! := Nat.factorial_pos n
    apply Nat.lt_of_mul_lt_mul_left (a := n !)
    have h2 : (n + B) ^ n ≤ (B + 1) ^ n + n * n * (B + 1 + n) ^ (n - 1) :=
      (Nat.pow_le_pow_left (by omega) n).trans (add_pow_le (B + 1) n n)
    have h3 : (B + 1 + n) ^ (n - 1) ≤ (n + 1) ^ (n - 1) * (B + 1) ^ (n - 1) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h4 : n ! * (n * n * (n + 1) ^ (n - 1)) < B + 1 := by
      have e1 : n ! ≤ (n + 1) ^ n :=
        (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n)
      have e2 : n * n ≤ (n + 1) ^ 2 := by nlinarith
      calc n ! * (n * n * (n + 1) ^ (n - 1))
          ≤ (n + 1) ^ n * ((n + 1) ^ 2 * (n + 1) ^ (n - 1)) :=
            Nat.mul_le_mul e1 (Nat.mul_le_mul_right _ e2)
        _ = (n + 1) ^ (n + (2 + (n - 1))) := by rw [← pow_add, ← pow_add]
        _ ≤ (n + 1) ^ (2 * n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = B := hB
        _ < B + 1 := Nat.lt_succ_self _
    have h5 : (B + 1) ^ n = (B + 1) * (B + 1) ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 0 < (B + 1) ^ (n - 1) := pow_pos (Nat.succ_pos _) _
    calc n ! * (n + B) ^ n
        ≤ n ! * ((B + 1) ^ n + n * n * ((n + 1) ^ (n - 1) * (B + 1) ^ (n - 1))) :=
          Nat.mul_le_mul_left _ (h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _))
      _ = n ! * (B + 1) ^ n + n ! * (n * n * (n + 1) ^ (n - 1)) * (B + 1) ^ (n - 1) := by ring
      _ < n ! * (B + 1) ^ n + (B + 1) * (B + 1) ^ (n - 1) :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h4 hpos) _
      _ = n ! * (B + 1) ^ n + (B + 1) ^ n := by rw [← h5]
      _ ≤ n ! * (n + B).descFactorial n + (n + B).descFactorial n :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) h1
      _ = n ! * ((n ! + 1) * (n + B).choose n) := by rw [hF]; ring

/-- **The factorial is Diophantine.** -/
theorem factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v)! := by
  have dr : DiophFn fun v => f v + (f v + 1) ^ (2 * f v + 2) :=
    df D+ pow_dioph (df D+ D.1) (D.2 D* df D+ D.2)
  have h : DiophFn fun v => (f v + (f v + 1) ^ (2 * f v + 2)) ^ f v /
      (f v + (f v + 1) ^ (2 * f v + 2)).choose (f v) :=
    div_dioph (pow_dioph dr df) (choose_dioph dr df)
  exact diophFn_congr h fun v => (factorial_eq_div _).symm

/-! ### The product of an arithmetic progression -/

/-- The product `∏ k < y, (1 + (k + 1) * t)`: the moduli of the Chinese
remainder coding. -/
def prodSeq (y t : ℕ) : ℕ := ∏ k ∈ range y, (1 + (k + 1) * t)

/-- The expression `DescriptiveComplexity.prodSeq` is computed by, for a
positive `t`: a residue of `t ^ y * y ! * (q + y).choose y`. -/
def prodMod (y t : ℕ) : ℕ :=
  t ^ y * (y ! * (t * (1 + t * y) ^ y + 1 - (1 + t * y) ^ y + y).choose y) %
    (t * (1 + t * y) ^ y + 1)

/-- **The product of the progression is a residue.** With
`M = t * (1 + t * y) ^ y + 1`, which exceeds the product, and
`q = M - (1 + t * y) ^ y`, which inverts `t` modulo `M`, the product is
congruent to `∏ k < y, t * (q + 1 + k) = t ^ y * y ! * (q + y).choose y`. -/
theorem prodMod_eq {t : ℕ} (ht : 0 < t) (y : ℕ) : prodMod y t = prodSeq y t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  unfold prodMod prodSeq
  generalize hE : (1 + (s + 1) * y) ^ y = E
  have hq : (s + 1) * E + 1 - E = s * E + 1 := by
    have : (s + 1) * E + 1 = s * E + 1 + E := by ring
    omega
  have hasc : y ! * (s * E + 1 + y).choose y = ∏ i ∈ range y, (s * E + 1 + 1 + i) := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  have hmul : (s + 1) ^ y * ∏ i ∈ range y, (s * E + 1 + 1 + i) =
      ∏ i ∈ range y, ((s + 1) * (s * E + 1 + 1 + i)) := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  have hfac : ∀ i, (s + 1) * (s * E + 1 + 1 + i) % ((s + 1) * E + 1) =
      (1 + (i + 1) * (s + 1)) % ((s + 1) * E + 1) := by
    intro i
    have : (s + 1) * (s * E + 1 + 1 + i) =
        ((s + 1) * E + 1) * s + (1 + (i + 1) * (s + 1)) := by ring
    rw [this, Nat.mul_add_mod]
  rw [hq, hasc, hmul, Finset.prod_nat_mod, Finset.prod_congr rfl fun i _ => hfac i,
    ← Finset.prod_nat_mod, Nat.mod_eq_of_lt]
  have hle : ∏ k ∈ range y, (1 + (k + 1) * (s + 1)) ≤ (1 + (s + 1) * y) ^ (range y).card :=
    Finset.prod_le_pow_card _ _ _ fun k hk => by
      have : k + 1 ≤ y := Finset.mem_range.mp hk
      nlinarith
  rw [Finset.card_range, hE] at hle
  have : E ≤ (s + 1) * E := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- **The product of the progression is Diophantine**, in the form of the
expression computing it. -/
theorem prodMod_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => prodMod (f v) (g v) := by
  have dE : DiophFn fun v => (1 + g v * f v) ^ f v := pow_dioph (D.1 D+ dg D* df) df
  have dM : DiophFn fun v => g v * (1 + g v * f v) ^ f v + 1 := dg D* dE D+ D.1
  exact mod_dioph
    (pow_dioph dg df D* (factorial_dioph df D* choose_dioph (dM D- dE D+ df) df)) dM

end DescriptiveComplexity
