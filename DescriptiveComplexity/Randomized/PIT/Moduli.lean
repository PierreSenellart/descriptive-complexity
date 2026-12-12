/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Random moduli: few of them divide a nonzero number

Testing whether an integer `y`, too large to be written down, is zero, by
reducing it modulo a random number `m` below `2 ^ c`: a zero is zero modulo
everything, and a nonzero `y` is nonzero modulo every prime that does not
divide it. Two counts make this a test:

* at most `log₂ |y|` primes divide `y`
  (`DescriptiveComplexity.Pit.card_primes_dvd_le`), their product dividing it;
* there are many primes below `2 ^ c`:
  `2 ^ c ≤ c · π(2 ^ c) + c + 1`
  (`DescriptiveComplexity.Pit.two_pow_le_primeCounting`), from Chebyshev's
  bound `2 ^ N ≤ (N + 1) · lcm(1, …, N)` and `lcm(1, …, N) ≤ N ^ π(N)`.

No primality test is involved: the moduli are arbitrary numbers, and the primes
are only what the count is about. Repeating with `r` independent moduli makes a
failure rare (`DescriptiveComplexity.Pit.pow_mul_le_pow`): if `B` moduli out of
`T` are bad and `g = T - B` good, then `B ^ r · (T + r · g) ≤ T ^ (r + 1)`.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Pit

open Finset Nat
open scoped Nat.Prime

/-- **At most `log₂ |y|` primes divide a nonzero integer**: their product
divides it, and each is at least two. -/
theorem card_primes_dvd_le (N : ℕ) {y : ℕ} (hy : y ≠ 0) :
    #{p ∈ primesLE N | p ∣ y} ≤ Nat.log 2 y := by
  set s := {p ∈ primesLE N | p ∣ y}
  have hprime : ∀ p ∈ s, p.Prime := fun p hp => prime_of_mem_primesLE (mem_filter.mp hp).1
  have hdvd : ∏ p ∈ s, p ∣ y :=
    Finset.prod_primes_dvd y (fun p hp => (hprime p hp).prime) fun p hp => (mem_filter.mp hp).2
  have hle : 2 ^ #s ≤ y := by
    calc 2 ^ #s = ∏ _p ∈ s, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ s, p := prod_le_prod fun p hp => (hprime p hp).two_le
      _ ≤ y := Nat.le_of_dvd (Nat.pos_of_ne_zero hy) hdvd
  exact Nat.le_log_of_pow_le one_lt_two hle

/-- The least common multiple of `1, …, N` is at most `N ^ π(N)`. -/
theorem lcmUpto_le_pow_primeCounting (N : ℕ) : Nat.lcmUpto N ≤ N ^ π N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.lcmUpto]
  rw [Nat.lcmUpto_eq_prod_pow_log, ← primesLE_card_eq_primeCounting, ← prod_const]
  exact prod_le_prod fun p _ => pow_log_le_self p hN.ne'

/-- **Many primes below a power of two**: `2 ^ c ≤ c · π(2 ^ c) + c + 1`. -/
theorem two_pow_le_primeCounting (c : ℕ) : 2 ^ c ≤ c * π (2 ^ c) + c + 1 := by
  have h1 := Chebyshev.two_pow_le_mul_lcmUpto (2 ^ c)
  have h2 := lcmUpto_le_pow_primeCounting (2 ^ c)
  have h3 : 2 ^ c + 1 ≤ 2 ^ (c + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := c); omega
  have h4 : 2 ^ 2 ^ c ≤ 2 ^ (c * π (2 ^ c) + c + 1) := by
    calc 2 ^ 2 ^ c ≤ (2 ^ c + 1) * Nat.lcmUpto (2 ^ c) := h1
      _ ≤ 2 ^ (c + 1) * (2 ^ c) ^ π (2 ^ c) := Nat.mul_le_mul h3 h2
      _ = 2 ^ (c * π (2 ^ c) + c + 1) := by rw [← pow_mul, ← pow_add]; ring_nf
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp h4

/-- **Moduli that do not divide a nonzero number**: among `1, …, 2 ^ c`, at
least `π(2 ^ c) - log₂ y` do not divide `y`. -/
theorem primeCounting_sub_le_card_not_dvd (c : ℕ) {y : ℕ} (hy : y ≠ 0) :
    π (2 ^ c) - Nat.log 2 y ≤ #{u ∈ range (2 ^ c) | ¬ (u + 1) ∣ y} := by
  have hsplit := card_filter_add_card_filter_not (s := primesLE (2 ^ c)) (· ∣ y)
  rw [primesLE_card_eq_primeCounting] at hsplit
  have hdvd := card_primes_dvd_le (2 ^ c) hy
  have hsub : #{p ∈ primesLE (2 ^ c) | ¬ p ∣ y} ≤ #{u ∈ range (2 ^ c) | ¬ (u + 1) ∣ y} := by
    refine card_le_card_of_injOn (fun p => p - 1) (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨hp, hnd⟩ := mem_filter.mp (mem_coe.mp hp)
      have h1 := one_lt_of_mem_primesLE hp
      have h2 := le_of_mem_primesLE hp
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (show p - 1 < 2 ^ c by omega), ?_⟩)
      change ¬ (p - 1 + 1) ∣ y
      rwa [Nat.sub_add_cancel h1.le]
    · have h1 := one_lt_of_mem_primesLE (mem_filter.mp (mem_coe.mp hp)).1
      have h2 := one_lt_of_mem_primesLE (mem_filter.mp (mem_coe.mp hq)).1
      simp only at h
      omega
  omega

/-- **Repetition**: if `B` out of `T` outcomes are bad, and `g` good, then the
`r`-fold repetition has `B ^ r` bad outcomes, with
`B ^ r · (T + r · g) ≤ T ^ (r + 1)`, i.e., a failure probability at most
`1 / (1 + r · g / T)`. -/
theorem pow_mul_le_pow {B g T : ℕ} (h : B + g = T) (r : ℕ) :
    B ^ r * (T + r * g) ≤ T ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have key : B * (T + (r + 1) * g) ≤ T * (T + r * g) := by
      subst h
      exact Nat.le.intro (k := g * g + r * g * g) (by ring)
    calc B ^ (r + 1) * (T + (r + 1) * g) = B ^ r * (B * (T + (r + 1) * g)) := by ring
      _ ≤ B ^ r * (T * (T + r * g)) := Nat.mul_le_mul_left _ key
      _ = T * (B ^ r * (T + r * g)) := by ring
      _ ≤ T * T ^ (r + 1) := Nat.mul_le_mul_left _ ih
      _ = T ^ (r + 1 + 1) := by ring

end Pit

end DescriptiveComplexity
