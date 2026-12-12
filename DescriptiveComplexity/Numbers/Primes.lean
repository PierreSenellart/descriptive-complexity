/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Primes: enough of them, and Chinese remaindering

Pure number theory, stated on `ℕ` with no reference to structures, for
constructions that compute with a number through its residues modulo small
primes:

* `DescriptiveComplexity.two_pow_lt_prod_primes`: the primes of the interval
  `(a, a²]` multiply to more than `2 ^ t` as soon as `2 * a + 2 * t < a ^ 2`,
  so a number of `t` bits is determined by its residues modulo these primes.
  It is a consequence of Chebyshev's lower bound on the least common multiple
  of `1, …, n`;
* `DescriptiveComplexity.crt_sum`: Chinese remaindering by the explicit
  formula, a number below the product of distinct primes being recovered from
  its residues as a sum of one term per prime;
* `DescriptiveComplexity.not_dvd_prod_div` and
  `DescriptiveComplexity.sum_inverse_mul_modEq`: the cofactor of a prime in
  such a product is invertible modulo that prime, and the inverse is found by
  a search bounded by the prime, written as a sum;
* `DescriptiveComplexity.prime_iff_forall_mod_ne_zero`: primality by trial
  division.
-/

@[expose] public section

namespace DescriptiveComplexity

open Finset

/-! ### The product of the primes in `(a, a²]` -/

/-- From `16` on, a fourth power is at most the power of two. -/
theorem pow_four_le_two_pow {a : ℕ} (ha : 16 ≤ a) : a ^ 4 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have h3 : 16 * a ^ 3 ≤ a ^ 4 := by
      calc 16 * a ^ 3 ≤ a * a ^ 3 := Nat.mul_le_mul_right _ ha
        _ = a ^ 4 := by ring
    have h2 : 16 * a ^ 2 ≤ a ^ 3 := by
      calc 16 * a ^ 2 ≤ a * a ^ 2 := Nat.mul_le_mul_right _ ha
        _ = a ^ 3 := by ring
    have h1 : 16 * a ≤ a ^ 2 := by
      calc 16 * a ≤ a * a := Nat.mul_le_mul_right _ ha
        _ = a ^ 2 := by ring
    calc (a + 1) ^ 4 = a ^ 4 + (4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1) := by ring
      _ ≤ a ^ 4 + a ^ 4 := by lia
      _ ≤ 2 ^ a + 2 ^ a := Nat.add_le_add ih ih
      _ = 2 ^ (a + 1) := by ring

/-- The least common multiple of `1, …, a²` is at most `(a²) ^ a` times the
product of the primes in `(a, a²]`: a prime above `a` occurs in it with
exponent one, and each of the at most `a` primes up to `a` contributes a
power that is at most `a²`. -/
theorem lcmUpto_sq_le (a : ℕ) :
    Nat.lcmUpto (a ^ 2) ≤
      (a ^ 2) ^ a * ∏ p ∈ (Ioc a (a ^ 2)).filter Nat.Prime, p := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.lcmUpto]
  rw [Nat.lcmUpto_eq_prod_pow_log,
    ← prod_filter_mul_prod_filter_not (Nat.primesLE (a ^ 2)) (· ≤ a)]
  refine Nat.mul_le_mul ?_ (le_of_eq ?_)
  · calc ∏ p ∈ (Nat.primesLE (a ^ 2)).filter (· ≤ a), p ^ p.log (a ^ 2)
        ≤ (a ^ 2) ^ #((Nat.primesLE (a ^ 2)).filter (· ≤ a)) :=
          prod_le_pow_card _ _ _ fun p _ => Nat.pow_log_le_self p (by positivity)
      _ ≤ (a ^ 2) ^ a := by
          refine Nat.pow_le_pow_right (by positivity) ?_
          calc #((Nat.primesLE (a ^ 2)).filter (· ≤ a)) ≤ #(Icc 1 a) := by
                refine card_le_card fun p hp => ?_
                rw [mem_filter, Nat.mem_primesLE] at hp
                exact mem_Icc.mpr ⟨hp.1.2.one_le, hp.2⟩
            _ = a := by simp
  · have hset : (Nat.primesLE (a ^ 2)).filter (fun p => ¬ p ≤ a) =
        (Ioc a (a ^ 2)).filter Nat.Prime := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE, mem_Ioc, not_le]
      tauto
    rw [hset]
    refine prod_congr rfl fun p hp => ?_
    rw [mem_filter, mem_Ioc] at hp
    have hlog : p.log (a ^ 2) = 1 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by simpa using hp.1.2)
        (Nat.pow_lt_pow_left hp.1.1 (by norm_num))
    rw [hlog, pow_one]

/-- **Enough primes.** The primes of the interval `(a, a²]` multiply to more
than `2 ^ t` as soon as `2 * a + 2 * t < a ^ 2`. -/
theorem two_pow_lt_prod_primes {a t : ℕ} (ha : 16 ≤ a) (h : 2 * a + 2 * t < a ^ 2) :
    2 ^ t < ∏ p ∈ (Ioc a (a ^ 2)).filter Nat.Prime, p := by
  by_contra hcon
  rw [not_lt] at hcon
  set P := ∏ p ∈ (Ioc a (a ^ 2)).filter Nat.Prime, p with hP
  have h4 : a ^ 4 ≤ 2 ^ a := pow_four_le_two_pow ha
  have hsq : a ^ 2 + 1 ≤ 2 ^ a := by
    have h1 : 16 * a ≤ a ^ 2 := by
      calc 16 * a ≤ a * a := Nat.mul_le_mul_right _ ha
        _ = a ^ 2 := by ring
    have h2 : 16 * a ^ 2 ≤ a ^ 4 := by
      calc 16 * a ^ 2 ≤ a ^ 2 * a ^ 2 := Nat.mul_le_mul_right _ (by lia)
        _ = a ^ 4 := by ring
    lia
  have hA : ((a ^ 2) ^ a) ^ 2 ≤ 2 ^ (a ^ 2) := by
    calc ((a ^ 2) ^ a) ^ 2 = (a ^ 4) ^ a := by ring
      _ ≤ (2 ^ a) ^ a := Nat.pow_le_pow_left h4 a
      _ = 2 ^ (a ^ 2) := by ring
  have hmain : 2 ^ (a ^ 2) ≤ (a ^ 2 + 1) * ((a ^ 2) ^ a * P) :=
    (Chebyshev.two_pow_le_mul_lcmUpto (a ^ 2)).trans
      (Nat.mul_le_mul_left _ (lcmUpto_sq_le a))
  have hkey : 2 ^ (a ^ 2) * 2 ^ (a ^ 2) ≤ 2 ^ (a ^ 2) * 2 ^ (2 * a + 2 * t) := by
    calc 2 ^ (a ^ 2) * 2 ^ (a ^ 2) = (2 ^ (a ^ 2)) ^ 2 := by ring
      _ ≤ ((a ^ 2 + 1) * ((a ^ 2) ^ a * P)) ^ 2 := Nat.pow_le_pow_left hmain 2
      _ = ((a ^ 2) ^ a) ^ 2 * ((a ^ 2 + 1) ^ 2 * P ^ 2) := by ring
      _ ≤ 2 ^ (a ^ 2) * ((2 ^ a) ^ 2 * (2 ^ t) ^ 2) :=
        Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hsq 2)
          (Nat.pow_le_pow_left hcon 2))
      _ = 2 ^ (a ^ 2) * 2 ^ (2 * a + 2 * t) := by ring
  have hle : 2 ^ (a ^ 2) ≤ 2 ^ (2 * a + 2 * t) :=
    Nat.le_of_mul_le_mul_left hkey (by positivity)
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  lia

/-! ### Chinese remaindering -/

/-- Dividing a product of positive numbers by one of its factors leaves the
product of the others. -/
theorem prod_div_eq_prod_erase {I : Type*} [DecidableEq I] (S : Finset I) (v : I → ℕ)
    {i : I} (hi : i ∈ S) (hpos : 0 < v i) :
    (∏ j ∈ S, v j) / v i = ∏ j ∈ S.erase i, v j := by
  rw [← mul_prod_erase S v hi, Nat.mul_div_cancel_left _ hpos]

/-- The cofactor of a prime in a product of distinct primes is not divisible
by that prime. -/
theorem not_dvd_prod_div {I : Type*} (S : Finset I) (v : I → ℕ)
    (hv : ∀ i ∈ S, (v i).Prime) (hinj : Set.InjOn v S) {i : I} (hi : i ∈ S) :
    ¬ v i ∣ (∏ j ∈ S, v j) / v i := by
  classical
  rw [prod_div_eq_prod_erase S v hi (hv i hi).pos]
  intro hdvd
  obtain ⟨j, hj, hij⟩ := (hv i hi).prime.exists_mem_finset_dvd hdvd
  rw [mem_erase] at hj
  exact hj.1 (hinj hj.2 hi ((Nat.prime_dvd_prime_iff_eq (hv i hi) (hv j hj.2)).mp hij).symm)

/-- Two numbers congruent modulo each of finitely many pairwise coprime
moduli are congruent modulo their product. -/
theorem modEq_prod_of_forall {I : Type*} (S : Finset I) (v : I → ℕ) {y x : ℕ}
    (hco : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (v i).Coprime (v j))
    (h : ∀ i ∈ S, y ≡ x [MOD v i]) : y ≡ x [MOD ∏ j ∈ S, v j] := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Nat.modEq_one
  | insert i S hi ih =>
    rw [prod_insert hi]
    refine (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp
      ⟨h i (mem_insert_self i S), ih (fun j hj k hk => hco j (mem_insert_of_mem hj) k
        (mem_insert_of_mem hk)) fun j hj => h j (mem_insert_of_mem hj)⟩
    refine Nat.Coprime.prod_right fun j hj => ?_
    exact hco i (mem_insert_self i S) j (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)

/-- **Chinese remaindering by the explicit formula.** A number `x` below a
product of distinct primes is the sum, reduced modulo the product, of one term
per prime: the residue of `x`, times the cofactor of the prime, times an
inverse of that cofactor modulo the prime. -/
theorem crt_sum {I : Type*} (S : Finset I) (v r inv : I → ℕ) (x : ℕ)
    (hv : ∀ i ∈ S, (v i).Prime) (hinj : Set.InjOn v S)
    (hr : ∀ i ∈ S, r i ≡ x [MOD v i])
    (hinv : ∀ i ∈ S, inv i * ((∏ j ∈ S, v j) / v i) ≡ 1 [MOD v i])
    (hx : x < ∏ j ∈ S, v j) :
    (∑ i ∈ S, r i % v i * ((∏ j ∈ S, v j) / v i) * inv i) % (∏ j ∈ S, v j) = x := by
  classical
  have hmod : (∑ i ∈ S, r i % v i * ((∏ j ∈ S, v j) / v i) * inv i) ≡ x
      [MOD ∏ j ∈ S, v j] := by
    refine modEq_prod_of_forall S v (fun i hi j hj hij =>
      (Nat.coprime_primes (hv i hi) (hv j hj)).mpr fun e => hij (hinj hi hj e)) fun i hi => ?_
    rw [← add_sum_erase S _ hi]
    have hrest : (∑ j ∈ S.erase i, r j % v j * ((∏ k ∈ S, v k) / v j) * inv j) ≡ 0
        [MOD v i] := by
      refine (Nat.modEq_zero_iff_dvd).mpr (dvd_sum fun j hj => ?_)
      rw [mem_erase] at hj
      rw [prod_div_eq_prod_erase S v hj.2 (hv j hj.2).pos]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (dvd_prod_of_mem v (mem_erase.mpr ⟨fun e => hj.1 e.symm, hi⟩)) _) _
    have hterm : r i % v i * ((∏ j ∈ S, v j) / v i) * inv i ≡ x [MOD v i] := by
      have h1 : r i % v i ≡ x [MOD v i] := (Nat.mod_modEq _ _).trans (hr i hi)
      have h2 := h1.mul (hinv i hi)
      rw [mul_one] at h2
      rw [mul_assoc, mul_comm ((∏ j ∈ S, v j) / v i)]
      exact h2
    simpa using hterm.add hrest
  rw [hmod, Nat.mod_eq_of_lt hx]

/-! ### An inverse by bounded search -/

/-- An inverse of `a` modulo a prime `p` not dividing it, as a sum over the
candidates below `p`: exactly one of them is an inverse, so the sum is that
one. -/
theorem sum_inverse_mul_modEq {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    (∑ t ∈ range p, if t * a % p = 1 then t else 0) * a ≡ 1 [MOD p] := by
  have hco : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha).symm
  obtain ⟨m, hm, hma⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hp.one_lt
  rw [mul_comm] at hma
  have hsum : (∑ t ∈ range p, if t * a % p = 1 then t else 0) = m := by
    rw [sum_eq_single_of_mem m (mem_range.mpr hm)]
    · simp [hma]
    · intro t ht hne
      rw [ite_eq_right_iff]
      intro hta
      have hmod : t * a ≡ m * a [MOD p] := hta.trans hma.symm
      have := Nat.ModEq.cancel_right_of_coprime hco.symm hmod
      exact absurd (Nat.ModEq.eq_of_lt_of_lt this (mem_range.mp ht) hm) hne
  rw [hsum]
  change m * a % p = 1 % p
  rw [hma, Nat.mod_eq_of_lt hp.one_lt]

/-! ### Primality by trial division -/

/-- **Trial division.** A number is prime exactly when it is at least `2` and
no number from `2` up to it, excluded, divides it. -/
theorem prime_iff_forall_mod_ne_zero {n : ℕ} :
    n.Prime ↔ 2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → n % d ≠ 0 := by
  rw [Nat.prime_def_lt']
  simp only [Nat.dvd_iff_mod_eq_zero, ne_eq]

end DescriptiveComplexity
