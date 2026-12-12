/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.GaussJordan
public import DescriptiveComplexity.Numbers.Primes
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Algebra.BigOperators.Associated

/-!
# Solving a system of natural numbers modulo primes

The arithmetic behind the solver of linear systems
(`DescriptiveComplexity.Counting.Solve`). A system `A · X = y` of natural
numbers, with `A` nonsingular over the integers, is solved modulo many primes
`p` by Gauss–Jordan elimination over `ZMod p`, and `X` is recovered by Chinese
remaindering:

* modulo a prime that does not divide `det A`, every pivot is found and the
  right-hand side at the end is `X` modulo `p`
  (`DescriptiveComplexity.GaussJordan.run_mod_eq`); modulo one that divides
  it, a pivot is missing (`DescriptiveComplexity.GaussJordan.run_mod_eq_none`),
  so that the bad primes are detected;
* the primes of an interval `(a, a²]` that do not divide `det A` have a product
  above `2 ^ t` as soon as `det A` has at most `d` binary digits and
  `2 * a + 2 * (t + d) < a ^ 2`
  (`DescriptiveComplexity.GaussJordan.two_pow_lt_prod_good`), and
  `|det A| ≤ N! * B ^ N` when the entries are at most `B`
  (`DescriptiveComplexity.GaussJordan.natAbs_det_le`).
-/

@[expose] public section

namespace DescriptiveComplexity

namespace GaussJordan

open Matrix

variable {N : ℕ}

/-- The determinant of a matrix of natural numbers, as an integer. -/
def detZ (A : Matrix (Fin N) (Fin N) ℕ) : ℤ :=
  (A.map (Nat.cast : ℕ → ℤ)).det

theorem det_map_zmod (p : ℕ) (A : Matrix (Fin N) (Fin N) ℕ) :
    (A.map (Nat.cast : ℕ → ZMod p)).det = (detZ A : ZMod p) := by
  have h : A.map (Nat.cast : ℕ → ZMod p) = (A.map (Nat.cast : ℕ → ℤ)).map (Int.castRingHom _) := by
    ext i j
    simp
  rw [h]
  exact (RingHom.map_det (Int.castRingHom (ZMod p)) _).symm

theorem isUnit_det_map_zmod_iff (p : ℕ) [Fact p.Prime] (A : Matrix (Fin N) (Fin N) ℕ) :
    IsUnit (A.map (Nat.cast : ℕ → ZMod p)).det ↔ ¬ (p : ℤ) ∣ detZ A := by
  rw [det_map_zmod, isUnit_iff_ne_zero, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Modulo a prime that does not divide the determinant**, every pivot is
found and the right-hand side at the end is the solution modulo the prime. -/
theorem run_mod_eq (p : ℕ) [Fact p.Prime] {A : Matrix (Fin N) (Fin N) ℕ} {X : Fin N → ℕ}
    (hp : ¬ (p : ℤ) ∣ detZ A) :
    run (A.map (Nat.cast : ℕ → ZMod p)) (fun i => ((A *ᵥ X) i : ZMod p)) N =
      some (runT (A.map (Nat.cast : ℕ → ZMod p)) (fun i => ((A *ᵥ X) i : ZMod p)) N) ∧
    (runT (A.map (Nat.cast : ℕ → ZMod p)) (fun i => ((A *ᵥ X) i : ZMod p)) N).r =
      fun j => (X j : ZMod p) := by
  set Ap := A.map (Nat.cast : ℕ → ZMod p)
  set yp : Fin N → ZMod p := fun i => ((A *ᵥ X) i : ZMod p)
  have hu : IsUnit Ap.det := (isUnit_det_map_zmod_iff p A).mpr hp
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp ((run_isSome_iff Ap yp).mpr hu)
  have hT : runT Ap yp N = S := by
    rw [run_eq] at hS
    split_ifs at hS with h
    exact Option.some.inj hS
  refine ⟨hT ▸ hS, ?_⟩
  rw [hT]
  have hinj := (Matrix.mulVec_injective_iff_isUnit (A := Ap)).mpr
    ((Matrix.isUnit_iff_isUnit_det Ap).mpr hu)
  apply hinj
  rw [mulVec_run hS]
  funext i
  simp [yp, Ap, mulVec, dotProduct]

/-- **Modulo a prime that divides the determinant**, a pivot is missing. -/
theorem run_mod_eq_none (p : ℕ) [Fact p.Prime] (A : Matrix (Fin N) (Fin N) ℕ)
    (y : Fin N → ZMod p) (hp : (p : ℤ) ∣ detZ A) :
    run (A.map (Nat.cast : ℕ → ZMod p)) y N = none := by
  rw [← Option.not_isSome_iff_eq_none, run_isSome_iff, isUnit_det_map_zmod_iff]
  exact not_not.mpr hp

/-- **Hadamard's bound, crudely**: the determinant of a matrix whose entries
are at most `B` is at most `N! * B ^ N` in absolute value. -/
theorem natAbs_det_le {A : Matrix (Fin N) (Fin N) ℕ} {B : ℕ} (hB : ∀ i j, A i j ≤ B) :
    (detZ A).natAbs ≤ N.factorial * B ^ N := by
  have h := Matrix.det_le (A := A.map (Nat.cast : ℕ → ℤ)) (abv := AbsoluteValue.abs)
    (x := (B : ℤ)) fun i j => by simpa using hB i j
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  have h' : ((detZ A).natAbs : ℤ) ≤ ((N.factorial * B ^ N : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    exact h
  exact_mod_cast h'

/-- The product of distinct primes dividing a nonzero integer is at most its
absolute value. -/
theorem prod_primes_dvd_le (S : Finset ℕ) (D : ℤ) (hD : D ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (hdvd : ∀ p ∈ S, (p : ℤ) ∣ D) : ∏ p ∈ S, p ≤ D.natAbs := by
  refine Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Finset.prod_primes_dvd _
    (fun p hp => (hS p hp).prime) fun p hp => ?_)
  exact Int.natCast_dvd.mp (hdvd p hp)

/-- **Enough good primes**: when a nonzero integer `D` has at most `d` binary
digits, the primes of `(a, a²]` that do not divide it have a product above
`2 ^ t`, provided `2 * a + 2 * (t + d) < a ^ 2`. -/
theorem two_pow_lt_prod_good {a t d : ℕ} {D : ℤ} (hD : D ≠ 0) (hd : D.natAbs ≤ 2 ^ d)
    (ha : 16 ≤ a) (h : 2 * a + 2 * (t + d) < a ^ 2) :
    2 ^ t < ∏ p ∈ (Finset.Ioc a (a ^ 2)).filter (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ D), p := by
  classical
  set S := (Finset.Ioc a (a ^ 2)).filter Nat.Prime
  have hall : 2 ^ (t + d) < ∏ p ∈ S, p := two_pow_lt_prod_primes ha h
  have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun p : ℕ => ¬ (p : ℤ) ∣ D) (f := id)
  have hgood : S.filter (fun p : ℕ => ¬ (p : ℤ) ∣ D) =
      (Finset.Ioc a (a ^ 2)).filter (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ D) := by
    rw [Finset.filter_filter]
  have hbad : ∏ p ∈ S.filter (fun p : ℕ => ¬ ¬ (p : ℤ) ∣ D), p ≤ 2 ^ d := by
    refine le_trans (prod_primes_dvd_le _ D hD (fun p hp => ?_) fun p hp => ?_) hd
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · exact not_not.mp (Finset.mem_filter.mp hp).2
  simp only [id] at hsplit
  rw [hgood] at hsplit
  rw [← hsplit, pow_add] at hall
  by_contra hcon
  rw [not_lt] at hcon
  exact absurd hall (not_lt.mpr (Nat.mul_le_mul hcon hbad))

end GaussJordan

end DescriptiveComplexity
