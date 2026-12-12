/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.PIT.Moduli
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# The randomized test for a nonzero integer polynomial

A nonzero polynomial `P` with integer coefficients is evaluated at a random
point of the box `[0, 2 ^ a) ^ σ`, and the value is reduced modulo `r` random
numbers `u₁ + 1, …, u_r + 1` with `uᵢ < 2 ^ c`. The test rejects when the value
is zero, or divisible by every modulus. It rejects at most half of the
outcomes (`DescriptiveComplexity.Pit.two_mul_card_reject_le`) once

* the box is four times as wide as the degree of `P`, so that the value is
  zero at a quarter of the points at most: the Schwartz–Zippel lemma
  (`DescriptiveComplexity.Pit.card_zeros_mul_le`, Mathlib's
  `MvPolynomial.schwartz_zippel_totalDegree` for an arbitrary finite set of
  variables);
* the values on the box are below `2 ^ K`, and `r` moduli are enough that
  `3 · 2 ^ c ≤ r · (π(2 ^ c) - K)`, so that a nonzero value is divisible by all
  of them for a quarter of the outcomes at most
  (`DescriptiveComplexity.Pit.primeCounting_sub_le_card_not_dvd`,
  `DescriptiveComplexity.Pit.pow_mul_le_pow`).

Everything is a count of outcomes; no probability is involved.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Pit

open Finset MvPolynomial
open scoped Nat.Prime

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **The Schwartz–Zippel lemma, counted**, for an arbitrary finite set of
variables: a nonzero polynomial vanishes at no more than
`deg · #S ^ (card σ - 1)` points of the box `S ^ σ`. -/
theorem card_zeros_mul_le {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (S : Finset ℤ) :
    #{x ∈ Fintype.piFinset (fun _ : σ => S) | eval x P = 0} * #S ≤
      P.totalDegree * #S ^ Fintype.card σ := by
  set n := Fintype.card σ
  let e : σ ≃ Fin n := Fintype.equivFin σ
  set Q := rename e P
  have hQ : Q ≠ 0 := fun h => hP (rename_injective _ e.injective (h.trans (map_zero _).symm))
  have hdeg : Q.totalDegree ≤ P.totalDegree := totalDegree_rename_le _ _
  have hcard : #{x ∈ Fintype.piFinset (fun _ : σ => S) | eval x P = 0} =
      #{y ∈ Fintype.piFinset (fun _ : Fin n => S) | eval y Q = 0} := by
    refine card_bij' (fun x _ => fun i => x (e.symm i)) (fun y _ => fun j => y (e j))
      (fun x hx => ?_) (fun y hy => ?_) (fun x _ => ?_) (fun y _ => ?_)
    · obtain ⟨hx, h0⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx _, ?_⟩
      rw [eval_rename]
      have : ((fun i => x (e.symm i)) ∘ e) = x := by funext j; simp
      rw [this]
      exact h0
    · obtain ⟨hy, h0⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hy _, ?_⟩
      rwa [eval_rename] at h0
    · funext j
      simp
    · funext i
      simp
  rw [hcard]
  have hsz := schwartz_zippel_totalDegree hQ S
  rcases (#S).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  have hpos' : (0 : ℚ≥0) < #S := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (by positivity) hpos'] at hsz
  have : (#{y ∈ Fintype.piFinset (fun _ : Fin n => S) | eval y Q = 0} * #S : ℚ≥0) ≤
      P.totalDegree * #S ^ n := by
    calc _ ≤ (Q.totalDegree : ℚ≥0) * #S ^ n := by simpa [mul_comm] using hsz
      _ ≤ P.totalDegree * #S ^ n := by gcongr
  exact_mod_cast this

/-- The points of the box `[0, 2 ^ a) ^ σ`. -/
def box (σ : Type) [Fintype σ] [DecidableEq σ] (a : ℕ) : Finset (σ → ℤ) :=
  Fintype.piFinset fun _ : σ => (range (2 ^ a)).image (Nat.cast : ℕ → ℤ)

theorem card_box (a : ℕ) : #(box σ a) = (2 ^ a) ^ Fintype.card σ := by
  rw [box, Fintype.card_piFinset, prod_const, card_image_of_injective _ Nat.cast_injective,
    card_range, card_univ]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The families of moduli indexed by `ι`, each `u + 1` for `u < 2 ^ c`. -/
def moduli (c : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ : ι => range (2 ^ c)

theorem card_moduli (c : ℕ) : #(moduli ι c) = (2 ^ c) ^ Fintype.card ι := by
  rw [moduli, Fintype.card_piFinset, prod_const, card_range, card_univ]

/-- The moduli that all divide a number: a box of the moduli dividing it. -/
theorem card_all_dvd (c : ℕ) (y : ℤ) :
    #{u ∈ moduli ι c | ∀ i, ((u i + 1 : ℕ) : ℤ) ∣ y} =
      #{u ∈ range (2 ^ c) | ((u + 1 : ℕ) : ℤ) ∣ y} ^ Fintype.card ι := by
  have : {u ∈ moduli ι c | ∀ i, ((u i + 1 : ℕ) : ℤ) ∣ y} =
      Fintype.piFinset fun _ : ι => {u ∈ range (2 ^ c) | ((u + 1 : ℕ) : ℤ) ∣ y} := by
    ext u
    simp only [moduli, mem_filter, Fintype.mem_piFinset]
    exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [this, Fintype.card_piFinset, prod_const, card_univ]

/-- **A nonzero value is divisible by all `r` moduli for a quarter of them at
most.** -/
theorem four_mul_card_all_dvd_le {c K : ℕ} {y : ℤ} (hy : y ≠ 0) (hK : y.natAbs < 2 ^ K)
    (hr : 3 * 2 ^ c ≤ Fintype.card ι * (π (2 ^ c) - K)) :
    4 * #{u ∈ moduli ι c | ∀ i, ((u i + 1 : ℕ) : ℤ) ∣ y} ≤ (2 ^ c) ^ Fintype.card ι := by
  rw [card_all_dvd]
  set r := Fintype.card ι
  set B := #{u ∈ range (2 ^ c) | ((u + 1 : ℕ) : ℤ) ∣ y}
  set g := #{u ∈ range (2 ^ c) | ¬ ((u + 1 : ℕ) : ℤ) ∣ y}
  have hsplit : B + g = 2 ^ c := by
    rw [card_filter_add_card_filter_not, card_range]
  have hg : π (2 ^ c) - K ≤ g := by
    have hlog : Nat.log 2 y.natAbs ≤ K :=
      (Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hy) hK).le
    have := primeCounting_sub_le_card_not_dvd c (Int.natAbs_ne_zero.mpr hy)
    have hg' : #{u ∈ range (2 ^ c) | ¬ (u + 1) ∣ y.natAbs} = g := by
      congr 1
      ext u
      simp only [mem_filter, Int.natCast_dvd]
    omega
  have hmain := pow_mul_le_pow hsplit r
  have hrg : 3 * 2 ^ c ≤ r * g := hr.trans (Nat.mul_le_mul_left _ hg)
  have : B ^ r * (4 * 2 ^ c) ≤ (2 ^ c) ^ r * 2 ^ c := by
    calc B ^ r * (4 * 2 ^ c) ≤ B ^ r * (2 ^ c + r * g) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (2 ^ c) ^ (r + 1) := hmain
      _ = (2 ^ c) ^ r * 2 ^ c := pow_succ _ _
  have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
  nlinarith

/-- **The test rejects at most half of the outcomes** for a nonzero polynomial:
a point of the box and `r` moduli, the test rejecting when the value at the point
is zero or divisible by every modulus. -/
theorem two_mul_card_reject_le {P : MvPolynomial σ ℤ} (hP : P ≠ 0) {a c K : ℕ}
    (hdeg : 4 * P.totalDegree ≤ 2 ^ a)
    (hval : ∀ x ∈ box σ a, (eval x P).natAbs < 2 ^ K)
    (hr : 3 * 2 ^ c ≤ Fintype.card ι * (π (2 ^ c) - K)) :
    2 * #{p ∈ box σ a ×ˢ moduli ι c |
        eval p.1 P = 0 ∨ ∀ i, ((p.2 i + 1 : ℕ) : ℤ) ∣ eval p.1 P} ≤
      #(box σ a) * (2 ^ c) ^ Fintype.card ι := by
  classical
  set Q := (2 ^ c) ^ Fintype.card ι
  rw [card_filter, sum_product]
  simp only [← card_filter]
  set f : (σ → ℤ) → ℕ := fun x => #{u ∈ moduli ι c |
    eval x P = 0 ∨ ∀ i, ((u i + 1 : ℕ) : ℤ) ∣ eval x P}
  change 2 * ∑ x ∈ box σ a, f x ≤ _
  rw [← sum_filter_add_sum_filter_not (box σ a) fun x => eval x P = 0]
  -- the zeros of the polynomial: every tuple of moduli rejects
  have hz : ∀ x ∈ {x ∈ box σ a | eval x P = 0}, f x = Q := fun x hx => by
    have h0 := (mem_filter.mp hx).2
    simp only [f, h0, true_or, filter_true, card_moduli, Q]
  -- the other points: a quarter of the tuples at most
  have hnz : ∀ x ∈ {x ∈ box σ a | ¬ eval x P = 0}, 4 * f x ≤ Q := fun x hx => by
    obtain ⟨hxb, h0⟩ := mem_filter.mp hx
    simp only [f, h0, false_or]
    exact four_mul_card_all_dvd_le h0 (hval x hxb) hr
  rw [sum_congr rfl hz, sum_const, smul_eq_mul]
  have hsum : 4 * ∑ x ∈ {x ∈ box σ a | ¬ eval x P = 0}, f x ≤
      #{x ∈ box σ a | ¬ eval x P = 0} * Q := by
    rw [mul_sum]
    calc ∑ x ∈ {x ∈ box σ a | ¬ eval x P = 0}, 4 * f x
        ≤ ∑ _x ∈ {x ∈ box σ a | ¬ eval x P = 0}, Q := sum_le_sum hnz
      _ = _ := by rw [sum_const, smul_eq_mul]
  -- Schwartz–Zippel: a quarter of the points at most are zeros
  have hsz := card_zeros_mul_le hP ((range (2 ^ a)).image (Nat.cast : ℕ → ℤ))
  rw [card_image_of_injective _ Nat.cast_injective, card_range] at hsz
  have hzc : 4 * #{x ∈ box σ a | eval x P = 0} ≤ #(box σ a) := by
    rw [card_box]
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    have h1 : 4 * #{x ∈ box σ a | eval x P = 0} * 2 ^ a ≤ (2 ^ a) ^ Fintype.card σ * 2 ^ a := by
      calc 4 * #{x ∈ box σ a | eval x P = 0} * 2 ^ a
          = 4 * (#{x ∈ box σ a | eval x P = 0} * 2 ^ a) := by ring
        _ ≤ 4 * (P.totalDegree * (2 ^ a) ^ Fintype.card σ) := Nat.mul_le_mul_left _ hsz
        _ = (4 * P.totalDegree) * (2 ^ a) ^ Fintype.card σ := by ring
        _ ≤ 2 ^ a * (2 ^ a) ^ Fintype.card σ := Nat.mul_le_mul_right _ hdeg
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hsplit := card_filter_add_card_filter_not (s := box σ a) (fun x => eval x P = 0)
  nlinarith

/-- **The test rejects at most half of the outcomes**, the outcomes being
tuples of numbers below `2 ^ a` (the point) and `2 ^ c` (the moduli, minus
one). -/
theorem two_mul_card_reject_le_fin {P : MvPolynomial σ ℤ} (hP : P ≠ 0) {a c K : ℕ}
    (hdeg : 4 * P.totalDegree ≤ 2 ^ a)
    (hval : ∀ x : σ → ℤ, (∀ g, 0 ≤ x g ∧ x g < 2 ^ a) → (eval x P).natAbs < 2 ^ K)
    (hr : 3 * 2 ^ c ≤ Fintype.card ι * (π (2 ^ c) - K)) :
    2 * #{p : (σ → Fin (2 ^ a)) × (ι → Fin (2 ^ c)) |
        eval (fun g => ((p.1 g : ℕ) : ℤ)) P = 0 ∨
          ∀ i, (((p.2 i : ℕ) + 1 : ℕ) : ℤ) ∣ eval (fun g => ((p.1 g : ℕ) : ℤ)) P} ≤
      (2 ^ a) ^ Fintype.card σ * (2 ^ c) ^ Fintype.card ι := by
  classical
  have hval' : ∀ x ∈ box σ a, (eval x P).natAbs < 2 ^ K := by
    intro x hx
    refine hval x fun g => ?_
    obtain ⟨k, hk, hkx⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx g)
    rw [← hkx]
    exact ⟨Int.natCast_nonneg k, by exact_mod_cast mem_range.mp hk⟩
  have hmain := two_mul_card_reject_le (ι := ι) hP hdeg hval' hr
  rw [card_box] at hmain
  refine le_trans (Nat.mul_le_mul_left 2 ?_) hmain
  refine card_le_card_of_injOn
    (fun p => ((fun g => ((p.1 g : ℕ) : ℤ)), fun i => (p.2 i : ℕ))) (fun p hp => ?_)
    (fun p _ q _ h => ?_)
  · obtain hp := (mem_filter.mp (mem_coe.mp hp)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hp⟩)
    · exact Fintype.mem_piFinset.mpr fun g =>
        mem_image.mpr ⟨(p.1 g : ℕ), mem_range.mpr (p.1 g).isLt, rfl⟩
    · exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (p.2 i).isLt
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext (funext fun g => Fin.ext ?_) (funext fun i => Fin.ext (congrFun h2 i))
    exact_mod_cast congrFun h1 g

end Pit

end DescriptiveComplexity
