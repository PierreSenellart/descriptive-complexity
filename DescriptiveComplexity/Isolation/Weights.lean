/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Isolating minimum-weight paths in layered digraphs

The combinatorial theorem behind `NL = UL` ([Hoza 2026][hoza2026nl]): an
explicit family of vertex weights for layered digraphs, indexed by a short
seed, such that for every layered digraph some seed makes the weights
*min-isolating* – between any two vertices, the path of minimum weight is
unique. The classical Isolation Lemma
([Mulmuley, Vazirani, and Vazirani 1987][mulmuley1987matching]) gives this for
random weights; here the weights are read off a seed of logarithmic length.

Nothing in this file is first-order, and nothing in it comes from the rest of
the library.

## The weights

Vertices are pairs of a *name* in a type `W` and a *layer* in `ℕ`, and the
edges go from each layer to the next. A code `C` gives every name a codeword,
and a seed `x` is a word of the same length `ℓ`. The weight of the vertex
named `a` in layer `k` is

`rho x a k = b ^ ν₂ k * Σ j < ℓ, b ^ j * C a j * x j`

where `ν₂ k` is the 2-adic valuation of `k` and `b ≥ 7` a base
(`DescriptiveComplexity.Isolation.rho`). The weight of a path is the sum of the
weights of its internal vertices (`DescriptiveComplexity.Isolation.wt`); no vertex
of layer zero is internal to a path, so that layer needs no convention.

## The argument

Between two layers at least two apart, one internal layer has the greatest
valuation (`DescriptiveComplexity.Isolation.top`), and the other internal layers
together weigh a fraction `2 / (b - 2)` of what it does
(`DescriptiveComplexity.Isolation.Ruler.sum_erase_le`, the content of the paper's
Lemma 2.1). A path of minimum weight crosses that layer somewhere, and the
*bad event* of a seed is that two paths of minimum weight cross it at distinct
names `u` and `v` (`DescriptiveComplexity.Isolation.Bad`).

Two seeds that have the same bad event differ at a position where the
codewords of `u` and `v` agree (`DescriptiveComplexity.Isolation.bad_seed_inj`).
Otherwise take the highest position where the seeds differ: there one codeword
has a one and the other a zero, and raising the seed at that position adds
strictly more weight to every path through the first name than to any path
through the second (`DescriptiveComplexity.Isolation.wt_cross`), whatever happens
at lower positions and in the other layers. So the two minimum weights cannot
be equal under both seeds. A bad event therefore has at most `2 ^ (ℓ - d)`
seeds when the code has distance `d`
(`DescriptiveComplexity.Isolation.card_bad_le`), there are at most `n² · w⁴` bad
events up to layer `n` over `w` names, and a seed with none is min-isolating
by induction on the distance between the layers
(`DescriptiveComplexity.Isolation.minIsolating_of_not_bad`): the result is
`DescriptiveComplexity.Isolation.exists_minIsolating`.

## Two departures from the paper

* The paper changes one seed into another one bit at a time, through a
  discrete derivative of the minimum weight (its Lemma 2.3). Here the two
  seeds are compared in one step, on the weights of paths and with no minimum
  taken, which removes the induction over the flipped bits. The price is the
  base: the one-step comparison needs `b ≥ 7`, where the paper's needs
  `b ≥ 6` and uses `6`.
* The statement is a count of seeds, with no probability.

Positions are numbered from the low digit, so that “the first position where
two seeds differ” of the paper is the highest one here.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

open Finset

/-! ### The ruler function -/

/-- The property of the 2-adic valuation the analysis uses, and the only one:
between two positive integers of the same valuation lies one of greater
valuation. -/
def Ruler (ν : ℕ → ℕ) : Prop :=
  ∀ k k', 0 < k → k < k' → ν k = ν k' → ∃ k'', k < k'' ∧ k'' < k' ∧ ν k < ν k''

/-- The 2-adic valuation is a ruler function. -/
theorem ruler_multiplicity : Ruler (multiplicity 2) := by
  intro k k' hk hkk' h
  obtain ⟨m, hm⟩ : ∃ m, multiplicity 2 k = m := ⟨_, rfl⟩
  have hm' : multiplicity 2 k' = m := h ▸ hm
  have hk0 : k ≠ 0 := by omega
  have hk'0 : k' ≠ 0 := by omega
  obtain ⟨o, ho⟩ : 2 ^ m ∣ k := hm ▸ pow_multiplicity_dvd 2 k
  obtain ⟨o', ho'⟩ : 2 ^ m ∣ k' := hm' ▸ pow_multiplicity_dvd 2 k'
  have hodd : ∀ {a t : ℕ}, a ≠ 0 → multiplicity 2 a = m → a = 2 ^ m * t → t % 2 = 1 := by
    intro a t ha hva hat
    by_contra hpar
    have hdvd : 2 ^ (m + 1) ∣ a := by
      obtain ⟨r, hr⟩ : 2 ∣ t := by omega
      exact ⟨r, by rw [hat, hr, pow_succ]; ring⟩
    have := (Nat.pow_dvd_iff_le_multiplicity (by omega) ha).mp hdvd
    omega
  have h1 := hodd hk0 hm ho
  have h2 := hodd hk'0 hm' ho'
  have hpos : 0 < 2 ^ m := by positivity
  have hoo : o < o' := by
    by_contra hc
    have : 2 ^ m * o' ≤ 2 ^ m * o := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨2 ^ m * (o + 1), ?_, ?_, ?_⟩
  · rw [ho]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  · rw [ho']
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  · have hdvd : 2 ^ (m + 1) ∣ 2 ^ m * (o + 1) := by
      obtain ⟨r, hr⟩ : 2 ∣ o + 1 := by omega
      exact ⟨r, by rw [hr, pow_succ]; ring⟩
    have := (Nat.pow_dvd_iff_le_multiplicity (by omega) (by positivity)).mp hdvd
    omega

variable {ν : ℕ → ℕ}

/-- **An interval of positive integers has one member of greatest valuation.** -/
theorem Ruler.exists_top (hν : Ruler ν) {lo hi : ℕ} (hlo : 0 < lo) (h : lo < hi) :
    ∃ k₀ ∈ Ico lo hi, ∀ k ∈ Ico lo hi, k ≠ k₀ → ν k < ν k₀ := by
  obtain ⟨k₀, hk₀, hmax⟩ := exists_max_image (Ico lo hi) ν ⟨lo, mem_Ico.mpr ⟨le_rfl, h⟩⟩
  refine ⟨k₀, hk₀, fun k hk hne => ?_⟩
  have hk' := mem_Ico.mp hk
  have hk₀' := mem_Ico.mp hk₀
  refine lt_of_le_of_ne (hmax k hk) fun heq => ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k'', h1, h2, h3⟩ := hν k k₀ (by omega) hlt heq
    have := hmax k'' (mem_Ico.mpr ⟨by omega, by omega⟩)
    omega
  · obtain ⟨k'', h1, h2, h3⟩ := hν k₀ k (by omega) hgt heq.symm
    have := hmax k'' (mem_Ico.mpr ⟨by omega, by omega⟩)
    omega

/-- **The geometric bound behind Lemma 2.1**: over an interval of positive
integers whose valuations are all below `m`, the powers `b ^ ν k` add up to at
most `b ^ m / (b - 2)`. Each halving of the valuation at most doubles the
number of members, so the sum is dominated by a geometric series of ratio
`2 / b`. -/
theorem Ruler.sum_le (hν : Ruler ν) (c : ℕ) :
    ∀ (m lo hi : ℕ), 0 < lo → (∀ k ∈ Ico lo hi, ν k < m) →
      c * ∑ k ∈ Ico lo hi, (c + 2) ^ ν k ≤ (c + 2) ^ m := by
  intro m
  induction m with
  | zero =>
    intro lo hi _ h
    have hempty : Ico lo hi = ∅ :=
      eq_empty_of_forall_notMem fun k hk => by have := h k hk; omega
    rw [hempty]
    simp
  | succ m ih =>
    intro lo hi hlo h
    rcases Nat.lt_or_ge lo hi with hlt | hge
    · obtain ⟨k₀, hk₀, htop⟩ := hν.exists_top hlo hlt
      have hk₀' := mem_Ico.mp hk₀
      have hm : ν k₀ ≤ m := Nat.lt_succ_iff.mp (h k₀ hk₀)
      have hL := ih lo k₀ hlo fun k hk => by
        have hk' := mem_Ico.mp hk
        exact lt_of_lt_of_le (htop k (mem_Ico.mpr ⟨hk'.1, by omega⟩) (by omega)) hm
      have hR := ih (k₀ + 1) hi (by omega) fun k hk => by
        have hk' := mem_Ico.mp hk
        exact lt_of_lt_of_le (htop k (mem_Ico.mpr ⟨by omega, hk'.2⟩) (by omega)) hm
      have hmid : (c + 2) ^ ν k₀ ≤ (c + 2) ^ m := Nat.pow_le_pow_right (by omega) hm
      rw [← sum_Ico_consecutive _ hk₀'.1 hk₀'.2.le, sum_eq_sum_Ico_succ_bot hk₀'.2, pow_succ]
      nlinarith [Nat.mul_le_mul_left c hmid]
    · rw [Ico_eq_empty (by omega)]
      simp

/-- Around the member of greatest valuation, the other members of an interval
weigh at most `2 / (b - 2)` times as much as it does. -/
theorem Ruler.sum_erase_le (hν : Ruler ν) (c : ℕ) {lo hi k₀ : ℕ} (hlo : 0 < lo)
    (hk₀ : k₀ ∈ Ico lo hi) (htop : ∀ k ∈ Ico lo hi, k ≠ k₀ → ν k < ν k₀) :
    c * ∑ k ∈ (Ico lo hi).erase k₀, (c + 2) ^ ν k ≤ 2 * (c + 2) ^ ν k₀ := by
  have hk₀' := mem_Ico.mp hk₀
  have hL := hν.sum_le c (ν k₀) lo k₀ hlo fun k hk => by
    have hk' := mem_Ico.mp hk
    exact htop k (mem_Ico.mpr ⟨hk'.1, by omega⟩) (by omega)
  have hR := hν.sum_le c (ν k₀) (k₀ + 1) hi (by omega) fun k hk => by
    have hk' := mem_Ico.mp hk
    exact htop k (mem_Ico.mpr ⟨by omega, hk'.2⟩) (by omega)
  have h1 := sum_erase_add (Ico lo hi) (fun k => (c + 2) ^ ν k) hk₀
  have h2 := sum_Ico_consecutive (fun k => (c + 2) ^ ν k) hk₀'.1 hk₀'.2.le
  rw [sum_eq_sum_Ico_succ_bot hk₀'.2] at h2
  have h3 : ∑ k ∈ (Ico lo hi).erase k₀, (c + 2) ^ ν k =
      ∑ k ∈ Ico lo k₀, (c + 2) ^ ν k + ∑ k ∈ Ico (k₀ + 1) hi, (c + 2) ^ ν k := by
    simp only at h1 h2
    omega
  rw [h3, mul_add]
  omega

/-! ### Numbers written with digits zero and one -/

/-- The number whose base-`b` digits are the first `ℓ` bits of `β`. -/
def num (b ℓ : ℕ) (β : ℕ → Bool) : ℕ :=
  ∑ j ∈ range ℓ, if β j then b ^ j else 0

variable {b : ℕ}

/-- A number with digits zero and one in a base `b ≥ 7` is less than a sixth of
the next power of the base. -/
theorem six_num_lt (hb : 7 ≤ b) (β : ℕ → Bool) (n : ℕ) : 6 * num b n β < b ^ n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have h7 : 7 * b ^ n ≤ b ^ (n + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hb
    have hle : (if β n then b ^ n else 0) ≤ b ^ n := by
      split_ifs <;> simp
    have hs : num b (n + 1) β = num b n β + if β n then b ^ n else 0 := sum_range_succ _ _
    rw [hs]
    omega

/-- **Two numbers that agree above a digit differ by that digit, up to a sixth
of its place value.** -/
theorem num_shift (hb : 7 ≤ b) {ℓ j₀ : ℕ} (hj : j₀ < ℓ) {β γ : ℕ → Bool}
    (h : ∀ j, j₀ < j → j < ℓ → β j = γ j) :
    6 * (num b ℓ β + if γ j₀ then b ^ j₀ else 0) ≤
      6 * (num b ℓ γ + if β j₀ then b ^ j₀ else 0) + b ^ j₀ := by
  have hdec : ∀ δ : ℕ → Bool, num b ℓ δ = num b j₀ δ + (if δ j₀ then b ^ j₀ else 0) +
      ∑ j ∈ Ico (j₀ + 1) ℓ, if δ j then b ^ j else 0 := by
    intro δ
    rw [num, ← sum_range_add_sum_Ico _ (show j₀ + 1 ≤ ℓ from hj), sum_range_succ]
    rfl
  have hhigh : (∑ j ∈ Ico (j₀ + 1) ℓ, if β j then b ^ j else 0) =
      ∑ j ∈ Ico (j₀ + 1) ℓ, if γ j then b ^ j else 0 :=
    sum_congr rfl fun j hj' => by
      have := mem_Ico.mp hj'
      rw [h j (by omega) this.2]
  have := six_num_lt hb β j₀
  rw [hdec β, hdec γ, hhigh]
  omega

/-! ### The weight assignment -/

section Weights

variable {W : Type*} (b ℓ : ℕ) (C : W → ℕ → Bool)

/-- The value of a vertex name under a seed: the number whose digits are the
bitwise conjunction of its codeword and the seed. -/
def val (x : ℕ → Bool) (a : W) : ℕ :=
  num b ℓ fun j => C a j && x j

/-- **The weight of a vertex** named `a` in layer `k`: its value, scaled by a
power of the base that grows with the 2-adic valuation of the layer. -/
noncomputable def rho (x : ℕ → Bool) (a : W) (k : ℕ) : ℕ :=
  b ^ multiplicity 2 k * val b ℓ C x a

/-- The weight of a path between layers `i` and `i'`: the sum of the weights of
its internal vertices. A path is a function from layers to vertex names, of
which only the values between the two layers matter. -/
noncomputable def wt (x : ℕ → Bool) (i i' : ℕ) (p : ℕ → W) : ℕ :=
  ∑ k ∈ Ico (i + 1) i', rho b ℓ C x (p k) k

variable {b ℓ C}

/-- Raising the seed at a position above which nothing changes raises the value
of a vertex by the place value of that position if its codeword has a one
there, and by nothing otherwise, up to a sixth of the place value. -/
private theorem val_shift (hb : 7 ≤ b) {j₀ : ℕ} (hj : j₀ < ℓ) {x y : ℕ → Bool}
    (hx : x j₀ = false) (hy : y j₀ = true) (hxy : ∀ j, j₀ < j → j < ℓ → x j = y j) (a : W) :
    6 * (val b ℓ C x a + if C a j₀ then b ^ j₀ else 0) ≤ 6 * val b ℓ C y a + b ^ j₀ ∧
      6 * val b ℓ C y a ≤ 6 * (val b ℓ C x a + if C a j₀ then b ^ j₀ else 0) + b ^ j₀ := by
  have hagree : ∀ j, j₀ < j → j < ℓ → (C a j && x j) = (C a j && y j) :=
    fun j h1 h2 => by rw [hxy j h1 h2]
  have h1 := num_shift hb hj (β := fun j => C a j && x j) (γ := fun j => C a j && y j) hagree
  have h2 := num_shift hb hj (β := fun j => C a j && y j) (γ := fun j => C a j && x j)
    fun j h1 h2 => (hagree j h1 h2).symm
  simp only [hx, hy, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false,
    add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- **The comparison at the heart of the isolation theorem.** Let the seed `y`
be the seed `x` raised at position `j₀`, the two agreeing above it, and let
`k₀` be the internal layer of greatest valuation. Of two paths, one through a
vertex of layer `k₀` whose codeword has a one at `j₀` and one through a vertex
whose codeword has a zero there, the first gains strictly more weight than the
second when the seed changes from `x` to `y`. -/
theorem wt_cross (hb : 7 ≤ b) {i i' k₀ j₀ : ℕ} (hk₀ : k₀ ∈ Ico (i + 1) i')
    (htop : ∀ k ∈ Ico (i + 1) i', k ≠ k₀ → multiplicity 2 k < multiplicity 2 k₀) (hj : j₀ < ℓ)
    {x y : ℕ → Bool} (hx : x j₀ = false) (hy : y j₀ = true)
    (hxy : ∀ j, j₀ < j → j < ℓ → x j = y j) {p q : ℕ → W} (hp : C (p k₀) j₀ = true)
    (hq : C (q k₀) j₀ = false) :
    wt b ℓ C y i i' q + wt b ℓ C x i i' p < wt b ℓ C y i i' p + wt b ℓ C x i i' q := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  set I := Ico (i + 1) i' with hI
  set h : ℕ → ℕ := fun k => (c + 2) ^ multiplicity 2 k with hh
  set Bq := (c + 2) ^ j₀ with hBq
  set O := ∑ k ∈ I.erase k₀, h k with hO
  have hOH : 5 * O ≤ 2 * h k₀ := by
    have := ruler_multiplicity.sum_erase_le c (Nat.succ_pos i) hk₀ htop
    have h5 : 5 * O ≤ c * O := Nat.mul_le_mul_right _ (by omega)
    exact h5.trans this
  have hHpos : 0 < h k₀ := by positivity
  have hBpos : 0 < Bq := by positivity
  have hsplit : ∀ (z : ℕ → Bool) (r : ℕ → W), wt (c + 2) ℓ C z i i' r =
      h k₀ * val (c + 2) ℓ C z (r k₀) + ∑ k ∈ I.erase k₀, h k * val (c + 2) ℓ C z (r k) :=
    fun z r => (add_sum_erase I (fun k => h k * val (c + 2) ℓ C z (r k)) hk₀).symm
  -- the internal vertices away from layer `k₀`, in the two directions
  have hlow : ∀ r : ℕ → W, 6 * ∑ k ∈ I.erase k₀, h k * val (c + 2) ℓ C x (r k) ≤
      6 * ∑ k ∈ I.erase k₀, h k * val (c + 2) ℓ C y (r k) + O * Bq := by
    intro r
    rw [mul_sum, mul_sum, hO, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have h1 := (val_shift (C := C) hb hj hx hy hxy (r k)).1
    have h2 : 6 * val (c + 2) ℓ C x (r k) ≤ 6 * val (c + 2) ℓ C y (r k) + Bq := by omega
    nlinarith [Nat.mul_le_mul_left (h k) h2]
  have hhigh : ∀ r : ℕ → W, 6 * ∑ k ∈ I.erase k₀, h k * val (c + 2) ℓ C y (r k) ≤
      6 * ∑ k ∈ I.erase k₀, h k * val (c + 2) ℓ C x (r k) + 7 * (O * Bq) := by
    intro r
    rw [mul_sum, mul_sum, hO, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have h1 := (val_shift (C := C) hb hj hx hy hxy (r k)).2
    have h2 : 6 * val (c + 2) ℓ C y (r k) ≤ 6 * val (c + 2) ℓ C x (r k) + 7 * Bq := by
      split_ifs at h1 <;> omega
    nlinarith [Nat.mul_le_mul_left (h k) h2]
  -- the vertices of layer `k₀`
  have hpk := (val_shift (C := C) hb hj hx hy hxy (p k₀)).1
  have hqk := (val_shift (C := C) hb hj hx hy hxy (q k₀)).2
  rw [hp, ite_eq_left rfl] at hpk
  rw [hq, ite_eq_right (by simp)] at hqk
  have hpk' := Nat.mul_le_mul_left (h k₀) hpk
  have hqk' := Nat.mul_le_mul_left (h k₀) hqk
  have hOB : 5 * (O * Bq) ≤ 2 * (h k₀ * Bq) := by nlinarith [Nat.mul_le_mul_right Bq hOH]
  have hHB : 0 < h k₀ * Bq := Nat.mul_pos hHpos hBpos
  rw [hsplit y q, hsplit x p, hsplit y p, hsplit x q]
  nlinarith [hlow p, hhigh q]

end Weights

/-! ### Layered digraphs and their minimum-weight paths -/

section Paths

variable {W : Type*} (b ℓ : ℕ) (C : W → ℕ → Bool) (E : ℕ → W → W → Prop)

/-- A path of the layered digraph from the vertex named `a` in layer `i` to the
vertex named `c` in layer `i'`: a choice of one vertex name per layer, with an
edge between consecutive layers. `E k a c` is an edge from `a` in layer `k` to
`c` in layer `k + 1`. -/
def IsPath (i i' : ℕ) (a c : W) (p : ℕ → W) : Prop :=
  p i = a ∧ p i' = c ∧ ∀ k, i ≤ k → k < i' → E k (p k) (p (k + 1))

/-- A path of minimum weight between its endpoints. -/
def IsMinPath (x : ℕ → Bool) (i i' : ℕ) (a c : W) (p : ℕ → W) : Prop :=
  IsPath E i i' a c p ∧ ∀ q, IsPath E i i' a c q → wt b ℓ C x i i' p ≤ wt b ℓ C x i i' q

/-- **The weight assignment of a seed is min-isolating** up to layer `n`:
between any two vertices, of layers at most `n`, two paths of minimum weight
visit the same vertices. -/
def MinIsolating (x : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ (i i' : ℕ) (a c : W) (p q : ℕ → W), i' ≤ n → IsMinPath b ℓ C E x i i' a c p →
    IsMinPath b ℓ C E x i i' a c q → ∀ k, i ≤ k → k ≤ i' → p k = q k

/-- The internal layer of greatest 2-adic valuation between two layers at
least two apart (and a junk value otherwise). -/
noncomputable def top (i i' : ℕ) : ℕ :=
  if h : i + 1 < i' then Classical.choose (ruler_multiplicity.exists_top (Nat.succ_pos i) h)
  else i

theorem top_mem {i i' : ℕ} (h : i + 1 < i') : top i i' ∈ Ico (i + 1) i' := by
  rw [top, dite_eq_left h]
  exact (Classical.choose_spec (ruler_multiplicity.exists_top (Nat.succ_pos i) h)).1

theorem top_spec {i i' : ℕ} (h : i + 1 < i') :
    ∀ k ∈ Ico (i + 1) i', k ≠ top i i' → multiplicity 2 k < multiplicity 2 (top i i') := by
  rw [top, dite_eq_left h]
  exact (Classical.choose_spec (ruler_multiplicity.exists_top (Nat.succ_pos i) h)).2

/-- **The bad event** of a seed, for two endpoints and two distinct vertex
names `u` and `v`: two paths of minimum weight cross the top layer at `u` and
at `v`. -/
def Bad (x : ℕ → Bool) (i i' : ℕ) (a c u v : W) : Prop :=
  ∃ p q, IsMinPath b ℓ C E x i i' a c p ∧ IsMinPath b ℓ C E x i i' a c q ∧
    p (top i i') = u ∧ q (top i i') = v

variable {b ℓ C E}

/-- **A bad event does not survive raising the seed** at a position where the
two codewords differ, the seed being unchanged above it. -/
theorem not_bad_of_bad (hb : 7 ≤ b) {i i' j₀ : ℕ} (hi : i + 1 < i') (hj : j₀ < ℓ)
    {x y : ℕ → Bool} (hx : x j₀ = false) (hy : y j₀ = true)
    (hxy : ∀ j, j₀ < j → j < ℓ → x j = y j) {a c u v : W} (huv : C u j₀ ≠ C v j₀)
    (hbx : Bad b ℓ C E x i i' a c u v) : ¬ Bad b ℓ C E y i i' a c u v := by
  rintro ⟨py, qy, hpy, hqy, hpyu, hqyv⟩
  obtain ⟨px, qx, hpx, hqx, hpxu, hqxv⟩ := hbx
  cases hu : C u j₀ with
  | true =>
    have hv : C v j₀ = false := by
      rw [hu] at huv
      simpa using huv.symm
    have := wt_cross (C := C) hb (top_mem hi) (top_spec hi) hj hx hy hxy (p := py) (q := qx)
      (by rw [hpyu, hu]) (by rw [hqxv, hv])
    have h1 := hpy.2 qx hqx.1
    have h2 := hqx.2 py hpy.1
    omega
  | false =>
    have hv : C v j₀ = true := by
      rw [hu] at huv
      simpa using huv.symm
    have := wt_cross (C := C) hb (top_mem hi) (top_spec hi) hj hx hy hxy (p := qy) (q := px)
      (by rw [hqyv, hv]) (by rw [hpxu, hu])
    have h1 := hqy.2 px hpx.1
    have h2 := hpx.2 qy hqy.1
    omega

/-! ### Splitting a path at a layer -/

/-- The weight of a path splits at an internal layer. -/
private theorem wt_split (x : ℕ → Bool) {i k₀ i' : ℕ} (h1 : i < k₀) (h2 : k₀ < i')
    (p : ℕ → W) :
    wt b ℓ C x i i' p =
      wt b ℓ C x i k₀ p + rho b ℓ C x (p k₀) k₀ + wt b ℓ C x k₀ i' p := by
  rw [wt, wt, wt, ← sum_Ico_consecutive _ (show i + 1 ≤ k₀ from h1) h2.le,
    sum_eq_sum_Ico_succ_bot h2, add_assoc]

/-- Two paths glued at a layer: the first up to it, the second after it. -/
def splice (k₀ : ℕ) (r₁ r₂ : ℕ → W) : ℕ → W :=
  fun k => if k ≤ k₀ then r₁ k else r₂ k

private theorem isPath_splice {i k₀ i' : ℕ} (h1 : i ≤ k₀) (h2 : k₀ < i') {a m c : W}
    {r₁ r₂ : ℕ → W} (hr₁ : IsPath E i k₀ a m r₁) (hr₂ : IsPath E k₀ i' m c r₂) :
    IsPath E i i' a c (splice k₀ r₁ r₂) := by
  obtain ⟨h1a, h1m, h1e⟩ := hr₁
  obtain ⟨h2m, h2c, h2e⟩ := hr₂
  refine ⟨by rw [splice, ite_eq_left h1, h1a], by rw [splice, ite_eq_right (by omega), h2c],
    fun k hk hk' => ?_⟩
  rcases Nat.lt_or_ge k k₀ with hlt | hge
  · rw [splice, splice, ite_eq_left hlt.le, ite_eq_left (show k + 1 ≤ k₀ from hlt)]
    exact h1e k hk hlt
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · subst heq
      rw [splice, splice, ite_eq_left le_rfl, ite_eq_right (by omega), h1m, ← h2m]
      exact h2e k₀ le_rfl hk'
    · rw [splice, splice, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h2e k (by omega) hk'

private theorem wt_splice (x : ℕ → Bool) {i k₀ i' : ℕ} (h1 : i < k₀) (h2 : k₀ < i')
    (r₁ r₂ : ℕ → W) :
    wt b ℓ C x i i' (splice k₀ r₁ r₂) =
      wt b ℓ C x i k₀ r₁ + rho b ℓ C x (r₁ k₀) k₀ + wt b ℓ C x k₀ i' r₂ := by
  have e1 : wt b ℓ C x i k₀ (splice k₀ r₁ r₂) = wt b ℓ C x i k₀ r₁ :=
    sum_congr rfl fun k hk => by rw [splice, ite_eq_left (mem_Ico.mp hk).2.le]
  have e2 : wt b ℓ C x k₀ i' (splice k₀ r₁ r₂) = wt b ℓ C x k₀ i' r₂ :=
    sum_congr rfl fun k hk => by
      have := (mem_Ico.mp hk).1
      rw [splice, ite_eq_right (by omega)]
  have e3 : splice k₀ r₁ r₂ k₀ = r₁ k₀ := ite_eq_left le_rfl
  rw [wt_split x h1 h2, e1, e2, e3]

/-- **Both halves of a path of minimum weight have minimum weight**: a lighter
half could be glued in. -/
theorem IsMinPath.split {x : ℕ → Bool} {i k₀ i' : ℕ} {a c : W} {p : ℕ → W} (h1 : i < k₀)
    (h2 : k₀ < i') (hp : IsMinPath b ℓ C E x i i' a c p) :
    IsMinPath b ℓ C E x i k₀ a (p k₀) p ∧ IsMinPath b ℓ C E x k₀ i' (p k₀) c p := by
  obtain ⟨⟨ha, hc, he⟩, hmin⟩ := hp
  have hp1 : IsPath E i k₀ a (p k₀) p := ⟨ha, rfl, fun k hk hk' => he k hk (by omega)⟩
  have hp2 : IsPath E k₀ i' (p k₀) c p := ⟨rfl, hc, fun k hk hk' => he k (by omega) hk'⟩
  refine ⟨⟨hp1, fun r hr => ?_⟩, ⟨hp2, fun r hr => ?_⟩⟩
  · have := hmin _ (isPath_splice h1.le h2 hr hp2)
    rw [wt_splice x h1 h2, wt_split x h1 h2 p, hr.2.1] at this
    omega
  · have := hmin _ (isPath_splice h1.le h2 hp1 hr)
    rw [wt_splice x h1 h2, wt_split x h1 h2 p] at this
    omega

/-- **A seed with no bad event is min-isolating.** Two paths of minimum weight
cross the top layer at the same vertex, and each half is a path of minimum
weight between closer layers. -/
theorem minIsolating_of_not_bad {x : ℕ → Bool} {n : ℕ}
    (h : ∀ (i i' : ℕ) (a c u v : W), i + 1 < i' → i' ≤ n → u ≠ v →
      ¬ Bad b ℓ C E x i i' a c u v) :
    MinIsolating b ℓ C E x n := by
  have key : ∀ (m i i' : ℕ) (a c : W) (p q : ℕ → W), i' ≤ i + m → i' ≤ n →
      IsMinPath b ℓ C E x i i' a c p → IsMinPath b ℓ C E x i i' a c q →
      ∀ k, i ≤ k → k ≤ i' → p k = q k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i i' a c p q hm hn hp hq k hk hk'
      rcases Nat.eq_or_lt_of_le hk with heq | hik
      · rw [← heq, hp.1.1, hq.1.1]
      rcases Nat.eq_or_lt_of_le hk' with heq | hki
      · rw [heq, hp.1.2.1, hq.1.2.1]
      have hi : i + 1 < i' := by omega
      have ht := mem_Ico.mp (top_mem hi)
      have huv : p (top i i') = q (top i i') := by
        by_contra hne
        exact h i i' a c _ _ hi hn hne ⟨p, q, hp, hq, rfl, rfl⟩
      obtain ⟨hp1, hp2⟩ := hp.split (by omega) ht.2
      obtain ⟨hq1, hq2⟩ := hq.split (by omega) ht.2
      rw [← huv] at hq1 hq2
      rcases Nat.le_total k (top i i') with hle | hge
      · exact ih (top i i' - i) (by omega) i (top i i') a _ p q (by omega) (by omega) hp1 hq1
          k hk hle
      · exact ih (i' - top i i') (by omega) (top i i') i' _ c p q (by omega) hn hp2 hq2
          k hge hk'
  exact fun i i' a c p q hn hp hq => key (i' - i) i i' a c p q (by omega) hn hp hq

/-! ### Counting the seeds -/

/-- A seed given by the set of its positions that hold a one. -/
def seedFn (s : Finset ℕ) : ℕ → Bool :=
  fun j => decide (j ∈ s)

/-- **Two seeds with the same bad event differ at a position where the two
codewords agree.** Otherwise one is obtained from the other by changes at
positions where the codewords differ, and the highest such change already
separates the two minimum weights for good. -/
theorem bad_seed_inj (hb : 7 ≤ b) {i i' : ℕ} (hi : i + 1 < i') {a c u v : W}
    {s s' : Finset ℕ} (hs : s ⊆ range ℓ) (hs' : s' ⊆ range ℓ)
    (hbs : Bad b ℓ C E (seedFn s) i i' a c u v) (hbs' : Bad b ℓ C E (seedFn s') i i' a c u v)
    (hagree : ∀ j, j < ℓ → C u j = C v j → (j ∈ s ↔ j ∈ s')) : s = s' := by
  by_contra hne
  have hne' : (symmDiff s s').Nonempty := symmDiff_nonempty.mpr hne
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, (symmDiff s s').max' hne' = j₀ := ⟨_, rfl⟩
  have hmem : j₀ ∈ symmDiff s s' := hj₀ ▸ max'_mem _ _
  have habove : ∀ j, j₀ < j → (j ∈ s ↔ j ∈ s') := by
    intro j hj
    by_contra hc
    have hjm : j ∈ symmDiff s s' := by
      rw [mem_symmDiff]
      tauto
    have := le_max' _ _ hjm
    omega
  have hjℓ : j₀ < ℓ := by
    rcases mem_symmDiff.mp hmem with h | h
    · exact mem_range.mp (hs h.1)
    · exact mem_range.mp (hs' h.1)
  have huv : C u j₀ ≠ C v j₀ := by
    intro heq
    have := hagree j₀ hjℓ heq
    rcases mem_symmDiff.mp hmem with h | h <;> tauto
  rcases mem_symmDiff.mp hmem with h | h
  · exact not_bad_of_bad hb hi hjℓ (x := seedFn s') (y := seedFn s) (by simp [seedFn, h.2])
      (by simp [seedFn, h.1])
      (fun j hj _ => by
        simp only [seedFn]
        exact decide_eq_decide.mpr (habove j hj).symm) huv hbs' hbs
  · exact not_bad_of_bad hb hi hjℓ (x := seedFn s) (y := seedFn s') (by simp [seedFn, h.2])
      (by simp [seedFn, h.1])
      (fun j hj _ => by
        simp only [seedFn]
        exact decide_eq_decide.mpr (habove j hj)) huv hbs hbs'

open Classical in
/-- **A bad event has few seeds**: at most one for each choice of the positions
where the two codewords agree. -/
theorem card_bad_le (hb : 7 ≤ b) {i i' : ℕ} (hi : i + 1 < i') (a c u v : W) :
    ((range ℓ).powerset.filter fun s => Bad b ℓ C E (seedFn s) i i' a c u v).card ≤
      2 ^ ((range ℓ).filter fun j => C u j = C v j).card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun s => s ∩ (range ℓ).filter fun j => C u j = C v j)
    (fun s _ => mem_powerset.mpr inter_subset_right) ?_
  intro s hs s' hs' heq
  have hs1 := mem_filter.mp (mem_coe.mp hs)
  have hs1' := mem_filter.mp (mem_coe.mp hs')
  refine bad_seed_inj hb hi (mem_powerset.mp hs1.1) (mem_powerset.mp hs1'.1) hs1.2 hs1'.2
    fun j hj hC => ?_
  have hjA : j ∈ (range ℓ).filter fun j => C u j = C v j :=
    mem_filter.mpr ⟨mem_range.mpr hj, hC⟩
  have hj' : j ∈ s ∩ (range ℓ).filter (fun j => C u j = C v j) ↔
      j ∈ s' ∩ (range ℓ).filter (fun j => C u j = C v j) := by
    rw [show s ∩ (range ℓ).filter (fun j => C u j = C v j) =
      s' ∩ (range ℓ).filter (fun j => C u j = C v j) from heq]
  rw [mem_inter, mem_inter] at hj'
  tauto

open Classical in
/-- **The isolation theorem** ([Hoza 2026][hoza2026nl], Theorem 2.4, as a
count): if the codewords of distinct vertex names differ in at least `d` of
their first `ℓ` positions and `n² · w⁴ < 2 ^ d`, where `w` is the number of
vertex names, then some seed makes the weight assignment min-isolating up to
layer `n`, whatever the edges of the layered digraph. -/
theorem exists_minIsolating [Fintype W] (hb : 7 ≤ b) {d n : ℕ}
    (hd : ∀ u v : W, u ≠ v → d ≤ ((range ℓ).filter fun j => C u j ≠ C v j).card)
    (hn : n ^ 2 * Fintype.card W ^ 4 < 2 ^ d) :
    ∃ s ⊆ range ℓ, MinIsolating b ℓ C E (seedFn s) n := by
  by_contra hno
  push Not at hno
  let T : Finset ((ℕ × ℕ) × (W × W) × (W × W)) :=
    (range n ×ˢ Ico 1 (n + 1)) ×ˢ (univ ×ˢ univ)
  let badset : (ℕ × ℕ) × (W × W) × (W × W) → Finset (Finset ℕ) := fun t =>
    if t.1.1 + 1 < t.1.2 ∧ t.2.2.1 ≠ t.2.2.2 then
      (range ℓ).powerset.filter fun s =>
        Bad b ℓ C E (seedFn s) t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2
    else ∅
  have hcover : (range ℓ).powerset ⊆ T.biUnion badset := by
    intro s hs
    have hnot := hno s (mem_powerset.mp hs)
    have hex : ∃ i i' a c u v, i + 1 < i' ∧ i' ≤ n ∧ u ≠ v ∧
        Bad b ℓ C E (seedFn s) i i' a c u v := by
      by_contra hc
      exact hnot (minIsolating_of_not_bad fun i i' a c u v h1 h2 h3 h4 =>
        hc ⟨i, i', a, c, u, v, h1, h2, h3, h4⟩)
    obtain ⟨i, i', a, c, u, v, h1, h2, h3, h4⟩ := hex
    refine mem_biUnion.mpr ⟨((i, i'), (a, c), (u, v)), ?_, ?_⟩
    · simp only [T, mem_product, mem_range, mem_Ico, mem_univ, and_true]
      omega
    · simp only [badset]
      rw [ite_eq_left ⟨h1, h3⟩]
      exact mem_filter.mpr ⟨hs, h4⟩
  have hbad : ∀ t ∈ T, (badset t).card * 2 ^ d ≤ 2 ^ ℓ := by
    intro t _
    simp only [badset]
    split_ifs with ht
    · have h1 := card_bad_le (ℓ := ℓ) (C := C) (E := E) hb ht.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2
      have h2 : d ≤ ((range ℓ).filter fun j => ¬ C t.2.2.1 j = C t.2.2.2 j).card :=
        hd _ _ ht.2
      have h3 := card_filter_add_card_filter_not (s := range ℓ)
        (fun j => C t.2.2.1 j = C t.2.2.2 j)
      rw [card_range] at h3
      calc _ ≤ 2 ^ ((range ℓ).filter fun j => C t.2.2.1 j = C t.2.2.2 j).card * 2 ^ d :=
            Nat.mul_le_mul_right _ h1
        _ = 2 ^ (((range ℓ).filter fun j => C t.2.2.1 j = C t.2.2.2 j).card + d) :=
            (pow_add _ _ _).symm
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
    · simp
  have hT : T.card = n ^ 2 * Fintype.card W ^ 4 := by
    simp only [T, card_product, card_range, Nat.card_Ico, card_univ, Fintype.card_prod,
      Nat.add_sub_cancel]
    ring
  have h1 : 2 ^ ℓ ≤ ∑ t ∈ T, (badset t).card := by
    have := (card_le_card hcover).trans card_biUnion_le
    rwa [card_powerset, card_range] at this
  have h2 : 2 ^ ℓ * 2 ^ d ≤ T.card * 2 ^ ℓ := by
    calc 2 ^ ℓ * 2 ^ d ≤ (∑ t ∈ T, (badset t).card) * 2 ^ d := Nat.mul_le_mul_right _ h1
      _ = ∑ t ∈ T, (badset t).card * 2 ^ d := sum_mul _ _ _
      _ ≤ T.card • 2 ^ ℓ := sum_le_card_nsmul _ _ _ hbad
      _ = T.card * 2 ^ ℓ := by simp
  rw [mul_comm T.card] at h2
  have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  omega

end Paths

end Isolation

end DescriptiveComplexity
