/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Weights
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum

/-!
# A code for the isolation theorem, carried by the seed

`DescriptiveComplexity.Isolation.exists_minIsolating` asks for a code: a codeword
of length `ℓ` for each vertex name, any two differing in at least `d`
positions, with `ℓ` and `d` both logarithmic in the number of names. The
paper ([Hoza 2026][hoza2026nl]) cites an explicit one. This file takes the
other road: the code is drawn from a small family, **indexed by a seed of its
own**, and counting shows that some member of the family is good. Whoever
enumerates the seeds of the weights enumerates those of the code as well, and
no code has to be constructed.

## The family

Names are told apart by their first `m` bits. The code has `K` blocks of `μ`
bits, and block `J` multiplies the name, over the two-element field, by a
*Toeplitz* matrix: the entry of row `i` and column `i'` is the bit
`(J, i + i')` of the seed (`DescriptiveComplexity.Isolation.codeBit`). A seed
is thus `K` words of `μ + m` bits, where a matrix with independent entries
would take `K · μ · m` – too many to enumerate in logarithmic space.

## Why some seed is good

The code is linear, so two codewords differ where the code of the difference
of the two names has a one (`DescriptiveComplexity.Isolation.codeBit_ne_iff`).
Let `i₀` be the highest bit where two names differ. The difference at
`(J, i)` is then the seed bit `(J, i + i₀)` plus seed bits of lower index, so
the pattern of differences together with the seed bits outside the window
`i₀, …, i₀ + μ - 1` determines the seed
(`DescriptiveComplexity.Isolation.seed_eq_of_dsum`): each pattern of differences
comes from `2 ^ (K * m)` seeds, the same number for all. The patterns with at
most `k` ones are few (`DescriptiveComplexity.Isolation.card_small_mul_le`), and a
union over the pairs of names gives
`DescriptiveComplexity.Isolation.exists_code`, a Gilbert–Varshamov bound.

`DescriptiveComplexity.Isolation.exists_code_minIsolating` puts the two
existence statements together. Its two counting hypotheses hold at every size
from eight names on with constants: for `w ≤ 2 ^ (μ + 1)` names, `μ ≥ 3`,
`n ≤ w` and `k = 6 * μ + 6`, the choice `a = 2` and `K = 26` satisfies both.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

open Finset

/-! ### Small subsets -/

/-- **The subsets of size at most `k` are few**: weighing a subset `S` of an
`n`-element set by `a ^ (n - |S|)` gives `(a + 1) ^ n` in total, and each small
subset weighs at least `a ^ (n - k)`. -/
theorem card_small_mul_le {α : Type*} (Y : Finset α) (k : ℕ) {a : ℕ}
    (ha : 1 ≤ a) :
    (Y.powerset.filter fun S => S.card ≤ k).card * a ^ (Y.card - k) ≤ (a + 1) ^ Y.card := by
  calc (Y.powerset.filter fun S => S.card ≤ k).card * a ^ (Y.card - k)
      = ∑ _S ∈ Y.powerset.filter fun S => S.card ≤ k, a ^ (Y.card - k) := by simp
    _ ≤ ∑ S ∈ Y.powerset.filter fun S => S.card ≤ k, 1 ^ S.card * a ^ (Y.card - S.card) := by
        refine sum_le_sum fun S hS => ?_
        rw [one_pow, one_mul]
        exact Nat.pow_le_pow_right ha (by have := (mem_filter.mp hS).2; omega)
    _ ≤ ∑ S ∈ Y.powerset, 1 ^ S.card * a ^ (Y.card - S.card) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = (1 + a) ^ Y.card := sum_pow_mul_eq_add_pow 1 a Y
    _ = (a + 1) ^ Y.card := by rw [add_comm]

/-! ### The code -/

section Code

variable (m : ℕ)

/-- The number of positions `i' < m` at which the word `z` has a one and the
seed `τ` has a one at `(J, i + i')`. -/
def csum (τ : Finset (ℕ × ℕ)) (z : ℕ → Bool) (J i : ℕ) : ℕ :=
  ∑ i' ∈ range m, if (J, i + i') ∈ τ ∧ z i' = true then 1 else 0

/-- **A bit of the codeword** of the word `z`: the parity of the bits of `z`
selected by a window of the seed. Block `J` of the code multiplies `z` by a
Toeplitz matrix over the two-element field, the entry of row `i` and column
`i'` being the bit `(J, i + i')` of the seed. -/
def codeBit (τ : Finset (ℕ × ℕ)) (z : ℕ → Bool) (J i : ℕ) : Bool :=
  decide (csum m τ z J i % 2 = 1)

/-- The same count, over the positions where two words differ. -/
def dsum (τ : Finset (ℕ × ℕ)) (zu zv : ℕ → Bool) (J i : ℕ) : ℕ :=
  ∑ i' ∈ range m, if (J, i + i') ∈ τ ∧ zu i' ≠ zv i' then 1 else 0

variable {m}

/-- **The code is linear**: two codewords differ at a position exactly when the
window of the seed selects an odd number of the bits where the words differ. -/
theorem codeBit_ne_iff (τ : Finset (ℕ × ℕ)) (zu zv : ℕ → Bool) (J i : ℕ) :
    codeBit m τ zu J i ≠ codeBit m τ zv J i ↔ dsum m τ zu zv J i % 2 = 1 := by
  have h : csum m τ zu J i + csum m τ zv J i = dsum m τ zu zv J i +
      2 * ∑ i' ∈ range m, if (J, i + i') ∈ τ ∧ zu i' = true ∧ zv i' = true then 1 else 0 := by
    rw [csum, csum, dsum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i' _ => ?_
    by_cases hmem : (J, i + i') ∈ τ <;> cases zu i' <;> cases zv i' <;> simp [hmem]
  rw [codeBit, codeBit, Ne, decide_eq_decide]
  omega

variable {μ K i₀ : ℕ} {zu zv : ℕ → Bool}

/-- **The seed is determined by the differences it produces and by its bits
outside one window.** With `i₀` the highest position where the two words
differ, the difference at `(J, i)` is the seed bit `(J, i + i₀)` plus seed
bits of lower index, so the bits `(J, i₀), …, (J, i₀ + μ - 1)` are recovered
one after the other. -/
theorem seed_eq_of_dsum (hi₀ : i₀ < m) (hne : zu i₀ ≠ zv i₀)
    (habove : ∀ i', i₀ < i' → i' < m → zu i' = zv i') {τ τ' : Finset (ℕ × ℕ)}
    (hτ : τ ⊆ range K ×ˢ range (μ + m)) (hτ' : τ' ⊆ range K ×ˢ range (μ + m))
    (hfree : ∀ J s, J < K → s < μ + m → ¬ (i₀ ≤ s ∧ s < i₀ + μ) →
      ((J, s) ∈ τ ↔ (J, s) ∈ τ'))
    (hd : ∀ J i, J < K → i < μ → dsum m τ zu zv J i % 2 = dsum m τ' zu zv J i % 2) :
    τ = τ' := by
  have key : ∀ J, J < K → ∀ s, s < μ + m → ((J, s) ∈ τ ↔ (J, s) ∈ τ') := by
    intro J hJ s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      by_cases hlead : i₀ ≤ s ∧ s < i₀ + μ
      · have hdec : ∀ σ : Finset (ℕ × ℕ), dsum m σ zu zv J (s - i₀) =
            (∑ i' ∈ range i₀, if (J, s - i₀ + i') ∈ σ ∧ zu i' ≠ zv i' then 1 else 0) +
              if (J, s) ∈ σ then 1 else 0 := by
          intro σ
          have hzero : (∑ i' ∈ Ico (i₀ + 1) m,
              if (J, s - i₀ + i') ∈ σ ∧ zu i' ≠ zv i' then 1 else 0) = 0 :=
            sum_eq_zero fun i' hi' => by
              have := mem_Ico.mp hi'
              simp [habove i' (by omega) this.2]
          rw [dsum, ← sum_range_add_sum_Ico _ (show i₀ + 1 ≤ m from hi₀), sum_range_succ,
            hzero, add_zero, show s - i₀ + i₀ = s by omega]
          simp [hne]
        have hlow : (∑ i' ∈ range i₀, if (J, s - i₀ + i') ∈ τ ∧ zu i' ≠ zv i' then 1 else 0) =
            ∑ i' ∈ range i₀, if (J, s - i₀ + i') ∈ τ' ∧ zu i' ≠ zv i' then 1 else 0 :=
          sum_congr rfl fun i' hi' => by
            have := mem_range.mp hi'
            have h := ih (s - i₀ + i') (by omega) (by omega)
            simp only [h]
        have := hd J (s - i₀) hJ (by omega)
        rw [hdec τ, hdec τ', hlow] at this
        split_ifs at this with h1 h2 h2
        · exact iff_of_true h1 h2
        · omega
        · omega
        · exact iff_of_false h1 h2
      · exact hfree J s hJ hs hlead
  ext ⟨J, s⟩
  by_cases hX : J < K ∧ s < μ + m
  · exact key J hX.1 s hX.2
  · refine iff_of_false (fun h => hX ?_) fun h => hX ?_
    · simpa using hτ h
    · simpa using hτ' h

/-- The seed bits outside a window of `μ` consecutive indices per block. -/
private theorem card_free_le (hi₀ : i₀ < m) :
    ((range K ×ˢ range (μ + m)).filter fun p => ¬ (i₀ ≤ p.2 ∧ p.2 < i₀ + μ)).card ≤ K * m := by
  have h1 := card_filter_add_card_filter_not (s := range K ×ˢ range (μ + m))
    (fun p => i₀ ≤ p.2 ∧ p.2 < i₀ + μ)
  have h2 : (range K ×ˢ Ico i₀ (i₀ + μ)).card ≤
      ((range K ×ˢ range (μ + m)).filter fun p => i₀ ≤ p.2 ∧ p.2 < i₀ + μ).card := by
    refine card_le_card fun p hp => ?_
    have hp' := mem_product.mp hp
    have hp2 := mem_Ico.mp hp'.2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp'.1, mem_range.mpr (by omega)⟩, hp2⟩
  rw [card_product, card_range, Nat.card_Ico, Nat.add_sub_cancel_left] at h2
  rw [card_product, card_range, card_range, mul_add] at h1
  omega

open Classical in
/-- **Few seeds bring two given words close**: the seeds under which the
codewords of two distinct words differ in at most `k` positions are at most
`2 ^ (K * m)` for each small set of positions. -/
theorem card_close_le (hi₀ : i₀ < m) (hne : zu i₀ ≠ zv i₀)
    (habove : ∀ i', i₀ < i' → i' < m → zu i' = zv i') (k : ℕ) :
    ((range K ×ˢ range (μ + m)).powerset.filter fun τ =>
        ((range K ×ˢ range μ).filter fun p =>
          codeBit m τ zu p.1 p.2 ≠ codeBit m τ zv p.1 p.2).card ≤ k).card ≤
      ((range K ×ˢ range μ).powerset.filter fun S => S.card ≤ k).card * 2 ^ (K * m) := by
  set X := range K ×ˢ range (μ + m) with hX
  set Y := range K ×ˢ range μ with hY
  set Free := X.filter fun p => ¬ (i₀ ≤ p.2 ∧ p.2 < i₀ + μ) with hFree
  have hfreecard : Free.card ≤ K * m := card_free_le hi₀
  calc _ ≤ ((Y.powerset.filter fun S => S.card ≤ k) ×ˢ Free.powerset).card := by
        refine card_le_card_of_injOn
          (fun τ => (Y.filter fun p => codeBit m τ zu p.1 p.2 ≠ codeBit m τ zv p.1 p.2,
            τ ∩ Free)) (fun τ hτ => ?_) ?_
        · exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
            (mem_filter.mp hτ).2⟩, mem_powerset.mpr inter_subset_right⟩
        · intro τ hτ τ' hτ' heq
          have hsub := mem_powerset.mp (mem_filter.mp (mem_coe.mp hτ)).1
          have hsub' := mem_powerset.mp (mem_filter.mp (mem_coe.mp hτ')).1
          have hD := congrArg Prod.fst heq
          have hF := congrArg Prod.snd heq
          simp only at hD hF
          refine seed_eq_of_dsum hi₀ hne habove hsub hsub' (fun J s hJ hs hlead => ?_)
            fun J i hJ hi => ?_
          · have hmem : (J, s) ∈ Free :=
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hJ, mem_range.mpr hs⟩, hlead⟩
            have h1 : (J, s) ∈ τ ∩ Free ↔ (J, s) ∈ τ' ∩ Free := by rw [hF]
            rw [mem_inter, mem_inter] at h1
            tauto
          · have hmem : (J, i) ∈ Y := mem_product.mpr ⟨mem_range.mpr hJ, mem_range.mpr hi⟩
            have h1 : (J, i) ∈ (Y.filter fun p => codeBit m τ zu p.1 p.2 ≠ codeBit m τ zv p.1 p.2) ↔
                (J, i) ∈ Y.filter fun p => codeBit m τ' zu p.1 p.2 ≠ codeBit m τ' zv p.1 p.2 := by
              rw [hD]
            rw [mem_filter, mem_filter, codeBit_ne_iff, codeBit_ne_iff] at h1
            have h4 : dsum m τ zu zv J i % 2 = 1 ↔ dsum m τ' zu zv J i % 2 = 1 :=
              ⟨fun h => (h1.mp ⟨hmem, h⟩).2, fun h => (h1.mpr ⟨hmem, h⟩).2⟩
            omega
    _ = (Y.powerset.filter fun S => S.card ≤ k).card * 2 ^ Free.card := by
        rw [card_product, card_powerset]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hfreecard)

end Code

/-! ### A good code exists, and with it an isolating seed -/

section Exists

variable {W : Type*} (m μ : ℕ)

/-- Two words that differ somewhere below `m` have a highest such position. -/
private theorem exists_top_diff {m : ℕ} {zu zv : ℕ → Bool} (h : ∃ i' < m, zu i' ≠ zv i') :
    ∃ i₀ < m, zu i₀ ≠ zv i₀ ∧ ∀ i', i₀ < i' → i' < m → zu i' = zv i' := by
  classical
  obtain ⟨i', hi', hne⟩ := h
  have hne' : ((range m).filter fun i => zu i ≠ zv i).Nonempty :=
    ⟨i', mem_filter.mpr ⟨mem_range.mpr hi', hne⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ((range m).filter fun i => zu i ≠ zv i).max' hne' = i₀ := ⟨_, rfl⟩
  have hmem := hi₀ ▸ max'_mem _ hne'
  have hmem' := mem_filter.mp hmem
  refine ⟨i₀, mem_range.mp hmem'.1, hmem'.2, fun i hlt him => ?_⟩
  by_contra hc
  have hmi : i ∈ (range m).filter fun i => zu i ≠ zv i :=
    mem_filter.mpr ⟨mem_range.mpr him, hc⟩
  have := le_max' _ _ hmi
  omega

open Classical in
/-- **A good code exists** (a Gilbert–Varshamov bound for Toeplitz codes): if
the names are told apart by their first `m` bits and
`w² · (a + 1) ^ ℓ < 2 ^ ℓ · a ^ (ℓ - k)` with `ℓ = K * μ` the length of the
code, some seed gives distinct names codewords that differ in more than `k`
positions. -/
theorem exists_code [Fintype W] {K k a : ℕ} (bin : W → ℕ → Bool)
    (hbin : ∀ u v, u ≠ v → ∃ i' < m, bin u i' ≠ bin v i') (ha : 1 ≤ a)
    (h : Fintype.card W ^ 2 * (a + 1) ^ (K * μ) < 2 ^ (K * μ) * a ^ (K * μ - k)) :
    ∃ τ ⊆ range K ×ˢ range (μ + m), ∀ u v, u ≠ v →
      k < ((range K ×ˢ range μ).filter fun p =>
        codeBit m τ (bin u) p.1 p.2 ≠ codeBit m τ (bin v) p.1 p.2).card := by
  by_contra hno
  push Not at hno
  let badset : W × W → Finset (Finset (ℕ × ℕ)) := fun t =>
    if t.1 ≠ t.2 then
      (range K ×ˢ range (μ + m)).powerset.filter fun τ =>
        ((range K ×ˢ range μ).filter fun p =>
          codeBit m τ (bin t.1) p.1 p.2 ≠ codeBit m τ (bin t.2) p.1 p.2).card ≤ k
    else ∅
  have hcover : (range K ×ˢ range (μ + m)).powerset ⊆ (univ : Finset (W × W)).biUnion badset := by
    intro τ hτ
    obtain ⟨u, v, huv, hle⟩ := hno τ (mem_powerset.mp hτ)
    refine mem_biUnion.mpr ⟨(u, v), mem_univ _, ?_⟩
    simp only [badset]
    rw [ite_eq_left huv]
    exact mem_filter.mpr ⟨hτ, hle⟩
  have hbad : ∀ t ∈ (univ : Finset (W × W)), (badset t).card ≤
      ((range K ×ˢ range μ).powerset.filter fun S => S.card ≤ k).card * 2 ^ (K * m) := by
    intro t _
    simp only [badset]
    split_ifs with ht
    · obtain ⟨i₀, hi₀, hne, habove⟩ := exists_top_diff (hbin _ _ ht)
      exact card_close_le hi₀ hne habove k
    · simp
  have h1 : 2 ^ (K * μ) * 2 ^ (K * m) ≤ Fintype.card W ^ 2 *
      ((range K ×ˢ range μ).powerset.filter fun S => S.card ≤ k).card * 2 ^ (K * m) := by
    have h2 := ((card_le_card hcover).trans card_biUnion_le).trans
      (sum_le_card_nsmul _ _ _ hbad)
    rw [card_powerset, card_product, card_range, card_range, mul_add, pow_add] at h2
    rw [card_univ, Fintype.card_prod, nsmul_eq_mul] at h2
    calc _ ≤ _ := h2
      _ = _ := by
        push_cast
        ring
  have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hV := card_small_mul_le (range K ×ˢ range μ) k ha
  rw [card_product, card_range, card_range] at hV
  have h3 : 2 ^ (K * μ) * a ^ (K * μ - k) ≤ Fintype.card W ^ 2 * (a + 1) ^ (K * μ) :=
    calc 2 ^ (K * μ) * a ^ (K * μ - k)
        ≤ Fintype.card W ^ 2 *
            ((range K ×ˢ range μ).powerset.filter fun S => S.card ≤ k).card *
              a ^ (K * μ - k) := Nat.mul_le_mul_right _ h2
      _ = Fintype.card W ^ 2 *
            (((range K ×ˢ range μ).powerset.filter fun S => S.card ≤ k).card *
              a ^ (K * μ - k)) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hV
  omega

/-- **The code**, with its positions in a row: position `j` is bit `j % μ` of
block `j / μ`. -/
def code (τ : Finset (ℕ × ℕ)) (bin : W → ℕ → Bool) (a : W) (j : ℕ) : Bool :=
  codeBit m τ (bin a) (j / μ) (j % μ)

/-- The distance of two codewords, counted along the row of positions. -/
theorem card_code_ne_ge (τ : Finset (ℕ × ℕ)) (bin : W → ℕ → Bool) (u v : W) (K : ℕ) :
    ((range K ×ˢ range μ).filter fun p =>
        codeBit m τ (bin u) p.1 p.2 ≠ codeBit m τ (bin v) p.1 p.2).card ≤
      ((range (K * μ)).filter fun j => code m μ τ bin u j ≠ code m μ τ bin v j).card := by
  have hdm : ∀ J i, i < μ → (J * μ + i) / μ = J ∧ (J * μ + i) % μ = i := by
    intro J i hi
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi]
    exact ⟨rfl, rfl⟩
  refine card_le_card_of_injOn (fun p => p.1 * μ + p.2) (fun p hp => ?_) ?_
  · obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hJ, hi⟩ := mem_product.mp hp1
    rw [mem_range] at hJ hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · calc p.1 * μ + p.2 < p.1 * μ + μ := by omega
        _ = (p.1 + 1) * μ := by ring
        _ ≤ K * μ := Nat.mul_le_mul_right _ hJ
    · rw [code, code, (hdm p.1 p.2 hi).1, (hdm p.1 p.2 hi).2]
      exact hp2
  · intro p hp q hq heq
    have hp' := mem_range.mp (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).2
    have hq' := mem_range.mp (mem_product.mp (mem_filter.mp (mem_coe.mp hq)).1).2
    simp only at heq
    have h1 := congrArg (· / μ) heq
    have h2 := congrArg (· % μ) heq
    simp only [(hdm p.1 p.2 hp').1, (hdm q.1 q.2 hq').1, (hdm p.1 p.2 hp').2,
      (hdm q.1 q.2 hq').2] at h1 h2
    exact Prod.ext h1 h2

/-- **A code and a seed that isolate**: under the two counting hypotheses, of
the code and of the isolation theorem, some seed of the code and some seed of
the weights make the weight assignment min-isolating up to layer `n`, for
every layered digraph on the names. -/
theorem exists_code_minIsolating [Fintype W] {b K k a n : ℕ} (hb : 7 ≤ b)
    (E : ℕ → W → W → Prop) (bin : W → ℕ → Bool)
    (hbin : ∀ u v, u ≠ v → ∃ i' < m, bin u i' ≠ bin v i') (ha : 1 ≤ a)
    (hcode : Fintype.card W ^ 2 * (a + 1) ^ (K * μ) < 2 ^ (K * μ) * a ^ (K * μ - k))
    (hn : n ^ 2 * Fintype.card W ^ 4 < 2 ^ (k + 1)) :
    ∃ τ ⊆ range K ×ˢ range (μ + m), ∃ s ⊆ range (K * μ),
      MinIsolating b (K * μ) (code m μ τ bin) E (seedFn s) n := by
  obtain ⟨τ, hτ, hdist⟩ := exists_code m μ bin hbin ha hcode
  obtain ⟨s, hs, hiso⟩ := exists_minIsolating (ℓ := K * μ) (C := code m μ τ bin) (E := E) hb
    (fun u v huv => Nat.succ_le_of_lt
      ((hdist u v huv).trans_le (card_code_ne_ge m μ τ bin u v K))) hn
  exact ⟨τ, hτ, s, hs, hiso⟩

end Exists

end Isolation

end DescriptiveComplexity
