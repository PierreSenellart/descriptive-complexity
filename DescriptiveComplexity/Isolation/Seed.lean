/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Gadget
public import DescriptiveComplexity.MinUnique.Complete
import all DescriptiveComplexity.OrderWalk

/-!
# Seeds of the graph that draws the weighted unrolling

The graph of `DescriptiveComplexity.Isolation.Gadget` is one copy of a
construction per tuple of seeds. This file relates a tuple to the seeds of the
isolation theorem, and fixes the sizes.

* `DescriptiveComplexity.Isolation.Gadget.code_ineq` and
  `DescriptiveComplexity.Isolation.Gadget.weight_ineq`: the two counting
  hypotheses of `DescriptiveComplexity.Isolation.exists_code_minIsolating`,
  for `26` blocks of `μ` positions, codewords at distance more than
  `6 μ + 6`, and at most `2 ^ (μ + 1)` names, `μ ≥ 3`.
* `DescriptiveComplexity.Isolation.Gadget.exists_tuple`: a tuple carries a
  seed of the code and a seed of the weights, and every pair is carried.
* `DescriptiveComplexity.Isolation.Gadget.gLen_eq`: the length of a chain is
  the weight of its vertex, up to a constant.
* `DescriptiveComplexity.Isolation.Gadget.exists_seed`: some tuple makes the
  graph min-unique from every entry of the first layer.
* `DescriptiveComplexity.Isolation.Gadget.exists_good_iff`: reachability in
  the digraph is the existence of a marked entry from which the graph is
  min-unique and reaches a marked vertex.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

namespace Gadget

/-! ### The sizes -/

/-- Twenty-six blocks are enough: `3 ^ 26` is less than a seventh of `2 ^ 44`. -/
private theorem pow_gap {μ : ℕ} (hμ : 3 ≤ μ) : 2 ^ 8 * 3 ^ (26 * μ) < 2 ^ (44 * μ) := by
  induction μ, hμ using Nat.le_induction with
  | base => norm_num
  | succ μ _ ih =>
    have h1 : 3 ^ (26 * (μ + 1)) = 3 ^ (26 * μ) * 3 ^ 26 := by rw [Nat.mul_succ, pow_add]
    have h2 : 2 ^ (44 * (μ + 1)) = 2 ^ (44 * μ) * 2 ^ 44 := by rw [Nat.mul_succ, pow_add]
    rw [h1, h2, ← mul_assoc]
    exact Nat.mul_lt_mul'' ih (by norm_num)

/-- **The counting hypothesis of the code**, at `26` blocks and distance
`6 μ + 6`. -/
theorem code_ineq {μ w : ℕ} (hμ : 3 ≤ μ) (hw : w ≤ 2 ^ (μ + 1)) :
    w ^ 2 * (2 + 1) ^ (26 * μ) < 2 ^ (26 * μ) * 2 ^ (26 * μ - (6 * μ + 6)) := by
  have h1 : w ^ 2 ≤ 2 ^ (2 * μ - 6) * 2 ^ 8 := by
    rw [← pow_add, show 2 * μ - 6 + 8 = (μ + 1) * 2 by omega, pow_mul]
    exact Nat.pow_le_pow_left hw 2
  have h2 : 2 ^ (26 * μ) * 2 ^ (26 * μ - (6 * μ + 6)) = 2 ^ (2 * μ - 6) * 2 ^ (44 * μ) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [h2]
  calc w ^ 2 * (2 + 1) ^ (26 * μ) ≤ 2 ^ (2 * μ - 6) * 2 ^ 8 * 3 ^ (26 * μ) :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ (2 * μ - 6) * (2 ^ 8 * 3 ^ (26 * μ)) := mul_assoc _ _ _
    _ < 2 ^ (2 * μ - 6) * 2 ^ (44 * μ) :=
        Nat.mul_lt_mul_of_pos_left (pow_gap hμ) (Nat.pow_pos (by decide))

/-- **The counting hypothesis of the weights**, at distance `6 μ + 6`. -/
theorem weight_ineq {μ w n : ℕ} (hw : w ≤ 2 ^ (μ + 1)) (hn : n < w) :
    n ^ 2 * w ^ 4 < 2 ^ (6 * μ + 6 + 1) := by
  have h1 : n ^ 2 * w ^ 4 ≤ w ^ 2 * w ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_lt hn) 2)
  have h2 : w ^ 2 * w ^ 4 ≤ 2 ^ (6 * μ + 6) := by
    rw [← pow_add, show 6 * μ + 6 = (μ + 1) * 6 by omega, pow_mul]
    exact Nat.pow_le_pow_left hw 6
  have h3 : 2 ^ (6 * μ + 6) < 2 ^ (6 * μ + 6 + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-! ### The seeds of a tuple -/

open Finset MinUnique

section Seeds

variable {A : Type} [LinearOrder A] [Finite A] {K : ℕ} [NeZero K] (μ : ℕ) (a₀ : A)

/-- A block, named by a number. -/
def fK (n : ℕ) : Fin K := ⟨n % K, Nat.mod_lt _ (NeZero.pos K)⟩

/-- The name of an element: the bits of its rank. -/
noncomputable def bin (a : A) (i' : ℕ) : Bool := (orank a).testBit i'

/-- **The seed of the code** a tuple carries: three elements for each block,
of which the bits below `μ` are read. -/
noncomputable def tauOf (x : Ix K → A) : Finset (ℕ × ℕ) :=
  (range K ×ˢ range (μ + (μ + 1))).filter fun p =>
    bit (el a₀ (p.2 % μ)) (x (.ts (fK p.1) (c3 (p.2 / μ)))) = true

/-- **The seed of the weights** a tuple carries: one element for each block. -/
noncomputable def seedOf (x : Ix K → A) : Finset ℕ :=
  (range (K * μ)).filter fun j => bit (el a₀ (j % μ)) (x (.xs (jb μ j))) = true

variable {μ a₀}

omit [NeZero K] in
/-- An element with prescribed bits below `μ`. -/
theorem exists_bits (hM : 2 ^ μ < Nat.card A) (P : ℕ → Bool) :
    ∃ e : A, ∀ r, r < μ → bit (el a₀ r) e = P r := by
  have hlt := Nat.ofBits_lt_two_pow fun r : Fin μ => P r
  have hμ : μ < Nat.card A := lt_trans Nat.lt_two_pow_self hM
  refine ⟨el a₀ (Nat.ofBits fun r : Fin μ => P r), fun r hr => ?_⟩
  rw [bit, orank_el (by omega), orank_el (by omega), Nat.testBit_ofBits_lt _ _ hr]

/-- **Every pair of seeds is carried by some tuple.** -/
theorem exists_tuple (hM : 2 ^ μ < Nat.card A) (hμ : 0 < μ) {τ : Finset (ℕ × ℕ)}
    (hτ : τ ⊆ range K ×ˢ range (μ + (μ + 1))) {s : Finset ℕ} (hs : s ⊆ range (K * μ)) :
    ∃ x : Ix K → A, tauOf μ a₀ x = τ ∧ seedOf μ a₀ x = s := by
  choose f hf using fun J : Fin K =>
    exists_bits (a₀ := a₀) hM fun r => decide (J.val * μ + r ∈ s)
  choose g hg using fun Jc : Fin K × Fin 3 =>
    exists_bits (a₀ := a₀) hM fun r => decide ((Jc.1.val, Jc.2.val * μ + r) ∈ τ)
  refine ⟨fun
    | .xs J => f J
    | .ts J c => g (J, c)
    | _ => a₀, ?_, ?_⟩
  · ext ⟨J, q⟩
    rw [tauOf, mem_filter]
    constructor
    · rintro ⟨hm, hb⟩
      obtain ⟨hJ, hq⟩ := mem_product.mp hm
      have hJ' := mem_range.mp hJ
      have hq' := mem_range.mp hq
      have hb' := (hg (fK J, c3 (q / μ)) (q % μ) (Nat.mod_lt _ hμ)).symm.trans hb
      have hmem := of_decide_eq_true hb'
      have h1 : (fK (K := K) J).val = J := Nat.mod_eq_of_lt hJ'
      have h2 : (c3 (q / μ)).val = q / μ :=
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by nlinarith))
      have h3 : q / μ * μ + q % μ = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q μ
      simp only [h1, h2, h3] at hmem
      exact hmem
    · intro hm
      have hm' := hτ hm
      obtain ⟨hJ, hq⟩ := mem_product.mp hm'
      have hJ' := mem_range.mp hJ
      have hq' := mem_range.mp hq
      refine ⟨hm', (hg (fK J, c3 (q / μ)) (q % μ) (Nat.mod_lt _ hμ)).trans (decide_eq_true ?_)⟩
      have h1 : (fK (K := K) J).val = J := Nat.mod_eq_of_lt hJ'
      have h2 : (c3 (q / μ)).val = q / μ :=
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by nlinarith))
      have h3 : q / μ * μ + q % μ = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q μ
      simp only [h1, h2, h3]
      exact hm
  · ext j
    rw [seedOf, mem_filter]
    have h3 : j / μ * μ + j % μ = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j μ
    constructor
    · rintro ⟨hm, hb⟩
      have hj := mem_range.mp hm
      have hb' := (hf (jb μ j) (j % μ) (Nat.mod_lt _ hμ)).symm.trans hb
      have hmem := of_decide_eq_true hb'
      rw [jb_val hj, h3] at hmem
      exact hmem
    · intro hm
      have hj := mem_range.mp (hs hm)
      refine ⟨hs hm, (hf (jb μ j) (j % μ) (Nat.mod_lt _ hμ)).trans (decide_eq_true ?_)⟩
      rw [jb_val hj, h3]
      exact hm

/-- **The parity the graph walks is the count of the code.** -/
theorem pcount_eq (hM : 2 ^ μ < Nat.card A) (x : Ix K → A) (v : A) (J : Fin K) {i : A}
    (hi : orank i < μ) :
    pcount μ a₀ x v J i (μ + 1) = csum (μ + 1) (tauOf μ a₀ x) (bin v) J.val (orank i) := by
  have hμ : μ < Nat.card A := lt_trans Nat.lt_two_pow_self hM
  rw [pcount, csum]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  refine if_congr ?_ rfl rfl
  have hK : (fK (K := K) J.val) = J := Fin.ext (Nat.mod_eq_of_lt J.isLt)
  have hb : bit (el a₀ t) v = bin v t := by rw [bit, bin, orank_el (by omega)]
  rw [pterm, Bool.and_eq_true, hb, tauOf, mem_filter, mem_product, mem_range, mem_range]
  simp only [hK]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨J.isLt, by omega⟩, h1⟩, h2⟩
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨h1, h2⟩

/-- **The bit of a segment is the bit of the codeword, against the seed.** -/
theorem segBit_eq (hM : 2 ^ μ < Nat.card A) (hμ : 0 < μ) (x : Ix K → A) (v : A) {j : ℕ}
    (hj : j < K * μ) :
    segBit μ a₀ x v (jb μ j) (el a₀ (j % μ)) =
      (code (μ + 1) μ (tauOf μ a₀ x) bin v j && seedFn (seedOf μ a₀ x) j) := by
  have hlt := Nat.mod_lt j hμ
  have hN : μ < Nat.card A := lt_trans Nat.lt_two_pow_self hM
  have hr : orank (el a₀ (j % μ) : A) = j % μ := orank_el (by omega)
  rw [segBit, pcount_eq hM x v _ (by rw [hr]; exact hlt), hr, jb_val hj, code, codeBit, seedFn]
  congr 1
  have hmem : j ∈ seedOf μ a₀ x ↔ bit (el a₀ (j % μ)) (x (.xs (jb μ j))) = true := by
    rw [seedOf, mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  cases hb : bit (el a₀ (j % μ)) (x (.xs (jb μ j))) <;> simp [hmem, hb]

/-- **The length of a chain is the weight of its vertex**, up to a number
that depends on nothing. -/
theorem gLen_eq (hM : 2 ^ μ < Nat.card A) (hμ : 0 < μ) (x : Ix K → A) (v kk : A) :
    gLen μ a₀ x v kk =
      rho 8 (K * μ) (code (μ + 1) μ (tauOf μ a₀ x) bin) (seedFn (seedOf μ a₀ x)) v (orank kk) +
        K * μ * (μ + 2) := by
  have hN : μ < Nat.card A := lt_trans Nat.lt_two_pow_self hM
  rw [gLen, rho, val, num, mul_sum]
  have hterm : ∀ j ∈ range (K * μ), segLen μ a₀ x v kk (jb μ j) (el a₀ (j % μ)) =
      (8 ^ multiplicity 2 (orank kk) *
        if (code (μ + 1) μ (tauOf μ a₀ x) bin v j && seedFn (seedOf μ a₀ x) j) = true
          then 8 ^ j else 0) + (μ + 2) := by
    intro j hj
    have hj' := mem_range.mp hj
    have hlt := Nat.mod_lt j hμ
    have hr : orank (el a₀ (j % μ) : A) = j % μ := orank_el (by omega)
    have h3 : j / μ * μ + j % μ = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j μ
    rw [segLen, segBit_eq hM hμ x v hj', hr, jb_val hj', h3]
    split_ifs
    · rw [pow_add]
      ring
    · ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, card_range, smul_eq_mul]

omit [NeZero K] in
/-- Distinct elements have names that differ below `μ + 1`. -/
theorem bin_ne (hM' : Nat.card A ≤ 2 ^ (μ + 1)) (u v : A) (h : u ≠ v) :
    ∃ i' < μ + 1, bin u i' ≠ bin v i' := by
  by_contra hno
  push Not at hno
  refine h (orank_inj (Nat.eq_of_testBit_eq fun i' => ?_))
  rcases Nat.lt_or_ge i' (μ + 1) with hi | hi
  · exact hno i' hi
  · have hb : ∀ a : A, (orank a).testBit i' = false := fun a =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (orank_lt_card a)
        (le_trans hM' (Nat.pow_le_pow_right (by decide) hi)))
    rw [hb u, hb v]

end Seeds

/-! ### Some tuple of seeds isolates -/

section Main

variable {A : Type} [LinearOrder A] [Finite A] {μ : ℕ} {a₀ : A} {Ed : A → A → Prop}

/-- **Some tuple of seeds makes the graph min-unique** from the entry of every
vertex in the first layer. -/
theorem exists_seed (hbot : ∀ a : A, a₀ ≤ a) (hμ : 3 ≤ μ) (hM : 2 ^ μ < Nat.card A)
    (hM' : Nat.card A ≤ 2 ^ (μ + 1)) :
    ∃ x : Ix 26 → A, ∀ a, MinUniqueFrom (GE μ a₀ Ed) (ent a₀ x a 0) := by
  let := Fintype.ofFinite A
  have hcard : Fintype.card A = Nat.card A := (Nat.card_eq_fintype_card).symm
  have hpos : 0 < Nat.card A := lt_of_le_of_lt (Nat.zero_le _) hM
  obtain ⟨τ, hτ, s, hs, hiso⟩ := exists_code_minIsolating (μ + 1) μ (b := 8) (K := 26)
    (k := 6 * μ + 6) (a := 2) (n := Nat.card A - 1) (by norm_num) (Eu Ed) (bin (A := A))
    (bin_ne hM') (by norm_num) (by rw [hcard]; exact code_ineq hμ hM')
    (by rw [hcard]; exact weight_ineq hM' (by omega))
  obtain ⟨x, rfl, rfl⟩ := exists_tuple (a₀ := a₀) hM (by omega) hτ hs
  refine ⟨x, fun a => (draws Ed x hbot (by omega) hM).minUniqueFrom ?_⟩
  refine minUniqueFrom_chain hiso (fun _ _ _ h => h.1) (fun _ => 26 * μ * (μ + 2))
    (fun c k _ hk => ?_) a
  rw [gLen_eq hM (by omega), orank_el (by omega)]

omit [Finite A] in
/-- A walk of the graph moves along the digraph. -/
theorem reflTransGen_of_steps {n : ℕ} {u w : GV A 26} (h : Steps (GE μ a₀ Ed) n u w) :
    Relation.ReflTransGen Ed (u.2 .v) (w.2 .v) := by
  induction n generalizing u with
  | zero =>
    obtain rfl : u = w := h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    obtain ⟨y, hy, hrest⟩ := h
    rcases v_edge u y hy with he | he
    · rw [← he]
      exact ih hrest
    · exact Relation.ReflTransGen.head he (ih hrest)

omit [LinearOrder A] [Finite A] in
/-- A walk of the digraph, padded by self-loops to a given length. -/
theorem exists_padded {d n : ℕ} {a c : A} (h : Steps Ed d a c) (hd : d ≤ n) :
    ∃ p : ℕ → A, p 0 = a ∧ p n = c ∧ ∀ k, k < n → Ed (p k) (p (k + 1)) ∨ p (k + 1) = p k := by
  induction n generalizing d a with
  | zero =>
    obtain rfl : d = 0 := by omega
    obtain rfl : a = c := h
    exact ⟨fun _ => a, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    cases d with
    | zero =>
      obtain rfl : a = c := h
      exact ⟨fun _ => a, rfl, rfl, fun _ _ => Or.inr rfl⟩
    | succ d =>
      obtain ⟨y, hy, hrest⟩ := h
      obtain ⟨p, hp0, hpn, hp⟩ := ih hrest (by omega)
      refine ⟨fun k => Nat.casesOn k a fun k => p k, rfl, hpn, fun k hk => ?_⟩
      cases k with
      | zero => exact Or.inl (show Ed a (p 0) from hp0.symm ▸ hy)
      | succ k => exact hp k (by omega)

/-- **The reduction is correct on the graph**: some marked vertex of the
digraph reaches a marked one exactly when, from the entry of some marked
vertex in the first layer, at some tuple of seeds, the graph is min-unique and
reaches the copy of a marked vertex. -/
theorem exists_good_iff (hbot : ∀ a : A, a₀ ≤ a) (hμ : 3 ≤ μ) (hM : 2 ^ μ < Nat.card A)
    (hM' : Nat.card A ≤ 2 ^ (μ + 1)) (S T : A → Prop) :
    (∃ u : GV A 26, Good (GE μ a₀ Ed) (fun u => ∃ x a, S a ∧ u = ent a₀ x a 0)
        (fun u => T (u.2 .v)) u) ↔
      ∃ a c, S a ∧ T c ∧ Relation.ReflTransGen Ed a c := by
  constructor
  · rintro ⟨u, ⟨x, a, ha, rfl⟩, -, t, ht, n, hn⟩
    exact ⟨a, _, ha, ht, reflTransGen_of_steps hn⟩
  · rintro ⟨a, c, ha, hc, hac⟩
    obtain ⟨x, hx⟩ := exists_seed (Ed := Ed) hbot hμ hM hM'
    have hreach : Reach Ed a c := reach_iff_reflTransGen.mpr hac
    have hdist : dist Ed a c + 1 ≤ Nat.card A :=
      le_trans (succ_le_ncard_ball (hreach.sphere_nonempty (le_refl _))) (Set.ncard_le_card _)
    obtain ⟨p, hp0, hpn, hp⟩ := exists_padded hreach.steps
      (show dist Ed a c ≤ Nat.card A - 1 by omega)
    refine ⟨ent a₀ x a 0, ⟨x, a, ha, rfl⟩, hx a, ent a₀ x c (Nat.card A - 1), hc, ?_⟩
    rw [(draws Ed x hbot (by omega) hM).reach_ent_iff (le_refl _), reach_chain_iff]
    exact ⟨p, hp0, hpn, fun k _ hk => ⟨hk, hp k hk⟩⟩

end Main

end Gadget

end Isolation

end DescriptiveComplexity
