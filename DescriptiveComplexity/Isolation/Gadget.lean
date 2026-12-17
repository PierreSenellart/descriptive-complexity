/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Counter
public import DescriptiveComplexity.Isolation.Code
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Lattice
import all DescriptiveComplexity.OrderWalk

/-!
# The graph that draws the weighted unrolling of a digraph

Given a digraph on a finite linear order `A`, this file defines a graph on
tagged tuples of elements of `A` – `DescriptiveComplexity.Isolation.Gadget.GE` –
that draws (`DescriptiveComplexity.Isolation.Draws`) the chains of the
unrolling of the digraph, with self-loops, a vertex of the unrolling being a
chain as long as its weight under the isolation theorem. The weights depend
on a seed and on the seed of a code; both are coordinates of the tuples, which
no edge changes, so the graph is one copy of the construction per pair of
seeds.

A vertex carries the name `v` and the layer `k` of the vertex of the unrolling
whose chain it is on, and its place on the chain. The chain is made of
*segments*, one per position `(J, i)` of the code, `J < K` and `i` of rank
below `μ`. A segment first computes the code bit of `v` at its position – the
parity of a window of the seed of the code against the bits of `v`, one bit
per step, whatever the outcome – and then, when that bit and the bit of the
seed are both set, runs a counter (`DescriptiveComplexity.Isolation.Ctr`) of
`8 ^ (J μ + i + ν₂ k)` tuples. Its length is therefore `μ + 2` edges, plus that
power of eight when the bit is set.

Everything is stated on ranks: this file contains no formula. Coordinates a
place does not use are written with the least element `a₀`, and nothing is
asked of the tuples that are not on a chain.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

namespace Gadget

open MinUnique

/-- The coordinates of a vertex: the seed of the weights and the seed of the
code, the name and the layer, the position inside a block, the index and the
pointer of the parity loop, and the counter. -/
inductive Ix (K : ℕ) where
  | xs (J : Fin K)
  | ts (J : Fin K) (c : Fin 3)
  | v
  | k
  | i
  | i'
  | r
  | ct (p : Fin (3 * K + 3 + 3))

/-- The places of a chain: in the parity loop of a block, with the element of
the code seed the pointer is in and the parity so far; in the counter of a
block; at the exit. -/
inductive Tag (K : ℕ) where
  | par (J : Fin K) (c : Fin 3) (b : Bool)
  | cnt (J : Fin K)
  | exit

instance (K : ℕ) : Finite (Ix K) :=
  Finite.of_injective
    (fun ix : Ix K => (match ix with
      | .xs J => Sum.inl J
      | .ts J c => Sum.inr (Sum.inl (J, c))
      | .v => Sum.inr (Sum.inr (Sum.inl 0))
      | .k => Sum.inr (Sum.inr (Sum.inl 1))
      | .i => Sum.inr (Sum.inr (Sum.inl 2))
      | .i' => Sum.inr (Sum.inr (Sum.inl 3))
      | .r => Sum.inr (Sum.inr (Sum.inl 4))
      | .ct p => Sum.inr (Sum.inr (Sum.inr p)) :
        Fin K ⊕ (Fin K × Fin 3) ⊕ Fin 5 ⊕ Fin (3 * K + 3 + 3)))
    (by intro a b h; cases a <;> cases b <;> simp_all)

instance (K : ℕ) : Finite (Tag K) :=
  Finite.of_injective
    (fun t : Tag K => (match t with
      | .par J c b => Sum.inl (J, c, b)
      | .cnt J => Sum.inr (Sum.inl J)
      | .exit => Sum.inr (Sum.inr ()) : (Fin K × Fin 3 × Bool) ⊕ Fin K ⊕ Unit))
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- A vertex: a place and a tuple. -/
abbrev GV (A : Type) (K : ℕ) : Type := Tag K × (Ix K → A)

variable {A : Type} [LinearOrder A] {K : ℕ}

/-- The bit of the rank of `x` at the index the rank of `i`. -/
noncomputable def bit (i x : A) : Bool := (orank x).testBit (orank i)

/-- A tuple with the seeds of `x` and the other coordinates as given. -/
def put (x : Ix K → A) (v k i i' r : A) (cs : Fin (3 * K + 3 + 3) → A) : Ix K → A
  | .xs J => x (.xs J)
  | .ts J c => x (.ts J c)
  | .v => v
  | .k => k
  | .i => i
  | .i' => i'
  | .r => r
  | .ct p => cs p

omit [LinearOrder A] in
theorem put_put (x : Ix K → A) (v k i i' r : A) (cs : Fin (3 * K + 3 + 3) → A)
    (v₂ k₂ i₂ i'₂ r₂ : A) (cs₂ : Fin (3 * K + 3 + 3) → A) :
    put (put x v k i i' r cs) v₂ k₂ i₂ i'₂ r₂ cs₂ = put x v₂ k₂ i₂ i'₂ r₂ cs₂ := by
  funext j
  cases j <;> rfl

variable (μ : ℕ)

/-- **The bounds of the counter** of block `J` at a position of rank `ri` and
a layer of 2-adic valuation `ν`: three coordinates below `2 ^ μ` for each
earlier block, three below `2 ^ ri`, three below `2 ^ ν`. -/
def bd (J : Fin K) (ri ν : ℕ) : Fin (3 * K + 3 + 3) → ℕ :=
  Fin.addCases
    (Fin.addCases (fun p : Fin (3 * K) => if p.val < 3 * J.val then 2 ^ μ else 1)
      fun _ : Fin 3 => 2 ^ ri)
    fun _ : Fin 3 => 2 ^ ν

variable (a₀ : A)

/-- **Leaving a segment**: for the next position of the block, the first
position of the next block, or the exit. -/
def Next (x : Ix K → A) (J : Fin K) (w : GV A K) : Prop :=
  (∃ i₂, orank i₂ = orank (x .i) + 1 ∧ orank i₂ < μ ∧
      w = (.par J 0 false, put x (x .v) (x .k) i₂ a₀ i₂ fun _ => a₀)) ∨
    (orank (x .i) + 1 = μ ∧ ∃ J₂ : Fin K, J₂.val = J.val + 1 ∧
      w = (.par J₂ 0 false, put x (x .v) (x .k) a₀ a₀ a₀ fun _ => a₀)) ∨
    (orank (x .i) + 1 = μ ∧ J.val + 1 = K ∧
      w = (.exit, put x (x .v) (x .k) a₀ a₀ a₀ fun _ => a₀))

variable [Finite A] [NeZero K] (Ed : A → A → Prop)

/-- **The edges.** In the parity loop: one more bit, or, at its end, into the
counter when the bit of the code and the bit of the seed are set, and out of
the segment otherwise. In the counter: to the tuple that covers the current
one, or out of the segment from the greatest. At the exit: to the first place
of the chain of a successor, or of the same vertex, in the next layer. -/
def GE (u w : GV A K) : Prop :=
  match u.1 with
  | .par J c b =>
    (orank (u.2 .i') < μ + 1 ∧ ∃ (i₂ r₂ : A) (c₂ : Fin 3), orank i₂ = orank (u.2 .i') + 1 ∧
        ((orank (u.2 .r) + 1 < μ ∧ c₂ = c ∧ orank r₂ = orank (u.2 .r) + 1) ∨
          (orank (u.2 .r) + 1 = μ ∧ c₂.val = c.val + 1 ∧ orank r₂ = 0)) ∧
        w = (.par J c₂ (b ^^ (bit (u.2 .r) (u.2 (.ts J c)) && bit (u.2 .i') (u.2 .v))),
          put u.2 (u.2 .v) (u.2 .k) (u.2 .i) i₂ r₂ fun _ => a₀)) ∨
    (orank (u.2 .i') = μ + 1 ∧ (b && bit (u.2 .i) (u.2 (.xs J))) = true ∧
        w = (.cnt J, put u.2 (u.2 .v) (u.2 .k) (u.2 .i) a₀ a₀ fun _ => a₀)) ∨
    (orank (u.2 .i') = μ + 1 ∧ (b && bit (u.2 .i) (u.2 (.xs J))) = false ∧ Next μ a₀ u.2 J w)
  | .cnt J =>
    ∃ t : Ctr A (bd μ J (orank (u.2 .i)) (multiplicity 2 (orank (u.2 .k)))),
      (fun p => u.2 (.ct p)) = ofLex t.val ∧
      ((∃ t', t ⋖ t' ∧ w = (.cnt J, put u.2 (u.2 .v) (u.2 .k) (u.2 .i) a₀ a₀ (ofLex t'.val))) ∨
        ((∀ c, c ≤ t) ∧ Next μ a₀ u.2 J w))
  | .exit =>
    ∃ k' v', orank k' = orank (u.2 .k) + 1 ∧ (Ed (u.2 .v) v' ∨ v' = u.2 .v) ∧
      w = (.par 0 0 false, put u.2 v' k' a₀ a₀ a₀ fun _ => a₀)

/-- The label of a vertex: its name and the rank of its layer. -/
noncomputable def lab (u : GV A K) : A × ℕ := (u.2 .v, orank (u.2 .k))

variable {μ a₀ Ed}

omit [Finite A] [NeZero K] in
theorem lab_next {x : Ix K → A} {J : Fin K} {w : GV A K} (h : Next μ a₀ x J w) :
    lab w = (x .v, orank (x .k)) := by
  rcases h with ⟨i₂, -, -, rfl⟩ | ⟨-, J₂, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

omit [Finite A] in
/-- An edge keeps the label or raises the layer. -/
theorem lab_edge (u w : GV A K) (h : GE μ a₀ Ed u w) :
    lab w = lab u ∨ (lab w).2 = (lab u).2 + 1 := by
  obtain ⟨t, x⟩ := u
  cases t with
  | par J c b =>
    rcases h with ⟨-, i₂, r₂, c₂, -, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, h⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl (lab_next h)
  | cnt J =>
    obtain ⟨t, -, ⟨t', -, rfl⟩ | ⟨-, h⟩⟩ := h
    · exact Or.inl rfl
    · exact Or.inl (lab_next h)
  | exit =>
    obtain ⟨k', v', hk, -, rfl⟩ := h
    exact Or.inr hk

omit [Finite A] in
/-- An edge keeps the vertex of the digraph or follows an edge of it. -/
theorem v_edge (u w : GV A K) (h : GE μ a₀ Ed u w) :
    w.2 .v = u.2 .v ∨ Ed (u.2 .v) (w.2 .v) := by
  obtain ⟨t, x⟩ := u
  cases t with
  | par J c b =>
    rcases h with ⟨-, i₂, r₂, c₂, -, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, h⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl (congrArg Prod.fst (lab_next h))
  | cnt J =>
    obtain ⟨t, -, ⟨t', -, rfl⟩ | ⟨-, h⟩⟩ := h
    · exact Or.inl rfl
    · exact Or.inl (congrArg Prod.fst (lab_next h))
  | exit =>
    obtain ⟨k', v', -, hv, rfl⟩ := h
    exact hv.symm

/-! ### Walks made of pieces -/

section Pieces

variable {V : Type} {R : V → V → Prop}

/-- Consecutive steps add up. -/
theorem steps_chain_of (f : ℕ → V) {n : ℕ} (h : ∀ t, t < n → R (f t) (f (t + 1))) :
    Steps R n (f 0) (f n) := by
  induction n with
  | zero => exact (rfl : f 0 = f 0)
  | succ n ih => exact (ih fun t ht => h t (by omega)).tail (h n (by omega))

/-- Consecutive walks add up. -/
theorem steps_sum_of (f : ℕ → V) (l : ℕ → ℕ) {n : ℕ}
    (h : ∀ j, j < n → Steps R (l j) (f j) (f (j + 1))) :
    Steps R (∑ j ∈ Finset.range n, l j) (f 0) (f n) := by
  induction n with
  | zero => exact (rfl : f 0 = f 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun j hj => h j (by omega)).trans (h n (by omega))

end Pieces

/-! ### Elements named by their rank -/

section El

variable (a₀)

open Classical in
/-- The element of a given rank, and `a₀` when there is none. -/
noncomputable def el (n : ℕ) : A :=
  if h : ∃ x : A, orank x = n then h.choose else a₀

variable {a₀}

theorem orank_el {n : ℕ} (h : n < Nat.card A) : orank (el a₀ n) = n := by
  have hex : ∃ x : A, orank x = n := exists_orank_eq h
  simp only [el, hex, ↓reduceDIte]
  exact hex.choose_spec

theorem el_orank (x : A) : el a₀ (orank x) = x :=
  orank_inj (orank_el (orank_lt_card x))

theorem eq_el {x : A} {n : ℕ} (h : orank x = n) : x = el a₀ n := by
  rw [← h, el_orank]

theorem el_zero (hbot : ∀ a : A, a₀ ≤ a) : el a₀ 0 = a₀ := by
  rw [← orank_eq_zero hbot, el_orank]

end El

/-! ### The places of a chain -/

section Places

variable (μ a₀) (x : Ix K → A) (v kk : A)

/-- The first place of the segment of block `J` at the position `i`. -/
def segSt (J : Fin K) (i : A) : GV A K :=
  (.par J 0 false, put x v kk i a₀ i fun _ => a₀)

/-- The exit. -/
def exitSt : GV A K :=
  (.exit, put x v kk a₀ a₀ a₀ fun _ => a₀)

open Classical in
/-- The place a segment is left for. -/
noncomputable def nxtSt (J : Fin K) (i : A) : GV A K :=
  if orank i + 1 < μ then segSt a₀ x v kk J (el a₀ (orank i + 1))
  else if h : J.val + 1 < K then segSt a₀ x v kk ⟨J.val + 1, h⟩ a₀
  else exitSt a₀ x v kk

variable {μ a₀ x v kk}

omit [NeZero K] in
/-- **Leaving a segment leads to one place.** -/
theorem next_iff {J : Fin K} {i i' r : A} {cs : Fin (3 * K + 3 + 3) → A} (hi : orank i < μ)
    (hμ : μ < Nat.card A) (w : GV A K) :
    Next μ a₀ (put x v kk i i' r cs) J w ↔ w = nxtSt μ a₀ x v kk J i := by
  have hv : (put x v kk i i' r cs) .v = v := rfl
  have hk : (put x v kk i i' r cs) .k = kk := rfl
  have hii : (put x v kk i i' r cs) .i = i := rfl
  rw [Next, hv, hk, hii]
  simp only [put_put]
  rw [nxtSt]
  by_cases h1 : orank i + 1 < μ
  · simp only [h1, ↓reduceIte]
    constructor
    · rintro (⟨i₂, hi₂, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · rw [eq_el hi₂]
        rfl
      · omega
      · omega
    · rintro rfl
      have he : orank (el a₀ (orank i + 1)) = orank i + 1 := orank_el (by omega)
      exact Or.inl ⟨_, he, lt_of_eq_of_lt he h1, rfl⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : J.val + 1 < K
    · simp only [h2, ↓reduceDIte]
      constructor
      · rintro (⟨i₂, hi₂, hlt, -⟩ | ⟨-, J₂, hJ, rfl⟩ | ⟨-, h, -⟩)
        · omega
        · rw [show J₂ = ⟨J.val + 1, h2⟩ from Fin.ext hJ]
          rfl
        · omega
      · rintro rfl
        exact Or.inr (Or.inl ⟨by omega, ⟨J.val + 1, h2⟩, rfl, rfl⟩)
    · simp only [h2, ↓reduceDIte]
      constructor
      · rintro (⟨i₂, hi₂, hlt, -⟩ | ⟨-, J₂, hJ, -⟩ | ⟨-, -, rfl⟩)
        · omega
        · have := J₂.isLt
          omega
        · rfl
      · rintro rfl
        exact Or.inr (Or.inr ⟨by omega, by have := J.isLt; omega, rfl⟩)

end Places

/-! ### The edges, place by place -/

section Unfold

omit [Finite A] in
theorem ge_par (J : Fin K) (c : Fin 3) (b : Bool) (y : Ix K → A) (w : GV A K) :
    GE μ a₀ Ed (.par J c b, y) w ↔
      (orank (y .i') < μ + 1 ∧ ∃ (i₂ r₂ : A) (c₂ : Fin 3), orank i₂ = orank (y .i') + 1 ∧
          ((orank (y .r) + 1 < μ ∧ c₂ = c ∧ orank r₂ = orank (y .r) + 1) ∨
            (orank (y .r) + 1 = μ ∧ c₂.val = c.val + 1 ∧ orank r₂ = 0)) ∧
          w = (.par J c₂ (b ^^ (bit (y .r) (y (.ts J c)) && bit (y .i') (y .v))),
            put y (y .v) (y .k) (y .i) i₂ r₂ fun _ => a₀)) ∨
      (orank (y .i') = μ + 1 ∧ (b && bit (y .i) (y (.xs J))) = true ∧
          w = (.cnt J, put y (y .v) (y .k) (y .i) a₀ a₀ fun _ => a₀)) ∨
      (orank (y .i') = μ + 1 ∧ (b && bit (y .i) (y (.xs J))) = false ∧ Next μ a₀ y J w) :=
  Iff.rfl

omit [Finite A] in
theorem ge_cnt (J : Fin K) (y : Ix K → A) (w : GV A K) :
    GE μ a₀ Ed (.cnt J, y) w ↔
      ∃ t : Ctr A (bd μ J (orank (y .i)) (multiplicity 2 (orank (y .k)))),
        (fun p => y (.ct p)) = ofLex t.val ∧
        ((∃ t', t ⋖ t' ∧ w = (.cnt J, put y (y .v) (y .k) (y .i) a₀ a₀ (ofLex t'.val))) ∨
          ((∀ c, c ≤ t) ∧ Next μ a₀ y J w)) :=
  Iff.rfl

omit [Finite A] in
theorem ge_exit (y : Ix K → A) (w : GV A K) :
    GE μ a₀ Ed (.exit, y) w ↔
      ∃ k' v', orank k' = orank (y .k) + 1 ∧ (Ed (y .v) v' ∨ v' = y .v) ∧
        w = (.par 0 0 false, put y v' k' a₀ a₀ a₀ fun _ => a₀) :=
  Iff.rfl

end Unfold

/-! ### The parity loop -/

section Parity

/-- An element of the code seed, named by a number. -/
def c3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

/-- Adding a bit flips the parity when the bit is set. -/
theorem parity_add (n : ℕ) (c : Bool) :
    decide ((n + if c then 1 else 0) % 2 = 1) = (decide (n % 2 = 1) ^^ c) := by
  cases c
  · simp
  · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

/-- The pointer into the code seed, advanced. -/
theorem ptr_succ {μ s : ℕ} (hμ : 0 < μ) :
    (s % μ + 1 < μ ∧ (s + 1) / μ = s / μ ∧ (s + 1) % μ = s % μ + 1) ∨
      (s % μ + 1 = μ ∧ (s + 1) / μ = s / μ + 1 ∧ (s + 1) % μ = 0) := by
  have hdm := Nat.div_add_mod s μ
  have hlt := Nat.mod_lt s hμ
  rcases Nat.lt_or_ge (s % μ + 1) μ with h | h
  · refine Or.inl ⟨h, ?_, ?_⟩
    · rw [← hdm, Nat.add_assoc, Nat.mul_add_div hμ, Nat.div_eq_of_lt h, Nat.add_zero,
        Nat.mul_add_div hμ, Nat.div_eq_of_lt hlt, Nat.add_zero]
    · rw [← hdm, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt]
  · have he : s % μ + 1 = μ := by omega
    have hs : s + 1 = μ * (s / μ + 1) := by
      rw [Nat.mul_succ]
      linarith
    refine Or.inr ⟨he, ?_, ?_⟩
    · rw [hs, Nat.mul_div_cancel_left _ hμ]
    · rw [hs, Nat.mul_mod_right]

variable (μ a₀) (x : Ix K → A) (v kk : A) (J : Fin K) (i : A)

/-- A term of the parity: the bit of the code seed at the pointer, against the
bit of the name. -/
noncomputable def pterm (t : ℕ) : Bool :=
  bit (el a₀ ((orank i + t) % μ)) (x (.ts J (c3 ((orank i + t) / μ)))) && bit (el a₀ t) v

/-- The number of terms set among the first `t`. -/
noncomputable def pcount (t : ℕ) : ℕ :=
  ∑ t' ∈ Finset.range t, if pterm μ a₀ x v J i t' then 1 else 0

/-- The place of the parity loop after `t` bits. -/
noncomputable def parSt (t : ℕ) : GV A K :=
  (.par J (c3 ((orank i + t) / μ)) (decide (pcount μ a₀ x v J i t % 2 = 1)),
    put x v kk i (el a₀ t) (el a₀ ((orank i + t) % μ)) fun _ => a₀)

variable {μ a₀ x v kk J i}

/-- **A step of the parity loop**, and the only edge out of its place. -/
theorem ge_parSt (hi : orank i < μ) (hN : μ + 1 < Nat.card A) {t : ℕ} (ht : t < μ + 1)
    (w : GV A K) :
    GE μ a₀ Ed (parSt μ a₀ x v kk J i t) w ↔ w = parSt μ a₀ x v kk J i (t + 1) := by
  have hμ : 0 < μ := by omega
  have h1 : orank (el a₀ t : A) = t := orank_el (by omega)
  have hlt := Nat.mod_lt (orank i + t) hμ
  have h2 : orank (el a₀ ((orank i + t) % μ) : A) = (orank i + t) % μ := orank_el (by omega)
  have hq : (orank i + t) / μ < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hc : (c3 ((orank i + t) / μ)).val = (orank i + t) / μ := Nat.mod_eq_of_lt (by omega)
  have hb : (decide (pcount μ a₀ x v J i t % 2 = 1) ^^ pterm μ a₀ x v J i t) =
      decide (pcount μ a₀ x v J i (t + 1) % 2 = 1) := by
    have hsucc : pcount μ a₀ x v J i (t + 1) =
        pcount μ a₀ x v J i t + if pterm μ a₀ x v J i t then 1 else 0 :=
      Finset.sum_range_succ _ _
    rw [hsucc, parity_add]
  have hnext := ptr_succ (s := orank i + t) hμ
  rw [parSt, ge_par]
  constructor
  · rintro (⟨-, i₂, r₂, c₂, hi₂, hp, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · have hi₂' : i₂ = el a₀ (t + 1) := eq_el (hi₂.trans (congrArg (· + 1) h1))
      have hcr : c₂ = c3 ((orank i + t + 1) / μ) ∧ r₂ = el a₀ ((orank i + t + 1) % μ) := by
        rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩
        · have hp1' : (orank i + t) % μ + 1 < μ := h2 ▸ hp1
          rcases hnext with ⟨-, hn2, hn3⟩ | ⟨hn1, -⟩
          · exact ⟨by rw [hp2, hn2], eq_el (by rw [hn3, ← h2]; exact hp3)⟩
          · omega
        · have hp1' : (orank i + t) % μ + 1 = μ := h2 ▸ hp1
          rcases hnext with ⟨hn1, -⟩ | ⟨-, hn2, hn3⟩
          · omega
          · refine ⟨Fin.ext ?_, eq_el (by rw [hn3]; exact hp3)⟩
            rw [hp2, hc, hn2]
            exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hi₂', hcr.1, hcr.2, parSt]
      exact Prod.ext (congrArg (Tag.par J _) hb) (put_put ..)
    · have : t = μ + 1 := h1.symm.trans h
      omega
    · have : t = μ + 1 := h1.symm.trans h
      omega
  · rintro rfl
    refine Or.inl ⟨lt_of_eq_of_lt h1 ht, el a₀ (t + 1), el a₀ ((orank i + t + 1) % μ),
      c3 ((orank i + t + 1) / μ), ?_, ?_, ?_⟩
    · exact (orank_el (by omega)).trans (congrArg (· + 1) h1.symm)
    · have h3 : orank (el a₀ ((orank i + t + 1) % μ) : A) = (orank i + t + 1) % μ :=
        orank_el (by have := Nat.mod_lt (orank i + t + 1) hμ; omega)
      rcases hnext with ⟨hn1, hn2, hn3⟩ | ⟨hn1, hn2, hn3⟩
      · exact Or.inl ⟨lt_of_eq_of_lt (congrArg (· + 1) h2) hn1, by rw [hn2],
          h3.trans (hn3.trans (congrArg (· + 1) h2.symm))⟩
      · refine Or.inr ⟨(congrArg (· + 1) h2).trans hn1, ?_, h3.trans hn3⟩
        rw [hc, hn2]
        exact Nat.mod_eq_of_lt (by omega)
    · rw [parSt]
      exact Prod.ext (congrArg (Tag.par J _) hb.symm) (put_put ..).symm

omit [NeZero K] in
/-- The parity loop starts at the first place of its segment. -/
theorem parSt_zero (hbot : ∀ a : A, a₀ ≤ a) (hi : orank i < μ) :
    parSt μ a₀ x v kk J i 0 = segSt a₀ x v kk J i := by
  rw [parSt, segSt, Nat.add_zero, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, el_zero hbot,
    el_orank]
  rfl

/-- **The parity loop**: `μ + 1` steps without a choice. -/
theorem steps_parSt (hbot : ∀ a : A, a₀ ≤ a) (hi : orank i < μ) (hN : μ + 1 < Nat.card A) :
    Steps (Only (GE μ a₀ Ed)) (μ + 1) (segSt a₀ x v kk J i)
      (parSt μ a₀ x v kk J i (μ + 1)) := by
  rw [← parSt_zero hbot hi]
  refine steps_chain_of (fun t => parSt μ a₀ x v kk J i t) fun t ht => ?_
  exact ⟨(ge_parSt hi hN ht _).mpr rfl, fun w hw => (ge_parSt hi hN ht w).mp hw⟩

end Parity

/-! ### The counter -/

section Count

/-- A product of bounds that are `B` below `c` and `1` from `c` on. -/
theorem prod_ite_lt (B : ℕ) {n c : ℕ} (hc : c ≤ n) :
    ∏ p : Fin n, (if p.val < c then B else 1) = B ^ c := by
  induction n generalizing c with
  | zero =>
    obtain rfl : c = 0 := by omega
    simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    rcases Nat.lt_or_ge c (n + 1) with h | h
    · have hl : ¬(Fin.last n).val < c := by simp; omega
      simp only [hl, ↓reduceIte, mul_one, Fin.val_castSucc]
      exact ih (by omega)
    · obtain rfl : c = n + 1 := by omega
      have hl : (Fin.last n).val < n + 1 := by simp
      simp only [hl, ↓reduceIte, pow_succ, Fin.val_castSucc]
      refine congrArg (· * B) ?_
      rw [← ih (le_refl n)]
      refine Finset.prod_congr rfl fun p _ => ?_
      have h1 : p.val < n + 1 := by omega
      have h2 : p.val < n := p.isLt
      simp only [h1, h2, ↓reduceIte]

variable (μ)

omit [NeZero K] in
/-- **The counter of a segment has a power of eight of tuples.** -/
theorem prod_bd (J : Fin K) (ri ν : ℕ) :
    ∏ p, bd μ J ri ν p = 8 ^ (J.val * μ + ri + ν) := by
  unfold bd
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [prod_ite_lt _ (by have := J.isLt; omega), show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul,
    ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

omit [NeZero K] in
theorem bd_pos (J : Fin K) (ri ν : ℕ) (p : Fin (3 * K + 3 + 3)) : 0 < bd μ J ri ν p := by
  rw [bd]
  refine Fin.addCases (fun q => ?_) (fun q => ?_) p
  · rw [Fin.addCases_left]
    refine Fin.addCases (fun q' => ?_) (fun q' => ?_) q
    · rw [Fin.addCases_left]
      split_ifs
      · exact Nat.pow_pos (by decide)
      · exact Nat.one_pos
    · rw [Fin.addCases_right]
      exact Nat.pow_pos (by decide)
  · rw [Fin.addCases_right]
    exact Nat.pow_pos (by decide)

omit [NeZero K] in
theorem bd_le {N : ℕ} (J : Fin K) {ri ν : ℕ} (hM : 2 ^ μ ≤ N) (hri : ri ≤ μ) (hν : 2 ^ ν ≤ N)
    (p : Fin (3 * K + 3 + 3)) : bd μ J ri ν p ≤ N := by
  rw [bd]
  refine Fin.addCases (fun q => ?_) (fun q => ?_) p
  · rw [Fin.addCases_left]
    refine Fin.addCases (fun q' => ?_) (fun q' => ?_) q
    · rw [Fin.addCases_left]
      split_ifs
      · exact hM
      · exact le_trans (Nat.one_le_two_pow) hM
    · rw [Fin.addCases_right]
      exact le_trans (Nat.pow_le_pow_right (by decide) hri) hM
  · rw [Fin.addCases_right]
    exact hν

end Count

/-! ### A segment -/

section Segment

variable (μ a₀) (x : Ix K → A) (v kk : A) (J : Fin K) (i : A)

/-- The place of the counter at a tuple. -/
noncomputable def cntSt (t : Ctr A (bd μ J (orank i) (multiplicity 2 (orank kk)))) : GV A K :=
  (.cnt J, put x v kk i a₀ a₀ (ofLex t.val))

/-- **The bit of a segment**: the code bit of the name at the position, and
the bit of the seed. -/
noncomputable def segBit : Bool :=
  decide (pcount μ a₀ x v J i (μ + 1) % 2 = 1) && bit i (x (.xs J))

variable {μ a₀ x v kk J i}

/-- In the counter, below the greatest tuple: to the tuple that covers. -/
theorem ge_cntSt_covBy {t t' : Ctr A (bd μ J (orank i) (multiplicity 2 (orank kk)))}
    (h : t ⋖ t') (w : GV A K) :
    GE μ a₀ Ed (cntSt μ a₀ x v kk J i t) w ↔ w = cntSt μ a₀ x v kk J i t' := by
  rw [cntSt, ge_cnt]
  constructor
  · intro hall
    obtain ⟨t₀, ht₀, hw⟩ := hall
    have ht : t₀ = t := Subtype.ext (ofLex.injective ht₀.symm)
    rw [ht] at hw
    rcases hw with ⟨t'', hcov, rfl⟩ | ⟨htop, -⟩
    · rw [covBy_unique hcov h, cntSt]
      exact Prod.ext rfl (put_put ..)
    · exact absurd h.1 (not_lt.mpr (htop t'))
  · rintro rfl
    exact ⟨t, rfl, Or.inl ⟨t', h, Prod.ext rfl (put_put ..).symm⟩⟩

/-- At the greatest tuple of the counter: out of the segment. -/
theorem ge_cntSt_top (hi : orank i < μ) (hμ : μ < Nat.card A)
    {t : Ctr A (bd μ J (orank i) (multiplicity 2 (orank kk)))} (h : ∀ c, c ≤ t) (w : GV A K) :
    GE μ a₀ Ed (cntSt μ a₀ x v kk J i t) w ↔ w = nxtSt μ a₀ x v kk J i := by
  rw [cntSt, ge_cnt]
  constructor
  · intro hall
    obtain ⟨t₀, ht₀, hw⟩ := hall
    have ht : t₀ = t := Subtype.ext (ofLex.injective ht₀.symm)
    rw [ht] at hw
    rcases hw with ⟨t'', hcov, -⟩ | ⟨-, hn⟩
    · exact absurd hcov.1 (not_lt.mpr (h t''))
    · exact (next_iff hi hμ w).mp hn
  · rintro rfl
    exact ⟨t, rfl, Or.inr ⟨h, (next_iff hi hμ _).mpr rfl⟩⟩

/-- At the end of the parity loop, the bit set: into the counter. -/
theorem ge_parSt_end_true (hbot : ∀ a : A, a₀ ≤ a) (hN : μ + 1 < Nat.card A)
    (hb : segBit μ a₀ x v J i = true) (w : GV A K) :
    GE μ a₀ Ed (parSt μ a₀ x v kk J i (μ + 1)) w ↔
      w = cntSt μ a₀ x v kk J i ⟨toLex fun _ => a₀, fun p => by
        rw [show orank (ofLex (toLex fun _ : Fin (3 * K + 3 + 3) => a₀) p) = 0 from
          orank_eq_zero hbot]
        exact bd_pos μ J _ _ p⟩ := by
  have h1 : orank (el a₀ (μ + 1) : A) = μ + 1 := orank_el hN
  rw [parSt, ge_par, cntSt]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, rfl⟩ | ⟨-, h, -⟩)
    · exact absurd (lt_of_eq_of_lt h1.symm h) (lt_irrefl _)
    · exact Prod.ext rfl (put_put ..)
    · exact absurd (hb.symm.trans h) (by decide)
  · rintro rfl
    exact Or.inr (Or.inl ⟨h1, hb, Prod.ext rfl (put_put ..).symm⟩)

/-- At the end of the parity loop, the bit not set: out of the segment. -/
theorem ge_parSt_end_false (hi : orank i < μ) (hN : μ + 1 < Nat.card A)
    (hb : segBit μ a₀ x v J i = false) (w : GV A K) :
    GE μ a₀ Ed (parSt μ a₀ x v kk J i (μ + 1)) w ↔ w = nxtSt μ a₀ x v kk J i := by
  have h1 : orank (el a₀ (μ + 1) : A) = μ + 1 := orank_el hN
  rw [parSt, ge_par]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, hn⟩)
    · exact absurd (lt_of_eq_of_lt h1.symm h) (lt_irrefl _)
    · exact absurd (hb.symm.trans h) (by decide)
    · exact (next_iff hi (by omega) w).mp hn
  · rintro rfl
    exact Or.inr (Or.inr ⟨h1, hb, (next_iff hi (by omega) _).mpr rfl⟩)

/-- The length of a segment: the parity loop and the step out of it, and the
counter when the bit is set. -/
noncomputable def segLen (μ : ℕ) (a₀ : A) (x : Ix K → A) (v kk : A) (J : Fin K) (i : A) : ℕ :=
  μ + 2 + if segBit μ a₀ x v J i then
    8 ^ (J.val * μ + orank i + multiplicity 2 (orank kk)) else 0

/-- **A segment**: from its first place to the place it is left for, by steps
without a choice. -/
theorem steps_seg (hbot : ∀ a : A, a₀ ≤ a) (hi : orank i < μ) (hM : 2 ^ μ < Nat.card A)
    (hν : 2 ^ multiplicity 2 (orank kk) ≤ Nat.card A) :
    Steps (Only (GE μ a₀ Ed)) (segLen μ a₀ x v kk J i) (segSt a₀ x v kk J i)
      (nxtSt μ a₀ x v kk J i) := by
  have hN : μ + 1 < Nat.card A := lt_of_le_of_lt Nat.lt_two_pow_self hM
  have hpar := steps_parSt (Ed := Ed) (x := x) (v := v) (kk := kk) (J := J) hbot hi hN
  rw [segLen]
  cases hb : segBit μ a₀ x v J i
  · have hlast : Only (GE μ a₀ Ed) (parSt μ a₀ x v kk J i (μ + 1)) (nxtSt μ a₀ x v kk J i) :=
      ⟨(ge_parSt_end_false hi hN hb _).mpr rfl, fun w hw => (ge_parSt_end_false hi hN hb w).mp hw⟩
    exact hpar.tail hlast
  · set lo : Ctr A (bd μ J (orank i) (multiplicity 2 (orank kk))) :=
      ⟨toLex fun _ => a₀, fun p => by
        rw [show orank (ofLex (toLex fun _ : Fin (3 * K + 3 + 3) => a₀) p) = 0 from
          orank_eq_zero hbot]
        exact bd_pos μ J _ _ p⟩ with hlo
    have hin : Only (GE μ a₀ Ed) (parSt μ a₀ x v kk J i (μ + 1)) (cntSt μ a₀ x v kk J i lo) :=
      ⟨(ge_parSt_end_true hbot hN hb _).mpr rfl,
        fun w hw => (ge_parSt_end_true hbot hN hb w).mp hw⟩
    have : Nonempty (Ctr A (bd μ J (orank i) (multiplicity 2 (orank kk)))) := ⟨lo⟩
    obtain ⟨hi', hhi⟩ := Finite.exists_max
      (id : Ctr A (bd μ J (orank i) (multiplicity 2 (orank kk))) → _)
    have hctr := steps_ctr (G := GE μ a₀ Ed) (cntSt μ a₀ x v kk J i)
      (fun t t' h w => ge_cntSt_covBy h w)
      (bd_le μ J (le_of_lt hM) (le_of_lt hi) hν)
      (lo := lo) (hi := hi') (fun c => ctr_bot_le hbot c _) hhi
    have hout : Only (GE μ a₀ Ed) (cntSt μ a₀ x v kk J i hi') (nxtSt μ a₀ x v kk J i) :=
      ⟨(ge_cntSt_top hi (by omega) hhi _).mpr rfl,
        fun w hw => (ge_cntSt_top hi (by omega) hhi w).mp hw⟩
    have hall := ((hpar.tail hin).trans hctr).tail hout
    rw [prod_bd] at hall
    have hpos : 0 < 8 ^ (J.val * μ + orank i + multiplicity 2 (orank kk)) :=
      Nat.pow_pos (by decide)
    have hlen : μ + 1 + 1 + (8 ^ (J.val * μ + orank i + multiplicity 2 (orank kk)) - 1) + 1 =
        μ + 2 + 8 ^ (J.val * μ + orank i + multiplicity 2 (orank kk)) := by omega
    rw [hlen] at hall
    exact hall

end Segment

/-! ### A chain -/

section Chain

variable (μ a₀) (x : Ix K → A) (v kk : A)

/-- The block of a position of the code. -/
def jb (j : ℕ) : Fin K := ⟨(j / μ) % K, Nat.mod_lt _ (NeZero.pos K)⟩

open Classical in
/-- The first place of the segment of a position, and the exit past the last. -/
noncomputable def posSt (j : ℕ) : GV A K :=
  if j < K * μ then segSt a₀ x v kk (jb μ j) (el a₀ (j % μ)) else exitSt a₀ x v kk

/-- **The length of a chain**: the sum of the lengths of its segments. -/
noncomputable def gLen : ℕ :=
  ∑ j ∈ Finset.range (K * μ), segLen μ a₀ x v kk (jb μ j) (el a₀ (j % μ))

variable {μ a₀ x v kk}

omit [LinearOrder A] [Finite A] in
theorem jb_val {j : ℕ} (hj : j < K * μ) : (jb (K := K) μ j).val = j / μ :=
  Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj))

/-- The place a segment is left for is the first place of the next. -/
theorem nxtSt_pos (hbot : ∀ a : A, a₀ ≤ a) (hμ : 0 < μ) (hN : μ < Nat.card A) {j : ℕ}
    (hj : j < K * μ) :
    nxtSt μ a₀ x v kk (jb μ j) (el a₀ (j % μ)) = posSt μ a₀ x v kk (j + 1) := by
  have hlt := Nat.mod_lt j hμ
  have hr : orank (el a₀ (j % μ) : A) = j % μ := orank_el (by omega)
  have hJ := jb_val hj
  have hdiv : j / μ < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj)
  rw [nxtSt, posSt, hr]
  rcases ptr_succ (s := j) hμ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hj' : j + 1 < K * μ := by
      rw [← Nat.div_lt_iff_lt_mul hμ, h2]
      exact hdiv
    simp only [h1, hj', ↓reduceIte]
    rw [h3, show jb (K := K) μ (j + 1) = jb μ j from Fin.ext (by rw [jb_val hj', jb_val hj, h2])]
  · have h1' : ¬(j % μ + 1 < μ) := by omega
    simp only [h1', ↓reduceIte]
    by_cases hK : (jb (K := K) μ j).val + 1 < K
    · have hj' : j + 1 < K * μ := by
        rw [← Nat.div_lt_iff_lt_mul hμ, h2, ← hJ]
        exact hK
      simp only [hK, hj', ↓reduceDIte, ↓reduceIte]
      rw [h3, el_zero hbot,
        show jb (K := K) μ (j + 1) = ⟨(jb (K := K) μ j).val + 1, hK⟩ from
          Fin.ext ((jb_val hj').trans (h2.trans (congrArg (· + 1) hJ.symm)))]
    · have hj' : ¬(j + 1 < K * μ) := by
        rw [← Nat.div_lt_iff_lt_mul hμ, h2, ← hJ]
        exact hK
      simp only [hK, hj', ↓reduceDIte, ↓reduceIte]

/-- **A chain**: from the first place of the first segment to the exit, by
steps without a choice. -/
theorem steps_gLen (hbot : ∀ a : A, a₀ ≤ a) (hμ : 0 < μ) (hM : 2 ^ μ < Nat.card A)
    (hν : 2 ^ multiplicity 2 (orank kk) ≤ Nat.card A) :
    Steps (Only (GE μ a₀ Ed)) (gLen μ a₀ x v kk) (segSt a₀ x v kk 0 a₀) (exitSt a₀ x v kk) := by
  have hN : μ < Nat.card A := lt_of_lt_of_le Nat.lt_two_pow_self (le_of_lt hM)
  have hK : 0 < K * μ := Nat.mul_pos (NeZero.pos K) hμ
  have h0 : posSt μ a₀ x v kk 0 = segSt a₀ x v kk 0 a₀ := by
    rw [posSt]
    simp only [hK, ↓reduceIte, Nat.zero_mod]
    rw [el_zero hbot, show jb (K := K) μ 0 = 0 from Fin.ext (by rw [jb_val hK]; simp)]
  have hend : posSt μ a₀ x v kk (K * μ) = exitSt a₀ x v kk := by
    rw [posSt]
    simp only [lt_irrefl, ↓reduceIte]
  rw [← h0, ← hend, gLen]
  refine steps_sum_of (fun j => posSt μ a₀ x v kk j) _ fun j hj => ?_
  have hlt := Nat.mod_lt j hμ
  have hr : orank (el a₀ (j % μ) : A) = j % μ := orank_el (by omega)
  have := steps_seg (Ed := Ed) (x := x) (v := v) (kk := kk) (J := jb μ j) (i := el a₀ (j % μ))
    hbot (by rw [hr]; exact hlt) hM hν
  rw [nxtSt_pos hbot hμ hN hj] at this
  have hp : posSt μ a₀ x v kk j = segSt a₀ x v kk (jb μ j) (el a₀ (j % μ)) := by
    rw [posSt]
    simp only [hj, ↓reduceIte]
  rw [hp]
  exact this

end Chain

/-! ### The graph draws the chains -/

section Draws

variable (μ a₀ Ed) (x : Ix K → A)

/-- The unrolling of the digraph, with self-loops: `Nat.card A` layers. -/
def Eu (k : ℕ) (a c : A) : Prop := k < Nat.card A - 1 ∧ (Ed a c ∨ c = a)

/-- The entry of the chain of a vertex of the unrolling. -/
noncomputable def ent (a : A) (k : ℕ) : GV A K := segSt a₀ x a (el a₀ k) 0 a₀

/-- The exit of the chain of a vertex of the unrolling. -/
noncomputable def ext (a : A) (k : ℕ) : GV A K := exitSt a₀ x a (el a₀ k)

variable {μ a₀}

omit [LinearOrder A] [Finite A] [NeZero K] in
/-- The bound of the counters that depends on the layer fits in the universe. -/
theorem two_pow_mult_le {k : ℕ} (hk : k < Nat.card A) :
    2 ^ multiplicity 2 k ≤ Nat.card A := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp only [multiplicity_zero_right, pow_zero]
    omega
  · exact le_trans (Nat.le_of_dvd hpos (pow_multiplicity_dvd 2 k)) (le_of_lt hk)

/-- **The graph draws the chains of the unrolling**, at every tuple of seeds. -/
theorem draws (hbot : ∀ a : A, a₀ ≤ a) (hμ : 0 < μ) (hM : 2 ^ μ < Nat.card A) :
    Draws (Eu Ed) (fun a k => gLen μ a₀ x a (el a₀ k)) (GE μ a₀ Ed) (Nat.card A - 1)
      lab (ent a₀ x) (ext a₀ x) := by
  have hc : 0 < Nat.card A := lt_of_le_of_lt (Nat.zero_le _) hM
  refine ⟨fun _ _ _ h => h.1, fun a k hk => Prod.ext rfl (orank_el (by omega)),
    fun a k hk => Prod.ext rfl (orank_el (by omega)), lab_edge, fun a k hk => ?_,
    fun a k hk y => ?_⟩
  · have hk' : k < Nat.card A := by omega
    exact steps_gLen hbot hμ hM (by rw [orank_el hk']; exact two_pow_mult_le hk')
  · have hk' : k < Nat.card A := by omega
    have hr : orank (el a₀ k : A) = k := orank_el hk'
    rw [ext, exitSt, ge_exit]
    constructor
    · rintro ⟨k', v', hk'', hv, rfl⟩
      have hk1 : orank k' = k + 1 := hk''.trans (congrArg (· + 1) hr)
      have := orank_lt_card k'
      refine ⟨v', ⟨by omega, hv⟩, ?_⟩
      rw [eq_el (a₀ := a₀) hk1, ent, segSt]
      exact Prod.ext rfl (put_put ..)
    · rintro ⟨c, ⟨hlt, hc⟩, rfl⟩
      refine ⟨el a₀ (k + 1), c, (orank_el (by omega)).trans (congrArg (· + 1) hr.symm), hc, ?_⟩
      rw [ent, segSt]
      exact Prod.ext rfl (put_put ..).symm

end Draws

end Gadget

end Isolation

end DescriptiveComplexity
