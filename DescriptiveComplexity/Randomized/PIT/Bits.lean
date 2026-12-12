/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Digits.Formulas
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Fin.Tuple
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.Counting.Digits.SetArith

/-!
# Random relations read as numbers

A relation guessed at random on the positions of a finite linear order `P`
is the set of digits `1` of a number below `2 ^ |P|`, chosen uniformly: the
map from numbers to their sets of digits is a bijection
(`DescriptiveComplexity.Pit.bitsEquiv`).

Numbers whose digits are indexed by `k`-tuples are read as numbers whose
digits are indexed by `(k + 1)`-tuples with a least first coordinate
(`DescriptiveComplexity.Pit.tupBits_cons`): in the lexicographic order, those
tuples come first, in the same order
(`DescriptiveComplexity.Pit.orank_cons`).
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Pit

open Digits

section Rank

/-- The rank is preserved by order isomorphisms. -/
theorem orank_orderIso {X Y : Type} [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) (x : X) :
    orank (e x) = orank x := by
  rw [orank, orank, ← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext y
  constructor
  · intro hy
    exact ⟨e.symm y, by simpa using (e.symm.lt_iff_lt).mpr hy, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact e.lt_iff_lt.mpr hz

variable {A : Type} [LinearOrder A] {k : ℕ}

/-- Prefixing a coordinate. -/
def consLex (c : A ×ₗ Lex (Fin k → A)) : Lex (Fin (k + 1) → A) :=
  toLex (Fin.cons (ofLex c).1 (ofLex (ofLex c).2))

theorem consLex_strictMono : StrictMono (consLex (A := A) (k := k)) := by
  intro c c' h
  obtain ⟨⟨a, q⟩, rfl⟩ := toLex.surjective c
  obtain ⟨⟨a', q'⟩, rfl⟩ := toLex.surjective c'
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨rfl, h⟩
  · exact (Fin.pi_lex_lt_cons_cons (fun {_} x y => x < y)).mpr (Or.inl h)
  · exact (Fin.pi_lex_lt_cons_cons (fun {_} x y => x < y)).mpr (Or.inr ⟨rfl, h⟩)

omit [LinearOrder A] in
theorem consLex_surjective : Function.Surjective (consLex (A := A) (k := k)) := by
  intro t
  refine ⟨toLex ((ofLex t) 0, toLex (Fin.tail (ofLex t))), ?_⟩
  change toLex (Fin.cons ((ofLex t) 0) (Fin.tail (ofLex t))) = t
  rw [Fin.cons_self_tail]
  rfl

/-- Prefixing a coordinate, as an order isomorphism. -/
noncomputable def consIso : A ×ₗ Lex (Fin k → A) ≃o Lex (Fin (k + 1) → A) :=
  StrictMono.orderIsoOfSurjective _ consLex_strictMono consLex_surjective

variable [Finite A]

/-- **The rank of a tuple with a prefixed coordinate.** -/
theorem orank_cons (a : A) (q : Fin k → A) :
    orank (toLex (Fin.cons a q : Fin (k + 1) → A)) =
      orank a * Nat.card (Lex (Fin k → A)) + orank (toLex q) := by
  have h := orank_orderIso (consIso (A := A) (k := k)) (toLex (a, toLex q))
  have h2 : (consIso (A := A) (k := k)) (toLex (a, toLex q)) =
      toLex (Fin.cons a q : Fin (k + 1) → A) := by
    simp only [consIso, StrictMono.coe_orderIsoOfSurjective]
    rfl
  rw [h2] at h
  rw [h, orank_prodLex]

/-- **The digits of a number, read on tuples with a prefixed coordinate**: a
number with fewer digits than there are `k`-tuples has its digit `1` at a
`(k + 1)`-tuple exactly when the first coordinate is the least element and the
digit at the rest is `1`. -/
theorem tupBits_cons {N : ℕ} (hN : N < 2 ^ Nat.card (Lex (Fin k → A))) (a : A)
    (q : Fin k → A) :
    tupBits N (Fin.cons a q : Fin (k + 1) → A) ↔ (∀ b : A, a ≤ b) ∧ tupBits N q := by
  rw [tupBits, bitsOf, orank_cons, tupBits, bitsOf]
  by_cases ha : ∀ b : A, a ≤ b
  · rw [orank_eq_zero ha, zero_mul, zero_add]
    exact (and_iff_right ha).symm
  · refine iff_of_false ?_ fun h => ha h.1
    obtain ⟨b, hb⟩ := not_forall.mp ha
    have hpos : 0 < orank a := by
      rw [orank]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, lt_of_not_ge hb⟩
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num)
      ((Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_add_right _ _))))]
    exact Bool.false_ne_true

end Rank

section Encode

variable {P : Type} [LinearOrder P] [Finite P]

/-- The set of digits `1` of a number below `2 ^ |P|`. -/
def bitsMap (N : Fin (2 ^ Nat.card P)) : P → Prop :=
  fun p => bitsOf (N : ℕ) p

theorem bitsMap_injective : Function.Injective (bitsMap (P := P)) := by
  intro N M h
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < Nat.card P
  · obtain ⟨p, rfl⟩ := exists_orank_eq hi
    have := congrFun h p
    simp only [bitsMap, bitsOf] at this
    exact Bool.eq_iff_iff.mpr (iff_of_eq this)
  · have hle : Nat.card P ≤ i := not_lt.mp hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le N.isLt (Nat.pow_le_pow_right (by norm_num) hle)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le M.isLt (Nat.pow_le_pow_right (by norm_num) hle))]

theorem bitsMap_bijective : Function.Bijective (bitsMap (P := P)) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨bitsMap_injective, ?_⟩
  rw [Nat.card_fin, Nat.card_fun, Nat.card_eq_fintype_card (α := Prop), Fintype.card_prop]

/-- **Numbers below `2 ^ |P|` and sets of positions** are in bijection. -/
noncomputable def bitsEquiv : Fin (2 ^ Nat.card P) ≃ (P → Prop) :=
  Equiv.ofBijective _ bitsMap_bijective

theorem bitsOf_bitsEquiv_symm (S : P → Prop) (p : P) :
    bitsOf ((bitsEquiv.symm S : Fin (2 ^ Nat.card P)) : ℕ) p ↔ S p := by
  change bitsEquiv (bitsEquiv.symm S) p ↔ S p
  rw [Equiv.apply_symm_apply]

end Encode

end Pit

end DescriptiveComplexity
