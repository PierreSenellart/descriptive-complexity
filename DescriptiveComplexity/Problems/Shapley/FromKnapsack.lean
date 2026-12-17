/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Terms
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Linarith

/-!
# #Knapsack reduces to the Shapley–Shubik index, by interpolation

`DescriptiveComplexity.sharpKnapsack_truthTable_sharpShapleyShubik`: the
number of sets of items of a Knapsack instance of weight the target is
computed from the Shapley–Shubik indices of polynomially many weighted voting
games, by solving a linear system
(`DescriptiveComplexity.TruthTableStep.nonempty_of_solve`). The
`#P`-completeness of the index is due to
[Deng and Papadimitriou 1994][deng1994complexity]; the games here are the
following.

## The queries

There is one query for each element `p`, of rank `r`
(`DescriptiveComplexity.ShapleyKnap.query`): the items, of doubled weights,
a focus of weight `1`, and `r + 1` heavy players, with a quota making the
focus pivotal for a coalition exactly when the coalition has one heavy player
and items of weight the target. The answer is

`(r + 1) · ∑ S, (|S| + 1)! (n + r - |S|)!`

over the sets `S` of items of weight the target, `n` the number of items
(`DescriptiveComplexity.ShapleyKnap.count_eq`).

## The system

Grouping the nonempty sets `S` by `k = n - |S|`, the unknowns `X_k` count
them, and the matrix is `((r + 1) (n + 1 - k)! (k + r)!)_{r, k}`. Up to the
nonzero factors `(r + 1)!` of the rows and `(n + 1 - k)!` of the columns, its
entry is `(r + 1)(r + 2) ⋯ (r + k)`, the rising factorial: a monic polynomial
of degree `k` in `r + 1`, so that the matrix has the determinant of a
Vandermonde matrix at distinct points. The empty set, of size `n`, would need
an `(n + 1)`-th unknown when every element is an item; it is moved to the
unknown `X_0` instead, its contribution known as soon as it is known whether
the target is `0`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ShapleyKnap

open Solve

/-- The matrix: the number of heavy players times the two factorials. -/
noncomputable def aT : ATerm postL (Fin 1 ⊕ Fin 1) :=
  .mul (.mul (.add (rkT Sum.inl) (.const 1))
      (factT (.sub (.add nT (.const 1)) (rkT (Sum.inl ∘ Sum.inr)))))
    (factT (.add (rkT (Sum.inl ∘ Sum.inr)) (rkT (Sum.inl ∘ Sum.inl))))

/-- The right-hand side: the answer, with the empty set moved to the first
unknown. -/
noncomputable def yT : ATerm postL (Fin 1) :=
  .add (.sub (oracleAt Language.binWeights 145 2 () id)
      (.mul (.mul (.add (rkT id) (.const 1)) (factT (.add nT (rkT Sum.inl)))) eT))
    (.mul (.mul (.mul (.add (rkT id) (.const 1)) (factT (.add nT (.const 1))))
      (factT (rkT Sum.inl))) eT)

/-- The weights: every unknown counts. -/
noncomputable def wT : ATerm postL (Fin 1) := .const 1

/-- The number of elements, as a term. -/
noncomputable def cardT : ATerm postL Empty := .sum 1 (.const 1)

/-- The lower end `4 N ^ 2` of the interval of the primes. -/
noncomputable def loT : ATerm postL Empty := .mul (.const 4) (.mul cardT cardT)

/-- The upper end of the interval of the primes. -/
noncomputable def hiT : ATerm postL Empty := .mul loT loT

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  [(ansLang Unit 145 1 2).Structure A]

omit [Language.binWeights.Structure A] [Finite A] [(ansLang Unit 145 1 2).Structure A] in
theorem orank_fin_one (I : Fin 1 → A) : orank (toLex I) = orank (I 0) := by
  have hlt : ∀ y : Fin 1 → A, toLex y < toLex I ↔ y 0 < I 0 := fun y => by
    constructor
    · rintro ⟨i, -, hi⟩
      rwa [Subsingleton.elim i 0] at hi
    · intro h
      exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
  rw [orank, orank, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun y => ⟨ofLex y.val 0, (hlt (ofLex y.val)).mp y.property⟩
      invFun := fun z => ⟨toLex fun _ => z.val, (hlt fun _ => z.val).mpr z.property⟩
      left_inv := fun y => Subtype.ext (funext fun j => by rw [Subsingleton.elim j 0]; rfl)
      right_inv := fun _ => rfl }

omit [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  [(ansLang Unit 145 1 2).Structure A] in
theorem size_eq [LinearOrder A] [Finite A] : size (s := 1) A = Nat.card A := by
  rw [show size (s := 1) A = Nat.card (Fin 1 → A) from rfl, Nat.card_fun, Nat.card_fin, pow_one]

omit [LinearOrder A] [Finite A] [(ansLang Unit 145 1 2).Structure A] in
theorem card_itm_le [Finite A] : Nat.card (Itm A) ≤ Nat.card A := Finite.card_subtype_le _

/-- The entry of the matrix. -/
theorem eval_aT (hN : 2 ≤ Nat.card A) (I J : Fin 1 → A) :
    aT.eval (Sum.elim I J) = (orank (toLex I) + 1) *
      (Nat.card (Itm A) + 1 - orank (toLex J)).factorial *
        (orank (toLex J) + orank (toLex I)).factorial := by
  have hI := orank_lt_card' (toLex I)
  have hJ := orank_lt_card' (toLex J)
  have hs : Nat.card (Lex (Fin 1 → A)) = Nat.card A := size_eq
  have hn := card_itm_le (A := A)
  have hsq : Nat.card A + 1 ≤ Nat.card A ^ 2 := by nlinarith
  have hsq' : 2 * Nat.card A ≤ Nat.card A ^ 2 := by nlinarith
  simp only [aT, ATerm.eval]
  rw [eval_rkT, eval_factT _ _ (M := Nat.card (Itm A) + 1 - orank (toLex J)) (fun w => by
      simp only [ATerm.eval, eval_nT, eval_rkT]; rfl) (by omega),
    eval_factT _ _ (M := orank (toLex J) + orank (toLex I)) (fun w => by
      simp only [ATerm.eval, eval_rkT]; rfl) (by omega)]
  rfl

omit [Language.binWeights.Structure A] [(ansLang Unit 145 1 2).Structure A] in
theorem orank_ixOf_symm (i : Fin (size (s := 1) A)) : orank ((ixOf A 1).symm i) = i := by
  rw [← ixOf_val, OrderIso.apply_symm_apply]

/-- **The matrix.** -/
theorem natMat_eq (hN : 2 ≤ Nat.card A) (i j : Fin (size (s := 1) A)) :
    natMat (sysOf aT yT) A i j =
      ((i : ℕ) + 1) * (Nat.card (Itm A) + 1 - j).factorial * ((j : ℕ) + i).factorial := by
  change aT.eval (Sum.elim (ofLex ((ixOf A 1).symm i)) (ofLex ((ixOf A 1).symm j))) = _
  rw [eval_aT hN]
  simp only [toLex_ofLex, orank_ixOf_symm]

/-- **The matrix, factored**: the factorials `(r + 1)!` of the rows, the
rising factorials `(r + 1)(r + 2) ⋯ (r + k)`, and the factorials
`(n + 1 - k)!` of the columns. -/
theorem natMat_map (hN : 2 ≤ Nat.card A) :
    (natMat (sysOf aT yT) A).map (Nat.cast : ℕ → ℤ) =
      Matrix.diagonal (fun i : Fin (size (s := 1) A) => ((((i : ℕ) + 1).factorial : ℕ) : ℤ)) *
        Matrix.of (fun i j : Fin (size (s := 1) A) =>
          (ascPochhammer ℤ (j : ℕ)).eval ((i : ℕ) + 1 : ℤ)) *
        Matrix.diagonal (fun j : Fin (size (s := 1) A) =>
          (((Nat.card (Itm A) + 1 - j).factorial : ℕ) : ℤ)) := by
  ext i j
  rw [Matrix.map_apply, natMat_eq hN, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  have hp : (ascPochhammer ℤ (j : ℕ)).eval ((i : ℕ) + 1 : ℤ) =
      ((((i : ℕ) + 1).ascFactorial j : ℕ) : ℤ) := by
    rw [← ascPochhammer_nat_eq_ascFactorial, ascPochhammer_eval_cast]
    push_cast
    rfl
  have : ((i : ℕ) + 1) * (Nat.card (Itm A) + 1 - j).factorial * ((j : ℕ) + i).factorial =
      ((i : ℕ) + 1).factorial * ((i : ℕ) + 1).ascFactorial j *
        (Nat.card (Itm A) + 1 - j).factorial := by
    rw [Nat.factorial_succ, add_comm (j : ℕ) i, ← Nat.factorial_mul_ascFactorial]
    ring
  rw [hp, this]
  push_cast
  ring

/-- **The matrix is nonsingular**: the rising factorials evaluate monic
polynomials of every degree, so their determinant is a Vandermonde
determinant at the distinct points `r + 1`. -/
theorem detZ_ne_zero (hN : 2 ≤ Nat.card A) : GaussJordan.detZ (natMat (sysOf aT yT) A) ≠ 0 := by
  rw [GaussJordan.detZ, natMat_map hN, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin (size (s := 1) A) => ((i : ℕ) + 1 : ℤ)) (fun j => ascPochhammer ℤ (j : ℕ))
      (fun j => ascPochhammer_natDegree ℤ _) (fun j => monic_ascPochhammer ℤ _)]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    exact Fin.ext (by simpa using h)
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero _

/-- A bound on the entries of the matrix. -/
theorem natMat_le (hN : 2 ≤ Nat.card A) (i j : Fin (size (s := 1) A)) :
    natMat (sysOf aT yT) A i j ≤ 2 ^ (5 * Nat.card A * Nat.card A) := by
  set N := Nat.card A with hNd
  have hs : size (s := 1) A = N := size_eq
  have hi : (i : ℕ) < N := hs ▸ i.isLt
  have hj : (j : ℕ) < N := hs ▸ j.isLt
  have hn : Nat.card (Itm A) ≤ N := card_itm_le
  have h2 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
  rw [natMat_eq hN]
  have e1 : (i : ℕ) + 1 ≤ 2 ^ N := by omega
  have e2 : (Nat.card (Itm A) + 1 - j).factorial ≤ 2 ^ (N * N + N) :=
    calc (Nat.card (Itm A) + 1 - j).factorial ≤ (N + 1).factorial :=
          Nat.factorial_le (by omega)
      _ ≤ (N + 1) ^ (N + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ N) ^ (N + 1) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ (N * N + N) := by rw [← pow_mul]; ring_nf
  have e3 : ((j : ℕ) + i).factorial ≤ 2 ^ (2 * N * N + 2 * N) :=
    calc ((j : ℕ) + i).factorial ≤ (2 * N).factorial := Nat.factorial_le (by omega)
      _ ≤ (2 * N) ^ (2 * N) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (N + 1)) ^ (2 * N) := Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
      _ = 2 ^ (2 * N * N + 2 * N) := by rw [← pow_mul]; ring_nf
  calc ((i : ℕ) + 1) * (Nat.card (Itm A) + 1 - j).factorial * ((j : ℕ) + i).factorial
      ≤ 2 ^ N * 2 ^ (N * N + N) * 2 ^ (2 * N * N + 2 * N) :=
        Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
    _ = 2 ^ (3 * N * N + 4 * N) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ (5 * N * N) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- A bound on the determinant. -/
theorem natAbs_detZ_le (hN : 2 ≤ Nat.card A) :
    (GaussJordan.detZ (natMat (sysOf aT yT) A)).natAbs ≤
      2 ^ (Nat.card A * Nat.card A + 5 * Nat.card A * Nat.card A * Nat.card A) := by
  set N := Nat.card A with hNd
  have hs : size (s := 1) A = N := size_eq
  have hent : ∀ i j : Fin (size (s := 1) A),
      |((natMat (sysOf aT yT) A).map (Nat.cast : ℕ → ℤ)) i j| ≤ ((2 ^ (5 * N * N) : ℕ) : ℤ) :=
    fun i j => by
      rw [Matrix.map_apply, Nat.abs_cast]
      exact_mod_cast natMat_le hN i j
  have hdet := Matrix.det_le (abv := AbsoluteValue.abs) hent
  rw [Fintype.card_fin, AbsoluteValue.abs_apply] at hdet
  have hfact : N.factorial ≤ 2 ^ (N * N) :=
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * N) := (pow_mul 2 N N).symm
  have hbound : (size (s := 1) A).factorial * (2 ^ (5 * N * N)) ^ size (s := 1) A ≤
      2 ^ (N * N + 5 * N * N * N) := by
    rw [hs, ← pow_mul, pow_add]
    exact Nat.mul_le_mul_right _ hfact
  rw [GaussJordan.detZ]
  have h1 : (((natMat (sysOf aT yT) A).map (Nat.cast : ℕ → ℤ)).det.natAbs : ℤ) ≤
      (((size (s := 1) A).factorial * (2 ^ (5 * N * N)) ^ size (s := 1) A : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    refine hdet.trans (le_of_eq ?_)
    push_cast
    rw [nsmul_eq_mul]
  exact (Int.ofNat_le.mp h1).trans hbound

/-! ### The counts -/

omit [Language.binWeights.Structure A] [(ansLang Unit 145 1 2).Structure A] in
/-- There are `r + 1` heavy players. -/
theorem card_big (q : A) : Nat.card (Big q) = orank q + 1 := by
  rw [show Nat.card (Big q) = Nat.card ({z | z ≤ q} : Set A) from rfl, Nat.card_coe_set_eq, orank,
    show {z : A | z ≤ q} = insert q {y | y < q} by ext z; simp [le_iff_lt_or_eq, or_comm],
    Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)]

omit [LinearOrder A] [(ansLang Unit 145 1 2).Structure A] in
/-- There are at most `12 n` points in a game. -/
theorem card_spt_le [LinearOrder A] (q : A) : Nat.card (SPt A q) ≤ 6 * (Nat.card A + 1) := by
  have := Nat.card_le_card_of_injective (fun u : SPt A q =>
    (((⟨u.rk % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6)), u.coordO)) fun u v h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      cases u <;> cases v <;> simp_all [SPt.rk, SPt.coordO, Subtype.ext_iff]
  have ho : Nat.card (Option A) = Nat.card A + 1 := by
    let := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  rwa [Nat.card_prod, Nat.card_fin, ho] at this

omit [(ansLang Unit 145 1 2).Structure A] in
/-- The answers have fewer than `145 n²` binary digits. -/
theorem sharpShapleyShubik_query_lt [Nonempty A] (p : Fin 1 → A) :
    letI := paramStructure p
    SharpShapleyShubik (query.MapRel A) < 2 ^ (145 * Nat.card A ^ 2) := by
  let := paramStructure p
  rw [sharpShapleyShubik_query]
  let := spStructure A (p 0)
  set n := Nat.card A
  have hpos : 0 < n := Nat.card_pos
  have hc := card_spt_le (A := A) (p 0)
  change Nat.card {F : SPt A (p 0) → SPt A (p 0) → Prop // ShapleyOrder _ F} < _
  calc Nat.card {F : SPt A (p 0) → SPt A (p 0) → Prop // ShapleyOrder _ F}
      ≤ Nat.card (SPt A (p 0) → SPt A (p 0) → Prop) := Finite.card_subtype_le _
    _ = 2 ^ (Nat.card (SPt A (p 0)) * Nat.card (SPt A (p 0))) := by
        rw [Nat.card_fun, Nat.card_fun, Nat.card_congr Equiv.propEquivBool,
          Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, ← pow_mul]
    _ ≤ 2 ^ (144 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    _ < 2 ^ (145 * n ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

omit [Language.binWeights.Structure A] [LinearOrder A] [(ansLang Unit 145 1 2).Structure A] in
/-- There are at most `2 ^ n` solutions. -/
theorem sharpKnapsack_lt [Language.binWeights.Structure A] :
    SharpKnapsack A < 2 ^ (Nat.card A + 1) :=
  calc SharpKnapsack A ≤ Nat.card (A → Prop) := Finite.card_subtype_le _
    _ = 2 ^ Nat.card A := by
        rw [Nat.card_fun, Nat.card_congr Equiv.propEquivBool,
          Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    _ < 2 ^ (Nat.card A + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

omit [Language.binWeights.Structure A] [(ansLang Unit 145 1 2).Structure A] in
/-- A sum over the tuples of a function of their ranks. -/
theorem finsum_orank {s : ℕ} (g : ℕ → ℕ) :
    ∑ᶠ w : Fin s → A, g (orank (toLex w)) = ∑ i ∈ Finset.range (size (s := s) A), g i := by
  let := Fintype.ofFinite (Fin s → A)
  rw [finsum_eq_sum_of_fintype, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (toLex.trans (ixOf A s).toEquiv) _ _ fun w => by
    simp [ixOf_val]

/-! ### At a one-element structure -/

/-- At a one-element structure, the only nonempty set of items is the
element itself, of weight the target when it has the bit at the only position
exactly when the target has it. -/
noncomputable def oneSent : postL.Sentence :=
  linOrdSentence pLe ⊓ Formula.iExs (Fin 1)
    (Relations.formula₁ pItem (Term.var (Sum.inr 0)) ⊓
      (Relations.formula₁ pPosn (Term.var (Sum.inr 0)) ⊓
        Relations.formula₂ pBit (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))).iff
      (Relations.formula₁ pPosn (Term.var (Sum.inr 0)) ⊓
        Relations.formula₁ pTgt (Term.var (Sum.inr 0))))

/-- The count at a one-element structure. -/
noncomputable def oneT : ATerm postL Empty := .add eT (.ind oneSent)

omit [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  [(ansLang Unit 145 1 2).Structure A] in
open Classical in
/-- In a one-element structure, a number is `1` or `0`. -/
theorem binNum_subsingleton [Subsingleton A] {Le : A → A → Prop} {Posn b : A → Prop} (x : A) :
    binNum Le Posn b = if Posn x ∧ b x then 1 else 0 := by
  have hr : bitRank Le Posn x = 0 := by
    rw [bitRank, Set.ncard_eq_zero]
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ _ h => h (Subsingleton.elim q x)
  split_ifs with h
  · rw [binNum, show {p | Posn p ∧ b p} = {x} by
      ext p; rw [Subsingleton.elim p x]; simp [h], finsum_mem_singleton, hr, pow_zero]
  · exact binNum_eq_zero_iff.mpr fun p hp hb => h (Subsingleton.elim p x ▸ ⟨hp, hb⟩)

omit [LinearOrder A] [Finite A] [(ansLang Unit 145 1 2).Structure A] in
/-- In a one-element structure, the nonempty sets of weight the target. -/
theorem card_solSets [Subsingleton A] [Fintype (Itm A)] :
    (solSets A).card = if ∃ i : Itm A, BWWeight i.val = BWTarget A then 1 else 0 := by
  classical
  have hS : ∀ (S : Finset (Itm A)) (i : Itm A), i ∈ S → S = {i} := fun S i hi =>
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ => Subsingleton.elim j i⟩
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.card_eq_one]
    refine ⟨{i}, Finset.ext fun S => ?_⟩
    simp only [solSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj⟩, -⟩
      rw [hS S j hj, Subsingleton.elim j i]
    · rintro rfl
      exact ⟨Finset.singleton_nonempty i, by rw [wsum, Finset.sum_singleton, hi]⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS'
    simp only [solSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    obtain ⟨⟨j, hj⟩, hw⟩ := hS'
    rw [hS S j hj, wsum, Finset.sum_singleton] at hw
    exact h ⟨j, hw⟩

/-- **At a one-element structure**, the count is the value of `oneT`. -/
theorem sharpKnapsack_of_subsingleton [Subsingleton A] [Nonempty A] :
    SharpKnapsack A = oneT.value A := by
  classical
  let x := Classical.arbitrary A
  let := Fintype.ofFinite (Itm A)
  have hw : ∀ i : Itm A, BWWeight i.val = BWTarget A ↔
      ((BWPosn x ∧ BWBit x x) ↔ (BWPosn x ∧ BWTgt x)) := fun i => by
    rw [Subsingleton.elim i.val x, BWWeight, BWTarget, binNum_subsingleton x,
      binNum_subsingleton x]
    split_ifs <;> simp_all
  have hone : Formula.Realize oneSent (default : Empty → A) ↔ IsLinOrd (BWLe (A := A)) ∧
        ∃ i : Itm A, BWWeight i.val = BWTarget A := by
    simp only [oneSent, Formula.realize_inf, Formula.realize_iExs, Formula.realize_iff,
      Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr]
    rw [show Formula.Realize (linOrdSentence pLe) (default : Empty → A) ↔
      A ⊨ linOrdSentence pLe from Iff.rfl, realize_linOrdSentence pLe]
    refine and_congr Iff.rfl ⟨fun ⟨w, hi, he⟩ => ⟨⟨w 0, hi⟩, ?_⟩, fun ⟨i, he⟩ =>
      ⟨fun _ => i.val, i.property, ?_⟩⟩
    · rw [hw]
      rw [Subsingleton.elim (w 0) x] at he
      exact he
    · rw [Subsingleton.elim i.val x]
      exact (hw i).mp he
  have hval : oneT.value A = emp A + if IsLinOrd (BWLe (A := A)) ∧
      ∃ i : Itm A, BWWeight i.val = BWTarget A then 1 else 0 := by
    simp only [oneT, ATerm.value, ATerm.eval, eval_eT]
    exact congrArg _ (if_congr hone rfl rfl)
  rw [hval]
  by_cases hlin : IsLinOrd (BWLe (A := A))
  · rw [sharpKnapsack_eq_card hlin, Finset.card_filter, sum_split (fun _ => 1),
      ← Finset.card_eq_sum_ones, card_solSets]
    simp only [emp, hlin, true_and]
    split_ifs <;> omega
  · rw [sharpKnapsack_of_not_lin hlin]
    simp [emp, hlin]

/-- The arithmetic of the right-hand side: the empty set moves from the
`n`-th unknown to the first. -/
theorem rhs_arith (r n N E : ℕ) (u : ℕ → ℕ) (hN : 0 < N) :
    ((r + 1) * (∑ k ∈ Finset.range N, u k * ((n + 1 - k).factorial * (k + r).factorial) +
        E * (n + r).factorial) - (r + 1) * (n + r).factorial * E) +
      (r + 1) * (n + 1).factorial * r.factorial * E =
    ∑ k ∈ Finset.range N, (r + 1) * (n + 1 - k).factorial * (k + r).factorial *
      (u k + if k = 0 then E else 0) := by
  have e1 : (r + 1) * (∑ k ∈ Finset.range N, u k * ((n + 1 - k).factorial * (k + r).factorial) +
      E * (n + r).factorial) - (r + 1) * (n + r).factorial * E =
      (r + 1) * ∑ k ∈ Finset.range N, u k * ((n + 1 - k).factorial * (k + r).factorial) := by
    rw [mul_add, show (r + 1) * (E * (n + r).factorial) = (r + 1) * (n + r).factorial * E by ring,
      Nat.add_sub_cancel]
  rw [e1, Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range, hN, ite_true]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [Nat.sub_zero, zero_add]

end ShapleyKnap

open ShapleyKnap Solve in
/-- **#Knapsack reduces to the Shapley–Shubik index**, by a truth-table
reduction: one weighted voting game for each element, and the solution of a
linear system. -/
theorem sharpKnapsack_truthTable_sharpShapleyShubik : SharpKnapsack ≤ᵗᵗ SharpShapleyShubik := by
  classical
  refine (TruthTableStep.nonempty_of_solve (ι := Unit) (k := 1) (c := 145) (m := 2)
    (Tag := fun _ => STag) (dim := fun _ => 1) (fun _ => query)
    (fun A _ _ _ _ _ p => ?_) (s := 1) (ℓ := 9) aT yT wT loT hiT oneT
    (fun A _ _ _ _ hA => ?_) (fun A _ _ _ _ hA => ?_)).some.truthTableReducible
  · let := paramStructure p
    exact ⟨.hi, fun _ => Classical.arbitrary A, (realize_domF p .hi _).mpr trivial⟩
  · let := ansStructure 145 2 fun _ : Unit => oracleAnswer SharpShapleyShubik query A
    exact sharpKnapsack_of_subsingleton
  · let := ansStructure 145 2 fun _ : Unit => oracleAnswer SharpShapleyShubik query A
    let := Fintype.ofFinite (Itm A)
    set N := Nat.card A with hNd
    have hN2 : 2 ≤ N := by
      have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
      exact Finite.one_lt_card_iff_nontrivial.mpr this
    have hs : size (s := 1) A = N := size_eq
    have hn : Fintype.card (Itm A) ≤ N := by
      rw [← Nat.card_eq_fintype_card]
      exact card_itm_le
    have hnn : Nat.card (Itm A) = Fintype.card (Itm A) := Nat.card_eq_fintype_card
    let X : Fin (size (s := 1) A) → ℕ := fun j => unk A j + if (j : ℕ) = 0 then emp A else 0
    have hcardT : cardT.eval (default : Empty → A) = N := by
      rw [cardT, ATerm.eval_cardPow, pow_one]
    have hlo : loT.eval (default : Empty → A) = 4 * (N * N) := by
      simp only [loT, ATerm.eval, hcardT]
    have h1 : 2 * N ≤ N * N := Nat.mul_le_mul_right N hN2
    have h2 : 2 * (N * N) ≤ N * N * N := by nlinarith
    have h3 : 2 * (N * N * N) ≤ N * N * N * N := by nlinarith
    refine ⟨4 * (N * N), N + 1, N * N + 5 * N * N * N, X, hlo, ?_, ?_, ?_, ?_,
      detZ_ne_zero hN2, natAbs_detZ_le hN2, fun I => ?_, ?_, sharpKnapsack_lt⟩
    · change (ATerm.mul loT loT).eval (default : Empty → A) = _
      rw [ATerm.eval, hlo, sq]
    · nlinarith
    · have h5 : 32 ≤ N ^ 5 := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ N ^ 5 := Nat.pow_le_pow_left hN2 5
      have h4 : 0 < N ^ 4 := by positivity
      calc (4 * (N * N)) ^ 2 = 16 * N ^ 4 := by ring
        _ < 32 * N ^ 4 := by omega
        _ ≤ N ^ 5 * N ^ 4 := Nat.mul_le_mul_right _ h5
        _ = N ^ 9 := by ring
    · nlinarith
    · -- the right-hand side
      set r := orank (toLex I) with hr
      have hrN : r < N := hs ▸ orank_lt_card' (toLex I)
      set n := Fintype.card (Itm A)
      have hans := eval_oracleAt (L := Language.binWeights) (c := 145) (m := 2)
        (fun _ : Unit => oracleAnswer SharpShapleyShubik query A) () id I
        (sharpShapleyShubik_query_lt (I ∘ id))
      have hB : Nat.card (Big (I 0)) = r + 1 := by rw [card_big, hr, orank_fin_one]
      have hcount : oracleAnswer SharpShapleyShubik query A (I ∘ id) =
          (r + 1) * (∑ k ∈ Finset.range N, unk A k *
            ((n + 1 - k).factorial * (k + r).factorial) + emp A * (n + r).factorial) := by
        change (letI := paramStructure (I ∘ id); SharpShapleyShubik (query.MapRel A)) = _
        rw [sharpShapleyShubik_query (I ∘ id)]
        rw [show (I ∘ id) 0 = I 0 from rfl, count_eq_unk hn, hB]
        rfl
      have hfact : ∀ (e : ATerm postL (Fin 1 ⊕ Fin 2)) (M : ℕ),
          (∀ w, e.eval (Sum.elim I w) = M) → M ≤ N ^ 2 → (factT e).eval I = M.factorial :=
        fun e M hM hle => eval_factT e I hM hle
      have hrk : (rkT id : ATerm postL (Fin 1)).eval I = r := eval_rkT _ I
      have hf1 : (factT (.add nT (rkT Sum.inl)) : ATerm postL (Fin 1)).eval I =
          (n + r).factorial := hfact _ _ (fun w => by
            simp only [ATerm.eval, eval_nT, eval_rkT, hnn]; rfl) (by nlinarith)
      have hf2 : (factT (.add nT (.const 1)) : ATerm postL (Fin 1)).eval I =
          (n + 1).factorial := hfact _ _ (fun w => by
            simp only [ATerm.eval, eval_nT, hnn]) (by nlinarith)
      have hf3 : (factT (rkT Sum.inl) : ATerm postL (Fin 1)).eval I = r.factorial :=
        hfact _ _ (fun w => by simp only [eval_rkT]; rfl) (by nlinarith)
      have hy : yT.eval I = ((r + 1) * (∑ k ∈ Finset.range N, unk A k *
            ((n + 1 - k).factorial * (k + r).factorial) + emp A * (n + r).factorial) -
          (r + 1) * (n + r).factorial * emp A) +
          (r + 1) * (n + 1).factorial * r.factorial * emp A := by
        simp only [yT, ATerm.eval, hrk, hf1, hf2, hf3, eval_eT]
        rw [hans, hcount]
      rw [hy, rhs_arith _ _ _ _ _ (by omega)]
      simp only [Matrix.mulVec, dotProduct, natMat_eq hN2, ixOf_val, ← hr, hnn]
      rw [Fin.sum_univ_eq_sum_range (fun j => (r + 1) * (n + 1 - j).factorial *
        (j + r).factorial * (unk A j + if j = 0 then emp A else 0)), hs]
    · -- the weighted sum
      have hw : ∀ I : Fin 1 → A, wT.eval I * X (ixOf A 1 (toLex I)) =
          (fun k => unk A k + if k = 0 then emp A else 0) (orank (toLex I)) := fun I => by
        simp only [wT, ATerm.eval, one_mul]
        rfl
      rw [finsum_congr hw, finsum_orank (fun k => unk A k + if k = 0 then emp A else 0), hs,
        Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range N)]
      exact sharpKnapsack_eq_unk hn

end DescriptiveComplexity
