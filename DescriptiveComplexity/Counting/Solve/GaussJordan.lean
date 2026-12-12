/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Gauss–Jordan elimination over a field, column by column

The semantic layer of the solver of linear systems
(`DescriptiveComplexity.Counting.Solve`): no formula appears here. A system
`A · X = y` of size `N` over a field is transformed in `N` stages; stage `k`
processes column `k`:

* the **pivot** is the least row `i ≥ k` whose entry in column `k` is nonzero
  (`DescriptiveComplexity.GaussJordan.pivot`);
* rows `k` and `i` are exchanged, row `k` is divided by the pivot, and the
  multiple of row `k` that clears column `k` is subtracted from every other
  row (`DescriptiveComplexity.GaussJordan.op`), the same operation being
  applied to the right-hand side.

Every stage reads the entries of the stage before it only, at a bounded number
of places, which is what makes it a first-order step of an induction.

`DescriptiveComplexity.GaussJordan.run_isSome_iff`: every pivot is found
exactly when `A` is invertible, and then
`DescriptiveComplexity.GaussJordan.mulVec_run` the right-hand side at the end
is the solution. The proof keeps one invariant: the matrix and the right-hand
side of a stage are the images of those of the system under one injective
linear map, and the columns already processed are unit vectors.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace GaussJordan

open Matrix

variable {F : Type} [Field F] {N : ℕ}

/-- A stage: a matrix and a right-hand side. -/
structure State (F : Type) (N : ℕ) where
  /-- The matrix. -/
  M : Matrix (Fin N) (Fin N) F
  /-- The right-hand side. -/
  r : Fin N → F

/-- The rows that may serve as pivot for column `k`. -/
noncomputable def cand (M : Matrix (Fin N) (Fin N) F) (k : Fin N) : Finset (Fin N) :=
  open Classical in Finset.univ.filter fun i => k ≤ i ∧ M i k ≠ 0

open Classical in
/-- The pivot of column `k`: the least row `i ≥ k` with a nonzero entry in
column `k`, if there is one. -/
noncomputable def pivot (M : Matrix (Fin N) (Fin N) F) (k : Fin N) : Option (Fin N) :=
  if h : (cand M k).Nonempty then some ((cand M k).min' h) else none

theorem pivot_eq_some_iff (M : Matrix (Fin N) (Fin N) F) (k i : Fin N) :
    pivot M k = some i ↔ k ≤ i ∧ M i k ≠ 0 ∧ ∀ i', k ≤ i' → M i' k ≠ 0 → i ≤ i' := by
  classical
  unfold pivot
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hm := Finset.min'_mem _ h
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨hm.1, hm.2, fun i' h1 h2 =>
        Finset.min'_le _ _ (by simp [cand, h1, h2])⟩
    · rintro ⟨h1, h2, h3⟩
      refine le_antisymm (Finset.min'_le _ _ (by simp [cand, h1, h2])) ?_
      have hm := Finset.min'_mem _ h
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact h3 _ hm.1 hm.2
  · simp only [false_iff, not_and]
    intro h1 h2 _
    exact h ⟨i, by simp [cand, h1, h2]⟩

theorem pivot_eq_none_iff (M : Matrix (Fin N) (Fin N) F) (k : Fin N) :
    pivot M k = none ↔ ∀ i, k ≤ i → M i k = 0 := by
  classical
  unfold pivot
  split_ifs with h
  · simp only [false_iff, not_forall]
    obtain ⟨i, hi⟩ := h
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi.1, hi.2⟩
  · simp only [true_iff]
    intro i hi
    by_contra hne
    exact h ⟨i, by simp [cand, hi, hne]⟩

/-- **The row operation of a stage**, applied to a column `v`: exchange rows
`k` and `i`, divide row `k` by the pivot `M i k`, and subtract from every other
row `l` the multiple of row `k` that clears the entry of `M` in column `k`. -/
def op (M : Matrix (Fin N) (Fin N) F) (k i : Fin N) (v : Fin N → F) : Fin N → F :=
  fun l =>
    if l = k then (M i k)⁻¹ * v (Equiv.swap k i k)
    else v (Equiv.swap k i l) - M (Equiv.swap k i l) k * ((M i k)⁻¹ * v (Equiv.swap k i k))

/-- The row operation as a linear map. -/
def opL (M : Matrix (Fin N) (Fin N) F) (k i : Fin N) : (Fin N → F) →ₗ[F] (Fin N → F) where
  toFun := op M k i
  map_add' v w := by
    funext l
    simp only [op, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := by
    funext l
    simp only [op, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem opL_injective (M : Matrix (Fin N) (Fin N) F) (k i : Fin N) (hpiv : M i k ≠ 0) :
    Function.Injective (opL M k i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hk : v (Equiv.swap k i k) = 0 := by
    have := congrFun hv k
    simp only [opL, LinearMap.coe_mk, AddHom.coe_mk, op, ↓reduceIte, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hpiv)
  have hall : ∀ l, v (Equiv.swap k i l) = 0 := by
    intro l
    by_cases hl : l = k
    · subst hl
      exact hk
    · have := congrFun hv l
      simp only [opL, LinearMap.coe_mk, AddHom.coe_mk, op, hl, ↓reduceIte, hk, mul_zero,
        sub_zero, Pi.zero_apply] at this
      exact this
  funext t
  have := hall (Equiv.swap k i t)
  rwa [Equiv.swap_apply_self] at this

/-- One stage: process column `k`, if it has a pivot. -/
noncomputable def step (S : State F N) (k : Fin N) : Option (State F N) :=
  (pivot S.M k).map fun i =>
    ⟨fun l j => op S.M k i (fun t => S.M t j) l, op S.M k i S.r⟩

/-- The stages: `run A y k` is the system once columns `0, …, k - 1` are
processed, or `none` if one of them had no pivot. -/
noncomputable def run (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) : ℕ → Option (State F N)
  | 0 => some ⟨A, y⟩
  | k + 1 => (run A y k).bind fun S => if h : k < N then step S ⟨k, h⟩ else some S

/-! ### The invariant -/

/-- The invariant of stage `k`: the matrix and the right-hand side are images
of those of the system under one injective linear map, and the columns before
`k` are unit vectors. -/
def Inv (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) (k : ℕ) (S : State F N) : Prop :=
  (∃ T : (Fin N → F) →ₗ[F] (Fin N → F), Function.Injective T ∧
    (∀ j, (fun l => S.M l j) = T (fun l => A l j)) ∧ S.r = T y) ∧
  ∀ j : Fin N, (j : ℕ) < k → ∀ l, S.M l j = if l = j then 1 else 0

theorem inv_zero (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) : Inv A y 0 ⟨A, y⟩ :=
  ⟨⟨LinearMap.id, Function.injective_id, fun _ => rfl, rfl⟩,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem inv_step {A : Matrix (Fin N) (Fin N) F} {y : Fin N → F} {S S' : State F N} {k : Fin N}
    (hS : Inv A y k S) (h : step S k = some S') : Inv A y (k + 1) S' := by
  obtain ⟨⟨T, hT, hcol, hr⟩, hunit⟩ := hS
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨hki, hpiv, -⟩ := (pivot_eq_some_iff _ _ _).mp hi
  refine ⟨⟨(opL S.M k i).comp T, (opL_injective _ _ _ hpiv).comp hT, fun j => ?_, ?_⟩, ?_⟩
  · rw [LinearMap.comp_apply, ← hcol j]
    rfl
  · simp only [LinearMap.comp_apply, ← hr]
    rfl
  · intro j hj l
    have hj' : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp hj
    rcases Nat.lt_or_eq_of_le hj' with hlt | heq
    · -- an earlier column stays a unit vector
      have hjk : j ≠ k := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      have hji : j ≠ i := fun e => by
        rw [e] at hlt; exact absurd hki (not_le.mpr (Fin.lt_def.mpr hlt))
      have hcolj := hunit j hlt
      have hk0 : S.M (Equiv.swap k i k) j = 0 := by
        rw [Equiv.swap_apply_left, hcolj]
        simp [Ne.symm hji]
      simp only [op, hk0, mul_zero, sub_zero]
      by_cases hl : l = k
      · subst hl
        simp [Ne.symm hjk]
      · simp only [hl, ↓reduceIte, hcolj]
        congr 1
        exact propext ⟨fun e => by
          rw [← Equiv.swap_apply_of_ne_of_ne hjk hji, ← e, Equiv.swap_apply_self],
          fun e => by rw [e, Equiv.swap_apply_of_ne_of_ne hjk hji]⟩
    · -- the processed column becomes the unit vector
      have hjk : j = k := Fin.ext heq
      subst hjk
      have hii : S.M (Equiv.swap j i j) j = S.M i j := by rw [Equiv.swap_apply_left]
      simp only [op, hii]
      by_cases h1 : l = j
      · simp only [h1, ↓reduceIte]
        exact inv_mul_cancel₀ hpiv
      · simp only [h1, ↓reduceIte]
        rw [inv_mul_cancel₀ hpiv, mul_one, sub_self]

theorem inv_run {A : Matrix (Fin N) (Fin N) F} {y : Fin N → F} :
    ∀ (k : ℕ) (S : State F N), k ≤ N → run A y k = some S → Inv A y k S
  | 0, S, _, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact inv_zero A y
  | k + 1, S, hk, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, h⟩ := h
    have hk' : k < N := hk
    simp only [hk', ↓reduceDIte] at h
    exact inv_step (k := ⟨k, hk'⟩) (inv_run k S₀ (le_of_lt hk') h₀) h

/-! ### When the pivots are found -/

/-- On an invariant stage, a column without pivot makes `A` singular. -/
theorem pivot_isSome {A : Matrix (Fin N) (Fin N) F} {y : Fin N → F} (hA : IsUnit A.det)
    {S : State F N} {k : Fin N} (hS : Inv A y k S) : (pivot S.M k).isSome := by
  classical
  obtain ⟨⟨T, hT, hcol, -⟩, hunit⟩ := hS
  rw [Option.isSome_iff_ne_none]
  intro hnone
  rw [pivot_eq_none_iff] at hnone
  -- a nonzero vector the matrix of the stage sends to zero
  let w : Fin N → F := fun j => if j = k then 1 else if j < k then -S.M j k else 0
  have hMw : S.M *ᵥ w = 0 := by
    funext l
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ x ∈ Finset.univ.erase k, S.M l x * w x =
        ∑ x ∈ Finset.univ.erase k, if x < k then -(S.M l x * S.M x k) else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxk : x ≠ k := Finset.ne_of_mem_erase hx
      simp only [w, hxk, ↓reduceIte]
      split_ifs <;> ring
    rw [hrest]
    simp only [w, ↓reduceIte, mul_one]
    by_cases hlk : l < k
    · rw [Finset.sum_eq_single_of_mem l (by simp [ne_of_lt hlk])]
      · simp only [hlk, ↓reduceIte, hunit l hlk l]
        ring
      · intro x _ hxl
        split_ifs with hx
        · simp only [hunit x hx l, Ne.symm hxl, ↓reduceIte]
          ring
        · rfl
    · rw [hnone l (not_lt.mp hlk)]
      rw [zero_add]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · have hxl : l ≠ x := fun e => by subst e; exact hlk hx
        simp only [hunit x hx l, hxl, ↓reduceIte]
        ring
      · rfl
  have hAw : A *ᵥ w = 0 := by
    apply hT
    rw [map_zero]
    have hlin : T (A *ᵥ w) = S.M *ᵥ w := by
      have hsum : A *ᵥ w = ∑ j, w j • (fun l => A l j) := by
        funext l
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      have hsum' : S.M *ᵥ w = ∑ j, w j • (fun l => S.M l j) := by
        funext l
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hsum, hsum', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hcol j]
    rw [hlin, hMw]
  have hinj := (Matrix.mulVec_injective_iff_isUnit (A := A)).mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
  have h0 : w = 0 := hinj (by rw [hAw, mulVec_zero])
  have := congrFun h0 k
  simp [w] at this

theorem run_isSome_of_isUnit {A : Matrix (Fin N) (Fin N) F} {y : Fin N → F}
    (hA : IsUnit A.det) : ∀ k ≤ N, (run A y k).isSome
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < N := hk
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (run_isSome_of_isUnit hA k (le_of_lt hk'))
    have hinv := inv_run k S (le_of_lt hk') hS
    change ((run A y k).bind _).isSome
    rw [hS, Option.bind_some]
    simp only [hk', ↓reduceDIte, step, Option.isSome_map]
    exact pivot_isSome (k := ⟨k, hk'⟩) hA hinv

/-- At the last stage the matrix is the identity: every column is processed. -/
theorem run_last {A : Matrix (Fin N) (Fin N) F} {y : Fin N → F} {S : State F N}
    (h : run A y N = some S) : S.M = 1 := by
  obtain ⟨-, hunit⟩ := inv_run N S le_rfl h
  funext l j
  rw [hunit j j.isLt l, Matrix.one_apply]

/-- **The right-hand side at the end is the solution.** -/
theorem mulVec_run {A : Matrix (Fin N) (Fin N) F} {y : Fin N → F} {S : State F N}
    (h : run A y N = some S) : A *ᵥ S.r = y := by
  obtain ⟨⟨T, hT, hcol, hr⟩, -⟩ := inv_run N S le_rfl h
  have hM := run_last h
  -- `T ∘ A` is the identity
  have hTA : ∀ v, T (A *ᵥ v) = v := by
    intro v
    have hsum : A *ᵥ v = ∑ j, v j • (fun l => A l j) := by
      funext l
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum, map_sum]
    simp_rw [map_smul, ← hcol, hM]
    funext l
    simp [Finset.sum_apply, Matrix.one_apply]
  apply hT
  rw [hTA, hr]

/-- If every pivot is found, `A` is invertible. -/
theorem isUnit_of_run {A : Matrix (Fin N) (Fin N) F} {y : Fin N → F} {S : State F N}
    (h : run A y N = some S) : IsUnit A.det := by
  classical
  obtain ⟨⟨T, hT, hcol, -⟩, -⟩ := inv_run N S le_rfl h
  have hM := run_last h
  have hinj : Function.Injective (A *ᵥ ·) := by
    intro v w hvw
    have hTA : ∀ v, T (A *ᵥ v) = v := by
      intro v
      have hsum : A *ᵥ v = ∑ j, v j • (fun l => A l j) := by
        funext l
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hsum, map_sum]
      simp_rw [map_smul, ← hcol, hM]
      funext l
      simp [Finset.sum_apply, Matrix.one_apply]
    rw [← hTA v, ← hTA w]
    exact congrArg T hvw
  exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-- **Every pivot is found exactly when the matrix is invertible.** -/
theorem run_isSome_iff (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) :
    (run A y N).isSome ↔ IsUnit A.det := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp h
    exact isUnit_of_run hS
  · intro hA
    exact run_isSome_of_isUnit hA N le_rfl

/-! ### The stages as a total function -/

/-- The stages, as a total function: a column without pivot leaves the stage
unchanged. This is what an induction computes; whether every pivot was found
is a separate test (`DescriptiveComplexity.GaussJordan.run_eq`). -/
noncomputable def runT (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) : ℕ → State F N
  | 0 => ⟨A, y⟩
  | k + 1 => if h : k < N then (step (runT A y k) ⟨k, h⟩).getD (runT A y k) else runT A y k

/-- **One stage on one column**: the row operation of the pivot, if there is
one; otherwise the column unchanged. -/
noncomputable def colStep (M : Matrix (Fin N) (Fin N) F) (k : Fin N) (v : Fin N → F) :
    Fin N → F :=
  match pivot M k with
  | some i => op M k i v
  | none => v

theorem runT_succ_M (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) {n : ℕ} (hn : n < N)
    (l j : Fin N) :
    (runT A y (n + 1)).M l j = colStep (runT A y n).M ⟨n, hn⟩ (fun t => (runT A y n).M t j) l := by
  simp only [runT, hn, ↓reduceDIte, step, colStep]
  cases pivot (runT A y n).M ⟨n, hn⟩ <;> rfl

theorem runT_succ_r (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) {n : ℕ} (hn : n < N)
    (l : Fin N) :
    (runT A y (n + 1)).r l = colStep (runT A y n).M ⟨n, hn⟩ (runT A y n).r l := by
  simp only [runT, hn, ↓reduceDIte, step, colStep]
  cases pivot (runT A y n).M ⟨n, hn⟩ <;> rfl

/-- **The stages and their total version**: the stages are those of the total
version as long as every pivot is found, and missing otherwise. -/
theorem run_eq (A : Matrix (Fin N) (Fin N) F) (y : Fin N → F) (k : ℕ) :
    run A y k = if ∀ j (h : j < N), j < k → (pivot (runT A y j).M ⟨j, h⟩).isSome then
      some (runT A y k) else none := by
  induction k with
  | zero => simp [run, runT]
  | succ k ih =>
    by_cases hc : ∀ j (h : j < N), j < k → (pivot (runT A y j).M ⟨j, h⟩).isSome
    · rw [ite_eq_left hc] at ih
      change (run A y k).bind _ = _
      rw [ih, Option.bind_some]
      by_cases hk : k < N
      · simp only [runT, hk, ↓reduceDIte]
        by_cases hp : (pivot (runT A y k).M ⟨k, hk⟩).isSome
        · have hc' : ∀ j (h : j < N), j < k + 1 → (pivot (runT A y j).M ⟨j, h⟩).isSome := by
            intro j h hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact hc j h hj
            · exact hp
          rw [ite_eq_left hc']
          obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp
          simp [step, hi]
        · have hc' : ¬ ∀ j (h : j < N), j < k + 1 →
              (pivot (runT A y j).M ⟨j, h⟩).isSome := fun h => hp (h k hk (Nat.lt_succ_self k))
          rw [ite_eq_right hc']
          simp only [Option.not_isSome_iff_eq_none] at hp
          simp [step, hp]
      · have hc' : ∀ j (h : j < N), j < k + 1 → (pivot (runT A y j).M ⟨j, h⟩).isSome :=
          fun j h _ => hc j h (lt_of_lt_of_le h (not_lt.mp hk))
        simp only [runT, hk, ↓reduceDIte, ite_eq_left hc']
    · rw [ite_eq_right hc] at ih
      change (run A y k).bind _ = _
      rw [ih, Option.bind_none, ite_eq_right fun h => hc fun j hj hjk => h j hj (by omega)]

end GaussJordan

end DescriptiveComplexity
