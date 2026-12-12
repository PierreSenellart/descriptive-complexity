/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.Modular

/-!
# A stage of Gauss–Jordan elimination, read on graphs of functions

The bridge between the semantic layer
(`DescriptiveComplexity.GaussJordan.colStep`) and the formulas of the
solver. A formula does not compute values: it relates tuples. Here the
entries of a stage are given by their **graphs**, relations between indices
and values, and the values by a map `z` onto `ZMod p` from a type of codes,
of which only the `valid` ones count. The predicate
`DescriptiveComplexity.GaussJordan.NewP` is the shape of the formula of a
stage, with the graphs, the arithmetic of `ZMod p` and the test of zero as
parameters; `DescriptiveComplexity.GaussJordan.newP_iff` says that it is the
graph of the next stage when the parameters are what they should be.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace GaussJordan

variable {Ix Val : Type} [LinearOrder Ix]

section Shapes

variable (Prev : Ix → Ix → Val → Prop) (Col : Ix → Val → Prop) (nz : Val → Prop)
  (Inv : Val → Val → Prop) (Mul Add : Val → Val → Val → Prop)

/-- “Row `I` is the pivot of column `K`”, read on the graph `Prev` of the
matrix: it is at least `K`, its entry in column `K` is nonzero, and no row
from `K` on is smaller with that property. -/
def PivP (K I : Ix) : Prop :=
  K ≤ I ∧ (∃ U, Prev I K U ∧ nz U) ∧ ∀ I', K ≤ I' → (∃ U, Prev I' K U ∧ nz U) → I ≤ I'

/-- “`V` is the entry of row `I` of the column `Col` after the row operation
of the pivot `Ip` of column `K`.” Row `K` receives the pivot row divided by
the pivot; every other row `I` receives row `S` (the exchanged one: `K` when
`I` is the pivot row, `I` otherwise) minus its multiple that clears column
`K`. -/
def OpP (K Ip I : Ix) (V : Val) : Prop :=
  (I = K ∧ ∃ U C X, Prev Ip K U ∧ Inv U C ∧ Col Ip X ∧ Mul C X V) ∨
  (I ≠ K ∧ ∃ S, ((I = Ip ∧ S = K) ∨ (I ≠ Ip ∧ S = I)) ∧
    ∃ U C X T Y B T₂, Prev Ip K U ∧ Inv U C ∧ Col Ip X ∧ Mul C X T ∧
      Col S Y ∧ Prev S K B ∧ Mul B T T₂ ∧ Add V T₂ Y)

/-- **The shape of the formula of a stage**: the entry after the row operation
of the pivot if there is one, the entry unchanged otherwise. -/
def NewP (K I : Ix) (V : Val) : Prop :=
  (∃ Ip, PivP Prev nz K Ip ∧ OpP Prev Col Inv Mul Add K Ip I V) ∨
    ((¬∃ Ip, PivP Prev nz K Ip) ∧ Col I V)

end Shapes

variable {N : ℕ} (ix : Ix ≃o Fin N) {p : ℕ} [Fact p.Prime] {valid : Val → Prop}
  {z : Val → ZMod p}
  {Prev : Ix → Ix → Val → Prop} {Col : Ix → Val → Prop} {nz : Val → Prop}
  {Inv : Val → Val → Prop} {Mul Add : Val → Val → Val → Prop}
  {M : Matrix (Fin N) (Fin N) (ZMod p)} {c : Fin N → ZMod p}

/-- What the parameters of the shape of a stage should be: graphs of a matrix
and of a column, a test of zero, and the arithmetic of `ZMod p`, with every
value the image of a valid code. -/
structure Graphs (valid : Val → Prop) (z : Val → ZMod p) (Prev : Ix → Ix → Val → Prop)
    (Col : Ix → Val → Prop) (nz : Val → Prop) (Inv : Val → Val → Prop)
    (Mul Add : Val → Val → Val → Prop) (M : Matrix (Fin N) (Fin N) (ZMod p))
    (c : Fin N → ZMod p) : Prop where
  prev : ∀ I J U, Prev I J U ↔ valid U ∧ z U = M (ix I) (ix J)
  col : ∀ I U, Col I U ↔ valid U ∧ z U = c (ix I)
  nz : ∀ U, valid U → (nz U ↔ z U ≠ 0)
  inv : ∀ U C, Inv U C ↔ valid C ∧ z U * z C = 1
  mul : ∀ X Y Z, Mul X Y Z ↔ valid Z ∧ z Z = z X * z Y
  add : ∀ X Y Z, Add X Y Z ↔ valid X ∧ valid Z ∧ z Z = z X + z Y
  surj : ∀ x : ZMod p, ∃ U, valid U ∧ z U = x

variable {ix}

theorem Graphs.nonzero (h : Graphs ix valid z Prev Col nz Inv Mul Add M c) (I K : Ix) :
    (∃ U, Prev I K U ∧ nz U) ↔ M (ix I) (ix K) ≠ 0 := by
  constructor
  · rintro ⟨U, hU, hnz⟩
    obtain ⟨hv, hz⟩ := (h.prev I K U).mp hU
    rw [← hz]
    exact (h.nz U hv).mp hnz
  · intro hne
    obtain ⟨U, hv, hz⟩ := h.surj (M (ix I) (ix K))
    exact ⟨U, (h.prev I K U).mpr ⟨hv, hz⟩, (h.nz U hv).mpr (hz ▸ hne)⟩

theorem Graphs.pivP_iff (h : Graphs ix valid z Prev Col nz Inv Mul Add M c) (K I : Ix) :
    PivP Prev nz K I ↔ pivot M (ix K) = some (ix I) := by
  rw [pivot_eq_some_iff]
  simp only [PivP, h.nonzero]
  refine ⟨fun ⟨h1, h2, H⟩ => ⟨ix.le_iff_le.mpr h1, h2, fun i' h1' h2' => ?_⟩,
    fun ⟨h1, h2, H⟩ => ⟨ix.le_iff_le.mp h1, h2, fun I' h1' h2' =>
      ix.le_iff_le.mp (H (ix I') (ix.le_iff_le.mpr h1') h2')⟩⟩
  have := H (ix.symm i') (ix.le_symm_apply.mpr h1') (by rwa [OrderIso.apply_symm_apply])
  exact ix.le_symm_apply.mp this

theorem Graphs.exists_pivP_iff (h : Graphs ix valid z Prev Col nz Inv Mul Add M c) (K : Ix) :
    (∃ I, PivP Prev nz K I) ↔ (pivot M (ix K)).isSome := by
  simp only [h.pivP_iff]
  constructor
  · rintro ⟨I, hI⟩
    rw [hI]
    rfl
  · intro hs
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨ix.symm i, by rw [OrderIso.apply_symm_apply]; exact hi⟩

theorem Graphs.opP_iff (h : Graphs ix valid z Prev Col nz Inv Mul Add M c) {K Ip : Ix}
    (hpiv : M (ix Ip) (ix K) ≠ 0) (I : Ix) (V : Val) :
    OpP Prev Col Inv Mul Add K Ip I V ↔ valid V ∧ z V = op M (ix K) (ix Ip) c (ix I) := by
  simp only [OpP, h.prev, h.col, h.inv, h.mul, h.add]
  by_cases hIK : I = K
  · subst hIK
    simp only [op, ↓reduceIte, Equiv.swap_apply_left, true_and, ne_eq, not_true_eq_false,
      false_and, or_false]
    constructor
    · rintro ⟨U, C, X, ⟨-, hU⟩, ⟨-, hUC⟩, ⟨-, hX⟩, hV, hVz⟩
      refine ⟨hV, ?_⟩
      rw [hVz, hX, ← hU, eq_inv_of_mul_eq_one_right hUC]
    · rintro ⟨hV, hVz⟩
      obtain ⟨U, hUv, hU⟩ := h.surj (M (ix Ip) (ix I))
      obtain ⟨C, hCv, hC⟩ := h.surj (M (ix Ip) (ix I))⁻¹
      obtain ⟨X, hXv, hX⟩ := h.surj (c (ix Ip))
      refine ⟨U, C, X, ⟨hUv, hU⟩, ⟨hCv, by rw [hU, hC, mul_inv_cancel₀ hpiv]⟩, ⟨hXv, hX⟩, hV, ?_⟩
      rw [hVz, hC, hX]
  · have hne : ix I ≠ ix K := fun e => hIK (ix.injective e)
    have hσ : Equiv.swap (ix K) (ix Ip) (ix I) = ix (if I = Ip then K else I) := by
      by_cases hIp : I = Ip
      · subst hIp
        simp
      · simp only [hIp, ↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne hne fun e => hIp (ix.injective e)
    simp only [op, hne, ↓reduceIte, Equiv.swap_apply_left, hσ, hIK, false_and, false_or,
      ne_eq, not_false_eq_true, true_and]
    have hS : ∀ S, ((I = Ip ∧ S = K) ∨ (¬I = Ip ∧ S = I)) ↔ S = if I = Ip then K else I := by
      intro S
      by_cases hIp : I = Ip <;> simp [hIp, eq_comm]
    simp only [hS, exists_eq_left]
    set S := if I = Ip then K else I
    constructor
    · rintro ⟨U, C, X, T, Y, B, T₂, ⟨-, hU⟩, ⟨-, hUC⟩, ⟨-, hX⟩, ⟨-, hT⟩, ⟨-, hY⟩, ⟨-, hB⟩,
        ⟨-, hT₂⟩, hV, -, hYz⟩
      refine ⟨hV, ?_⟩
      rw [eq_sub_iff_add_eq, ← hY, hYz, hT₂, hT, hB, hX, ← hU, eq_inv_of_mul_eq_one_right hUC]
    · rintro ⟨hV, hVz⟩
      obtain ⟨U, hUv, hU⟩ := h.surj (M (ix Ip) (ix K))
      obtain ⟨C, hCv, hC⟩ := h.surj (M (ix Ip) (ix K))⁻¹
      obtain ⟨X, hXv, hX⟩ := h.surj (c (ix Ip))
      obtain ⟨T, hTv, hT⟩ := h.surj ((M (ix Ip) (ix K))⁻¹ * c (ix Ip))
      obtain ⟨Y, hYv, hY⟩ := h.surj (c (ix S))
      obtain ⟨B, hBv, hB⟩ := h.surj (M (ix S) (ix K))
      obtain ⟨T₂, hT₂v, hT₂⟩ := h.surj (M (ix S) (ix K) * ((M (ix Ip) (ix K))⁻¹ * c (ix Ip)))
      refine ⟨U, C, X, T, Y, B, T₂, ⟨hUv, hU⟩, ⟨hCv, by rw [hU, hC, mul_inv_cancel₀ hpiv]⟩,
        ⟨hXv, hX⟩, ⟨hTv, by rw [hT, hC, hX]⟩, ⟨hYv, hY⟩, ⟨hBv, hB⟩,
        ⟨hT₂v, by rw [hT₂, hB, hT]⟩, hV, hYv, ?_⟩
      rw [hY, hVz, hT₂]
      ring

/-- **The shape of a stage says the next stage**: when its parameters are the
graphs of a matrix and of a column and the arithmetic of `ZMod p`, it is the
graph of the column after the stage. -/
theorem Graphs.newP_iff (h : Graphs ix valid z Prev Col nz Inv Mul Add M c) (K I : Ix)
    (V : Val) :
    NewP Prev Col nz Inv Mul Add K I V ↔ valid V ∧ z V = colStep M (ix K) c (ix I) := by
  unfold NewP colStep
  rcases hp : pivot M (ix K) with _ | i
  · have hno : ¬∃ Ip, PivP Prev nz K Ip := by
      rw [h.exists_pivP_iff, hp]
      exact Bool.false_ne_true
    rw [or_iff_right fun ⟨Ip, hP, _⟩ => hno ⟨Ip, hP⟩, and_iff_right hno]
    exact h.col I V
  · have hIp : PivP Prev nz K (ix.symm i) := by
      rw [h.pivP_iff, OrderIso.apply_symm_apply]
      exact hp
    have hpiv : M i (ix K) ≠ 0 := ((pivot_eq_some_iff _ _ _).mp hp).2.1
    have huniq : ∀ Ip, PivP Prev nz K Ip ↔ Ip = ix.symm i := by
      intro Ip
      rw [h.pivP_iff, hp, Option.some.injEq, OrderIso.eq_symm_apply]
      exact eq_comm
    simp only [huniq, exists_eq_left]
    rw [or_iff_left fun ⟨hn, _⟩ => hn ⟨_, rfl⟩]
    have := h.opP_iff (Ip := ix.symm i) (K := K) (by rwa [OrderIso.apply_symm_apply]) I V
    rwa [OrderIso.apply_symm_apply] at this

end GaussJordan

end DescriptiveComplexity
