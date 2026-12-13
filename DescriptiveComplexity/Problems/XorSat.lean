/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.CliqueFamily.Defs
public import DescriptiveComplexity.Hierarchy
public import DescriptiveComplexity.Counting.Solve.EchelonSweep
import DescriptiveComplexity.FixedPointInflationaryLFP

/-!
# XOR-SAT: linear equations over the two-element field

An instance is a marked graph read as a system of linear equations over the
two-element field, one equation and one unknown per element: the equation of
`i` says that the sum of the unknowns of the successors of `i` is one exactly
when `i` is marked. A solution is the set of unknowns set to one
(`DescriptiveComplexity.XorSolOn`); XOR-SAT
(`DescriptiveComplexity.XorSat`) asks whether there is one.

`DescriptiveComplexity.xorSat_mem_PTIME`: XOR-SAT is in PTIME, by Gauss–Jordan
elimination written in FO(≤, IFP)
(`DescriptiveComplexity.Echelon.Sys2.exists_stepDef`) and the capture
theorem `DescriptiveComplexity.ifpDefinable_iff_mem_PTIME`. Only membership
is shown: XOR-SAT is not expected to be PTIME-complete.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

/-! ### Solutions -/

section Generic

variable {A B : Type}

/-- **A solution of the system** of the relations `Adjp` and `Kp` over the
two-element field: the set `X` of unknowns set to one, such that every element
has an odd number of `Adjp`-successors in `X` exactly when it satisfies
`Kp`. -/
def XorSolOn (Adjp : A → A → Prop) (Kp : A → Prop) (X : Set A) : Prop :=
  ∀ i, Odd {j | Adjp i j ∧ j ∈ X}.ncard ↔ Kp i

theorem XorSolOn.image (e : A ≃ B) {Adjp : A → A → Prop} {Kp : A → Prop}
    {Adjq : B → B → Prop} {Kq : B → Prop} (hadj : ∀ a b, Adjp a b ↔ Adjq (e a) (e b))
    (hK : ∀ a, Kp a ↔ Kq (e a)) {X : Set A} (h : XorSolOn Adjp Kp X) :
    XorSolOn Adjq Kq (e '' X) := by
  intro i
  have hset : {j | Adjq i j ∧ j ∈ e '' X} = e '' {j | Adjp (e.symm i) j ∧ j ∈ X} := by
    ext j
    constructor
    · rintro ⟨hj, x, hx, rfl⟩
      exact ⟨x, ⟨by rwa [hadj, e.apply_symm_apply], hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨by rwa [hadj, e.apply_symm_apply] at hx1, x, hx2, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective, h, hK, e.apply_symm_apply]

/-- Having a solution is invariant under a bijection preserving the
relations. -/
theorem exists_xorSolOn_equiv_iff (e : A ≃ B) {Adjp : A → A → Prop} {Kp : A → Prop}
    {Adjq : B → B → Prop} {Kq : B → Prop} (hadj : ∀ a b, Adjp a b ↔ Adjq (e a) (e b))
    (hK : ∀ a, Kp a ↔ Kq (e a)) :
    (∃ X, XorSolOn Adjp Kp X) ↔ ∃ Y, XorSolOn Adjq Kq Y := by
  refine ⟨fun ⟨X, h⟩ => ⟨_, h.image e hadj hK⟩, fun ⟨Y, h⟩ => ⟨_, h.image e.symm ?_ ?_⟩⟩
  · intro a b
    rw [hadj, e.apply_symm_apply, e.apply_symm_apply]
  · intro a
    rw [hK, e.apply_symm_apply]

/-- An element of the two-element field is the indicator of being nonzero. -/
theorem zmod2_eq_ite_iff (z : ZMod 2) (p : Prop) [Decidable p] :
    z = (if p then 1 else 0) ↔ (z ≠ 0 ↔ p) := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h z with rfl | rfl <;> by_cases hp : p <;> simp [hp]

/-- **The same system, with sums in the two-element field.** -/
theorem exists_xorSolOn_iff_sum [Fintype A] (Adjp : A → A → Prop) (Kp : A → Prop)
    [DecidableRel Adjp] [DecidablePred Kp] :
    (∃ X, XorSolOn Adjp Kp X) ↔
      ∃ x : A → ZMod 2, ∀ i, ∑ j, (if Adjp i j then 1 else 0) * x j = if Kp i then 1 else 0 := by
  classical
  have hsum : ∀ (X : Set A) i, ∑ j, (if Adjp i j then (1 : ZMod 2) else 0) *
      (if j ∈ X then 1 else 0) = ({j | Adjp i j ∧ j ∈ X}.ncard : ZMod 2) := by
    intro X i
    simp only [ite_zero_mul_ite_zero, mul_one]
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hodd : ∀ (n : ℕ) (p : Prop) [Decidable p],
      (n : ZMod 2) = (if p then 1 else 0) ↔ (Odd n ↔ p) := by
    intro n p _
    rw [zmod2_eq_ite_iff, ZMod.natCast_ne_zero_iff_odd]
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨fun j => if j ∈ X then 1 else 0, fun i => ?_⟩
    rw [hsum, hodd]
    exact hX i
  · rintro ⟨x, hx⟩
    obtain ⟨X, hXd⟩ : ∃ X : Set A, X = {j | x j ≠ 0} := ⟨_, rfl⟩
    refine ⟨X, fun i => ?_⟩
    have hxe : ∀ j, x j = if j ∈ X then 1 else 0 :=
      fun j => (zmod2_eq_ite_iff (x j) _).mpr (by rw [hXd]; exact Iff.rfl)
    have := hx i
    simp only [hxe] at this
    rw [hsum, hodd] at this
    exact this

end Generic

/-! ### The problem -/

section Problem

variable {A B : Type} [Language.markedGraph.Structure A] [Language.markedGraph.Structure B]

variable (A) in
/-- A marked graph has a solution, read as a system over the two-element
field. -/
def HasXorSolution : Prop :=
  Finite A ∧ ∃ X : Set A, XorSolOn (MGAdj (A := A)) (MGMarked (A := A)) X

/-- Having a solution is isomorphism-invariant. -/
theorem hasXorSolution_iso (e : A ≃[Language.markedGraph] B) :
    HasXorSolution A ↔ HasXorSolution B :=
  and_congr e.toEquiv.finite_iff (exists_xorSolOn_equiv_iff e.toEquiv
    (fun a b => relMap_equiv₂ e mgAdj a b) (fun a => relMap_equiv₁ e mgMarked a))

end Problem

/-- **XOR-SAT**, as a problem on marked graphs: has the system over the
two-element field a solution? -/
def XorSat : DecisionProblem Language.markedGraph where
  Holds := fun A inst => @HasXorSolution A inst
  iso_invariant := fun e => hasXorSolution_iso e

/-! ### Membership in PTIME -/

namespace XorSatPTIME

/-- The system of a marked graph, on the `1`-tuples. -/
noncomputable def sys : Echelon.Sys2 Language.markedGraph 1 where
  a := LHom.sumInl.onFormula (Relations.formula₂ mgAdj (Term.var (Sum.inl 0))
    (Term.var (Sum.inr 0)))
  y := LHom.sumInl.onFormula (Relations.formula₁ mgMarked (Term.var 0))

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

/-- The tuple of length one. -/
def tup : A ≃ Lex (Fin 1 → A) :=
  (Equiv.funUnique (Fin 1) A).symm.trans toLex

open Classical in
theorem sys_M (i j : A) : (sys.st A).M (tup i) (tup j) = if MGAdj i j then 1 else 0 := by
  rw [zmod2_eq_ite_iff, Echelon.Sys2.st_M_ne]
  refine (LHom.realize_onFormula _ _).trans ?_
  rw [Formula.realize_rel₂]
  rfl

open Classical in
theorem sys_r (i : A) : (sys.st A).r (tup i) = if MGMarked i then 1 else 0 := by
  rw [zmod2_eq_ite_iff, Echelon.Sys2.st_r_ne]
  refine (LHom.realize_onFormula _ _).trans ?_
  rw [Formula.realize_rel₁]
  rfl

end XorSatPTIME

open XorSatPTIME in
/-- **XOR-SAT is in PTIME**, by Gauss–Jordan elimination over the two-element
field. -/
theorem xorSat_mem_PTIME : XorSat ∈ PTIME := by
  obtain ⟨d, hd⟩ := sys.exists_stepDef
  refine (ifpDefinable_iff_mem_PTIME _).mp ⟨d, fun A _ _ _ _ => ?_⟩
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (Lex (Fin 1 → A))
  rw [hd A, ← Echelon.solvable_iff]
  change Finite A ∧ _ ↔ _
  rw [and_iff_right (show Finite A from inferInstance), exists_xorSolOn_iff_sum]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun J => x (tup.symm J), fun I => ?_⟩
    obtain ⟨i, rfl⟩ := tup.surjective I
    rw [← Equiv.sum_comp tup, sys_r]
    simp only [sys_M, Equiv.symm_apply_apply]
    exact hx i
  · rintro ⟨X, hX⟩
    refine ⟨fun j => X (tup j), fun i => ?_⟩
    have := hX (tup i)
    rw [← Equiv.sum_comp tup, sys_r] at this
    simpa only [sys_M] using this

end DescriptiveComplexity
