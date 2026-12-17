/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Set.Finite.Lemmas
public import DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.OrderWalk

/-!
# Gauss–Jordan elimination on systems that may be singular

The semantic layer of the solver of systems that may be singular, or not
square: no formula appears here. A system `M · X = r` over a field has its
rows and its columns indexed by two finite linear orders; it is transformed
column by column, in the order of the columns. A row **leads** at a column
when its entry there is its first nonzero one, and at column `k`:

* the **pivot** is the least row leading at `k`
  (`DescriptiveComplexity.Echelon.IsPiv`), if there is one;
* the multiple of the pivot row that clears column `k` is subtracted from every
  other row (`DescriptiveComplexity.Echelon.elim`), the same operation being
  applied to the right-hand side; with no pivot, nothing changes.

Unlike the elimination of `DescriptiveComplexity.GaussJordan`, rows are never
exchanged and a column without pivot is skipped, so the stage of a column
reads the stage before it at a bounded number of places whatever the system.

`DescriptiveComplexity.Echelon.solvable_iff`: the system has a solution
exactly when every row that is zero at the end has a zero right-hand side. The
proof keeps one invariant: the matrix and the right-hand side of a stage are
the images of those of the system under one injective linear map, and a row
leading at a column already processed is the only one nonzero there.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Echelon

variable {F : Type} [Field F] {R C : Type} [LinearOrder R] [LinearOrder C]

/-- A stage: a matrix and a right-hand side. -/
structure St (F R C : Type) where
  /-- The matrix. -/
  M : R → C → F
  /-- The right-hand side. -/
  r : R → F

/-- Row `i` **leads** at column `k`: its entry there is its first nonzero one. -/
def Lead (M : R → C → F) (i : R) (k : C) : Prop :=
  M i k ≠ 0 ∧ ∀ j < k, M i j = 0

/-- Row `p` is the **pivot** of column `k`: the least row leading there. -/
def IsPiv (M : R → C → F) (k : C) (p : R) : Prop :=
  Lead M p k ∧ ∀ i < p, ¬Lead M i k

/-- **The row operation of a stage**, applied to a column `v`: subtract from
every row `i` other than the pivot `p` the multiple of row `p` that clears the
entry of `M` in column `k`. -/
def elim (M : R → C → F) (k : C) (p : R) (v : R → F) : R → F :=
  fun i => if i = p then v i else v i - M i k * (M p k)⁻¹ * v p

/-- The row operation as a linear map. -/
def elimL (M : R → C → F) (k : C) (p : R) : (R → F) →ₗ[F] (R → F) where
  toFun := elim M k p
  map_add' v w := by
    funext i
    simp only [elim, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a v := by
    funext i
    simp only [elim, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [LinearOrder C] in
theorem elimL_injective (M : R → C → F) (k : C) (p : R) : Function.Injective (elimL M k p) := by
  intro v w h
  have hp : v p = w p := by
    have := congrFun h p
    simpa [elimL, elim] using this
  funext i
  have := congrFun h i
  by_cases hi : i = p
  · subst hi
    exact hp
  · simp only [elimL, elim, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceIte, hp] at this
    simpa using this

open Classical in
/-- **One stage**: process column `k`, if it has a pivot. -/
noncomputable def step (S : St F R C) (k : C) : St F R C :=
  if h : ∃ p, IsPiv S.M k p then
    ⟨fun i j => elim S.M k h.choose (fun t => S.M t j) i, elim S.M k h.choose S.r⟩
  else S

omit [LinearOrder R] in
theorem lead_unique {M : R → C → F} {i : R} {k k' : C} (h : Lead M i k) (h' : Lead M i k') :
    k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd (h'.2 k hlt) h.1
  · exact heq
  · exact absurd (h.2 k' hgt) h'.1

theorem isPiv_unique {M : R → C → F} {k : C} {p p' : R} (h : IsPiv M k p) (h' : IsPiv M k p') :
    p = p' := by
  rcases lt_trichotomy p p' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 p hlt)
  · exact heq
  · exact absurd h'.1 (h.2 p' hgt)

theorem exists_isPiv [Finite R] {M : R → C → F} {k : C} {i : R} (h : Lead M i k) :
    ∃ p, IsPiv M k p := by
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image {i | Lead M i k} id (Set.toFinite _) ⟨i, h⟩
  exact ⟨p, hp, fun i hi hl => absurd (hmin i hl) (not_le.mpr hi)⟩

omit [LinearOrder R] in
theorem exists_lead_of_ne [Finite C] {M : R → C → F} {i : R} {j : C} (h : M i j ≠ 0) :
    ∃ k, Lead M i k := by
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image {j | M i j ≠ 0} id (Set.toFinite _) ⟨j, h⟩
  exact ⟨k, hk, fun j hj => by_contra fun hne => absurd (hmin j hne) (not_le.mpr hj)⟩

theorem step_of_isPiv {S : St F R C} {k : C} {p : R} (h : IsPiv S.M k p) :
    step S k = ⟨fun i j => elim S.M k p (fun t => S.M t j) i, elim S.M k p S.r⟩ := by
  unfold step
  split
  · rename_i he
    rw [isPiv_unique he.choose_spec h]
  · exact absurd (⟨p, h⟩ : ∃ p, IsPiv S.M k p) ‹_›

theorem step_of_not {S : St F R C} {k : C} (h : ¬∃ p, IsPiv S.M k p) : step S k = S := by
  unfold step
  split
  · exact absurd ‹_› h
  · rfl

/-! ### The stages -/

section Stages

variable [Finite C]

/-- Every rank below the cardinality is the rank of a column. -/
theorem exists_orank {n : ℕ} (h : n < Nat.card C) : ∃ k : C, orank k = n :=
  exists_orank_eq h

/-- The stages: `stageN S₀ n` is the system once the columns of rank less than
`n` are processed. -/
noncomputable def stageN (S₀ : St F R C) : ℕ → St F R C
  | 0 => S₀
  | n + 1 => if h : n < Nat.card C then step (stageN S₀ n) (exists_orank h).choose
      else stageN S₀ n

/-- **The stage after a column** is the step of that column on the stage
before it. -/
theorem stageN_succ_orank (S₀ : St F R C) (k : C) :
    stageN S₀ (orank k + 1) = step (stageN S₀ (orank k)) k := by
  have h := orank_lt_card k
  simp only [stageN, h, ↓reduceDIte]
  rw [orank_inj (exists_orank h).choose_spec]

/-- The invariant of stage `n`: the matrix and the right-hand side are images
of those of the system under one injective linear map, and a row leading at a
column of rank less than `n` is the only one nonzero there. -/
def Inv (S₀ : St F R C) (n : ℕ) (S : St F R C) : Prop :=
  (∃ T : (R → F) →ₗ[F] (R → F), Function.Injective T ∧
    (∀ j, (fun i => S.M i j) = T fun i => S₀.M i j) ∧ S.r = T S₀.r) ∧
  ∀ c : C, orank c < n → ∀ i, Lead S.M i c → ∀ i', i' ≠ i → S.M i' c = 0

omit [LinearOrder R] [Finite C] in
theorem inv_zero (S₀ : St F R C) : Inv S₀ 0 S₀ :=
  ⟨⟨LinearMap.id, Function.injective_id, fun _ => rfl, rfl⟩,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

omit [Finite C] in
/-- Columns before the pivot's are not changed by the step of its column. -/
theorem elim_of_lt {M : R → C → F} {k : C} {p : R} (hp : Lead M p k) {j : C} (hj : j < k)
    (i : R) : elim M k p (fun t => M t j) i = M i j := by
  simp only [elim, hp.2 j hj, mul_zero, sub_zero, ite_self]

omit [Finite C] in
/-- The column of the pivot is cleared outside the pivot row. -/
theorem elim_col {M : R → C → F} {k : C} {p : R} (hp : Lead M p k) {i : R} (hi : i ≠ p) :
    elim M k p (fun t => M t k) i = 0 := by
  simp only [elim, hi, ↓reduceIte]
  rw [mul_assoc, inv_mul_cancel₀ hp.1, mul_one, sub_self]

theorem inv_step [Finite R] {S₀ S : St F R C} {k : C} (h : Inv S₀ (orank k) S) :
    Inv S₀ (orank k + 1) (step S k) := by
  obtain ⟨⟨T, hT, hM, hr⟩, hU⟩ := h
  by_cases hex : ∃ p, IsPiv S.M k p
  · obtain ⟨p, hp⟩ := hex
    rw [step_of_isPiv hp]
    refine ⟨⟨(elimL S.M k p).comp T, (elimL_injective S.M k p).comp hT, fun j => ?_, ?_⟩, ?_⟩
    · change elim S.M k p (fun t => S.M t j) = elimL S.M k p (T _)
      rw [← hM j]
      rfl
    · change elim S.M k p S.r = elimL S.M k p (T _)
      rw [← hr]
      rfl
    · intro c hc i hi i' hi'
      have hlt : ∀ j < k, ∀ t, elim S.M k p (fun t => S.M t j) t = S.M t j :=
        fun j hj t => elim_of_lt hp.1 hj t
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
      · have hck : c < k := (orank_le_iff.mp hc.le).lt_of_ne fun h => by rw [h] at hc; omega
        have hl : Lead S.M i c := by
          refine ⟨by simpa [hlt c hck] using hi.1, fun j hj => ?_⟩
          have := hi.2 j hj
          simpa [hlt j (hj.trans hck)] using this
        simp only [hlt c hck]
        exact hU c hc i hl i' hi'
      · have hck : c = k := orank_inj hc
        subst hck
        have hip : i = p := by
          by_contra hne
          exact hi.1 (elim_col hp.1 hne)
        subst hip
        exact elim_col hp.1 hi'
  · rw [step_of_not hex]
    refine ⟨⟨T, hT, hM, hr⟩, fun c hc i hi i' hi' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
    · exact hU c hc i hi i' hi'
    · have hck : c = k := orank_inj hc
      subst hck
      exact absurd (exists_isPiv hi) hex

theorem inv_stageN [Finite R] (S₀ : St F R C) (n : ℕ) : Inv S₀ n (stageN S₀ n) := by
  induction n with
  | zero => exact inv_zero S₀
  | succ n ih =>
    by_cases h : n < Nat.card C
    · obtain ⟨k, hk⟩ := exists_orank_eq h
      subst hk
      rw [stageN_succ_orank]
      exact inv_step ih
    · simp only [stageN, h, ↓reduceDIte]
      refine ⟨ih.1, fun c hc => ih.2 c ?_⟩
      have := orank_lt_card c
      omega

/-- The last stage: every column processed. -/
noncomputable abbrev last (S₀ : St F R C) : St F R C :=
  stageN S₀ (Nat.card C)

variable [Fintype C]

omit [LinearOrder R] [LinearOrder C] [Finite C] in
/-- A linear map applied to a combination of columns. -/
private theorem mulVec_map {S₀ S : St F R C} (T : (R → F) →ₗ[F] (R → F))
    (hM : ∀ j, (fun i => S.M i j) = T fun i => S₀.M i j) (X : C → F) :
    (fun i => ∑ j, S.M i j * X j) = T fun i => ∑ j, S₀.M i j * X j := by
  have h1 : (fun i => ∑ j, S.M i j * X j) = ∑ j, X j • fun i => S.M i j := by
    funext i
    simp [Finset.sum_apply, mul_comm]
  have h2 : (fun i => ∑ j, S₀.M i j * X j) = ∑ j, X j • fun i => S₀.M i j := by
    funext i
    simp [Finset.sum_apply, mul_comm]
  rw [h1, h2, map_sum]
  simp only [map_smul, hM]

/-- **A system has a solution exactly when every row that is zero at the end
has a zero right-hand side.** -/
theorem solvable_iff [Finite R] (S₀ : St F R C) :
    (∃ X : C → F, ∀ i, ∑ j, S₀.M i j * X j = S₀.r i) ↔
      ∀ i, (∀ j, (last S₀).M i j = 0) → (last S₀).r i = 0 := by
  obtain ⟨⟨T, hT, hM, hr⟩, hU⟩ := inv_stageN S₀ (Nat.card C)
  have hU' : ∀ c i, Lead (last S₀).M i c → ∀ i', i' ≠ i → (last S₀).M i' c = 0 :=
    fun c => hU c (orank_lt_card c)
  constructor
  · rintro ⟨X, hX⟩ i hi
    have hX' : (fun i => ∑ j, S₀.M i j * X j) = S₀.r := funext hX
    have := congrFun (mulVec_map T hM X) i
    rw [hX', ← hr] at this
    rw [← this]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (stageN S₀ (Nat.card C)).M i j = 0 from hi j, zero_mul]
  · intro h
    classical
    have := Fintype.ofFinite R
    let S := last S₀
    let X : C → F := fun j => ∑ i, if Lead S.M i j then (S.M i j)⁻¹ * S.r i else 0
    have hXl : ∀ c i, Lead S.M i c → X c = (S.M i c)⁻¹ * S.r i := by
      intro c i hc
      change (∑ i, if Lead S.M i c then (S.M i c)⁻¹ * S.r i else 0) = _
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hc]
      · intro i' _ hi'
        exact ite_eq_right fun hl => hl.1 (hU' c i hc i' hi')
      · exact fun h => absurd (Finset.mem_univ i) h
    have hX0 : ∀ c, (¬∃ i, Lead S.M i c) → X c = 0 :=
      fun c hc => Finset.sum_eq_zero fun i _ => ite_eq_right fun hl => hc ⟨i, hl⟩
    have hrow : ∀ i, ∑ j, S.M i j * X j = S.r i := by
      intro i
      by_cases hz : ∀ j, S.M i j = 0
      · rw [Finset.sum_eq_zero fun j _ => by rw [hz j, zero_mul]]
        exact (h i hz).symm
      · push Not at hz
        obtain ⟨j₀, hj₀⟩ := hz
        obtain ⟨c, hc⟩ := exists_lead_of_ne hj₀
        rw [Finset.sum_eq_single c, hXl c i hc, ← mul_assoc, mul_inv_cancel₀ hc.1, one_mul]
        · intro j _ hjc
          by_cases hj : ∃ i', Lead S.M i' j
          · obtain ⟨i', hi'⟩ := hj
            have hne : i' ≠ i := fun he => hjc (lead_unique (he ▸ hi') hc)
            rw [hU' j i' hi' i (Ne.symm hne), zero_mul]
          · rw [hX0 j hj, mul_zero]
        · exact fun h => absurd (Finset.mem_univ c) h
    refine ⟨X, fun i => ?_⟩
    have hfin : (fun i => ∑ j, S.M i j * X j) = S.r := funext hrow
    rw [mulVec_map T hM X, hr] at hfin
    exact congrFun (hT hfin) i

end Stages

end Echelon

end DescriptiveComplexity
