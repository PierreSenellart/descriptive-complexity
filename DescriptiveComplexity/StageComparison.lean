/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Finite

/-!
# The stage comparison of a least fixed point

A monotone operator `T` on the subsets of a finite set reaches its least fixed
point by stages, `∅ ⊆ T ∅ ⊆ T (T ∅) ⊆ …`. The fixed point is not the only set
`T` fixes, so “being a fixed point of `T`” does not single it out, and neither
does any condition on a *set* that one application of `T` can check.

What one application of `T` can check is a condition on a *binary relation*:
the **stage comparison** `DescriptiveComplexity.StageComparison.stageLe`,
relating `q` to `q'` when `q` is derived, and no later than `q'` if `q'` is
derived at all. It is a total preorder on the derived elements, with the
elements never derived above all of them, and it satisfies
`q ≼ q' ↔ q ∈ T {z | z ≺ q'}`: what is below `q'` is what one round derives
from what is strictly below it. These conditions
(`DescriptiveComplexity.StageComparison.IsStageCert`) have the stage comparison
as their only solution: `DescriptiveComplexity.StageComparison.isStageCert_iff`.

So a least fixed point has a certificate that a first-order sentence checks and
that exactly one relation passes, the derived elements being those the relation
puts below themselves (`DescriptiveComplexity.StageComparison.stageLe_self_iff`).
This is the stage comparison theorem of inductive definability
([Moschovakis 1974][moschovakis1974elementary]) in the form counting needs:
uniqueness of the witness, and not only definability of the relation.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace StageComparison

variable {Q : Type} (T : Set Q → Set Q)

/-- The stages of a monotone operator: what it derives in `n` rounds. -/
def stg (n : ℕ) : Set Q := T^[n] ∅

/-- The least fixed point, as the union of the stages. -/
def lfpSet : Set Q := {q | ∃ n, q ∈ stg T n}

open Classical in
/-- The stage at which an element enters: the least round deriving it. -/
noncomputable def stageOf (q : Q) : ℕ := sInf {n | q ∈ stg T n}

/-- **The stage comparison**: `q` is derived, and no later than `q'` if `q'` is
derived at all. -/
def stageLe (q q' : Q) : Prop :=
  q ∈ lfpSet T ∧ (q' ∈ lfpSet T → stageOf T q ≤ stageOf T q')

/-- **What a relation must satisfy to be the stage comparison**: four
conditions, each a property of the relation and one application of the
operator. -/
structure IsStageCert (Le : Q → Q → Prop) : Prop where
  /-- Only derived elements are below something. -/
  refl_of_le : ∀ {q q'}, Le q q' → Le q q
  /-- The comparison is transitive. -/
  trans : ∀ {a b c}, Le a b → Le b c → Le a c
  /-- A derived element is comparable with everything. -/
  total : ∀ {q} (q' : Q), Le q q → Le q q' ∨ Le q' q
  /-- What is below `q'` is what one round derives from what is strictly
  below it. -/
  step : ∀ q q', Le q q' ↔ q ∈ T {z | Le z q' ∧ ¬Le q' z}

variable {T}

theorem stg_zero : stg T 0 = ∅ := rfl

theorem stg_succ (n : ℕ) : stg T (n + 1) = T (stg T n) :=
  Function.iterate_succ_apply' T n ∅

variable (hT : Monotone T)
include hT

theorem stg_mono : Monotone (stg T) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih =>
    rw [stg_succ, stg_succ]
    exact hT ih

theorem mem_stg_iff {q : Q} {n : ℕ} :
    q ∈ stg T n ↔ q ∈ lfpSet T ∧ stageOf T q ≤ n := by
  constructor
  · intro h
    exact ⟨⟨n, h⟩, Nat.sInf_le h⟩
  · rintro ⟨hq, hn⟩
    exact stg_mono hT hn (Nat.sInf_mem (s := {n | q ∈ stg T n}) hq)

omit hT in
theorem stageOf_pos {q : Q} (hq : q ∈ lfpSet T) : 1 ≤ stageOf T q := by
  have h := Nat.sInf_mem (s := {n | q ∈ stg T n}) hq
  rcases Nat.eq_zero_or_pos (stageOf T q) with h0 | h0
  · have h' : q ∈ stg T (stageOf T q) := h
    rw [h0] at h'
    exact absurd h' (Set.notMem_empty q)
  · exact h0

omit hT in
theorem stg_subset_lfpSet (n : ℕ) : stg T n ⊆ lfpSet T := fun _ h => ⟨n, h⟩

variable [Finite Q]

/-- **The least fixed point is a fixed point**: on a finite set the stages
stabilize. -/
theorem map_lfpSet : T (lfpSet T) = lfpSet T := by
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨stg T, stg_mono hT⟩
  have hlfp : lfpSet T = stg T N := by
    refine Set.Subset.antisymm ?_ (stg_subset_lfpSet N)
    rintro q ⟨n, hn⟩
    rcases le_total n N with h | h
    · exact stg_mono hT h hn
    · have := hN n h
      exact (show stg T N = stg T n from this) ▸ hn
  rw [hlfp, ← stg_succ (T := T)]
  exact (show stg T N = stg T (N + 1) from hN (N + 1) (Nat.le_succ N)).symm

/-- **The stage comparison satisfies the four conditions.** -/
theorem isStageCert_stageLe : IsStageCert T (stageLe T) where
  refl_of_le h := ⟨h.1, fun _ => le_rfl⟩
  trans := fun {a b c} hab hbc => ⟨hab.1, fun hc => (hab.2 hbc.1).trans (hbc.2 hc)⟩
  total := fun {q} q' hq => by
    by_cases hq' : q' ∈ lfpSet T
    · exact (le_total (stageOf T q) (stageOf T q')).imp (fun h => ⟨hq.1, fun _ => h⟩)
        fun h => ⟨hq', fun _ => h⟩
    · exact Or.inl ⟨hq.1, fun h => absurd h hq'⟩
  step q q' := by
    by_cases hq' : q' ∈ lfpSet T
    · have hset : {z | stageLe T z q' ∧ ¬stageLe T q' z} = stg T (stageOf T q' - 1) := by
        ext z
        rw [mem_stg_iff hT]
        constructor
        · rintro ⟨hz, hnz⟩
          refine ⟨hz.1, ?_⟩
          have : ¬stageOf T q' ≤ stageOf T z := fun h => hnz ⟨hq', fun _ => h⟩
          omega
        · rintro ⟨hz, hle⟩
          have := stageOf_pos hq'
          exact ⟨⟨hz, fun _ => by omega⟩, fun h => by have := h.2 hz; omega⟩
      rw [hset, ← stg_succ (T := T), mem_stg_iff hT]
      have := stageOf_pos hq'
      rw [show stageOf T q' - 1 + 1 = stageOf T q' by omega]
      exact ⟨fun h => ⟨h.1, h.2 hq'⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    · have hset : {z | stageLe T z q' ∧ ¬stageLe T q' z} = lfpSet T := by
        ext z
        exact ⟨fun h => h.1.1, fun hz => ⟨⟨hz, fun h => absurd h hq'⟩, fun h => hq' h.1⟩⟩
      rw [hset, map_lfpSet hT]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' hq'⟩⟩

section Unique

variable {Le : Q → Q → Prop} (hLe : IsStageCert T Le)
include hLe

omit hT [Finite Q] in
private theorem lt_trans' {a b c : Q} (hab : Le a b ∧ ¬Le b a) (hbc : Le b c ∧ ¬Le c b) :
    Le a c ∧ ¬Le c a :=
  ⟨hLe.trans hab.1 hbc.1, fun hca => hbc.2 (hLe.trans hca hab.1)⟩

omit hT in
private theorem wf_lt : WellFounded fun a b : Q => Le a b ∧ ¬Le b a := by
  have : IsTrans Q fun a b : Q => Le a b ∧ ¬Le b a := ⟨fun _ _ _ => lt_trans' hLe⟩
  have : Std.Irrefl fun a b : Q => Le a b ∧ ¬Le b a := ⟨fun _ h => h.2 h.1⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- What a certificate calls derived is derived. -/
private theorem mem_lfpSet_of_self {q : Q} (hq : Le q q) : q ∈ lfpSet T := by
  induction q using (wf_lt hLe).induction with
  | _ q ih =>
    have hstep := (hLe.step q q).mp hq
    have hsub : {z | Le z q ∧ ¬Le q z} ⊆ lfpSet T :=
      fun z hz => ih z hz (hLe.refl_of_le hz.1)
    rw [← map_lfpSet hT]
    exact hT hsub hstep

omit hT [Finite Q] in
/-- Below an element a certificate does not call derived is everything it
calls derived. -/
private theorem le_iff_of_not_self {q' : Q} (hq' : ¬Le q' q') (z : Q) :
    Le z q' ↔ Le z z :=
  ⟨hLe.refl_of_le, fun hz => (hLe.total q' hz).resolve_right fun h => hq' (hLe.refl_of_le h)⟩

omit [Finite Q] in
/-- What is derived, a certificate calls derived. -/
private theorem self_of_mem_lfpSet {q : Q} (hq : q ∈ lfpSet T) : Le q q := by
  by_cases hall : ∀ q' : Q, Le q' q'
  · exact hall q
  · obtain ⟨q', hq'⟩ := not_forall.mp hall
    have hset : {z | Le z q' ∧ ¬Le q' z} = {z | Le z z} := by
      ext z
      exact ⟨fun h => hLe.refl_of_le h.1, fun hz => ⟨(le_iff_of_not_self hLe hq' z).mpr hz,
        fun h => hq' (hLe.refl_of_le h)⟩⟩
    have hfix : T {z | Le z z} = {z | Le z z} := by
      ext z
      have h1 : z ∈ T {z | Le z z} ↔ Le z q' := by
        rw [← hset]
        exact (hLe.step z q').symm
      exact h1.trans (le_iff_of_not_self hLe hq' z)
    obtain ⟨n, hn⟩ := hq
    have hstg : ∀ n, stg T n ⊆ {z | Le z z} := by
      intro n
      induction n with
      | zero => exact Set.empty_subset _
      | succ n ih =>
        rw [stg_succ, ← hfix]
        exact hT ih
    exact hstg n hn

/-- Below a derived element is the stage at which it enters. -/
private theorem le_eq_stg {q' : Q} (hq' : Le q' q') :
    {z | Le z q'} = stg T (stageOf T q') := by
  induction q' using (wf_lt hLe).induction with
  | _ q' ih =>
    have hq'l := mem_lfpSet_of_self hT hLe hq'
    have hlt : ∀ z, Le z q' ∧ ¬Le q' z → stageOf T z < stageOf T q' := by
      intro z hz
      have hzz := hLe.refl_of_le hz.1
      have hnot : q' ∉ {w | Le w z} := hz.2
      rw [ih z hz hzz, mem_stg_iff hT] at hnot
      exact not_le.mp fun h => hnot ⟨hq'l, h⟩
    have hD : ∃ m, m < stageOf T q' ∧ {z | Le z q' ∧ ¬Le q' z} = stg T m := by
      by_cases hne : {z | Le z q' ∧ ¬Le q' z}.Nonempty
      · have hfin := Set.toFinite {z | Le z q' ∧ ¬Le q' z}
        obtain ⟨w, hw, hmax⟩ := hfin.toFinset.exists_max_image (stageOf T)
          ((Set.Finite.toFinset_nonempty hfin).mpr hne)
        have hw : Le w q' ∧ ¬Le q' w := (Set.Finite.mem_toFinset hfin).mp hw
        refine ⟨stageOf T w, hlt w hw, Set.Subset.antisymm (fun z hz => ?_) fun z hz => ?_⟩
        · exact (mem_stg_iff hT).mpr
            ⟨mem_lfpSet_of_self hT hLe (hLe.refl_of_le hz.1),
              hmax z ((Set.Finite.mem_toFinset hfin).mpr hz)⟩
        · have hzw : Le z w := by
            have : z ∈ {z | Le z w} := (ih w hw (hLe.refl_of_le hw.1)).symm ▸ hz
            exact this
          exact ⟨hLe.trans hzw hw.1, fun h => hw.2 (hLe.trans h hzw)⟩
      · exact ⟨0, stageOf_pos hq'l, Set.not_nonempty_iff_eq_empty.mp hne⟩
    obtain ⟨m, hm, hDm⟩ := hD
    have hU : {z | Le z q'} = stg T (m + 1) := by
      ext z
      rw [stg_succ, ← hDm]
      exact hLe.step z q'
    have hle : stageOf T q' ≤ m + 1 :=
      ((mem_stg_iff hT).mp ((Set.ext_iff.mp hU q').mp hq')).2
    rw [hU, show m + 1 = stageOf T q' by omega]

/-- **A relation satisfying the four conditions is the stage comparison.** -/
theorem IsStageCert.eq_stageLe : Le = stageLe T := by
  funext z q'
  refine propext ?_
  by_cases hq' : Le q' q'
  · have hq'l := mem_lfpSet_of_self hT hLe hq'
    rw [show Le z q' ↔ z ∈ {z | Le z q'} from Iff.rfl, le_eq_stg hT hLe hq', mem_stg_iff hT]
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 hq'l⟩⟩
  · rw [le_iff_of_not_self hLe hq' z]
    exact ⟨fun hz => ⟨mem_lfpSet_of_self hT hLe hz,
        fun h => absurd (self_of_mem_lfpSet hT hLe h) hq'⟩,
      fun h => self_of_mem_lfpSet hT hLe h.1⟩

end Unique

/-- **The stage comparison is the only relation satisfying the four
conditions.** -/
theorem isStageCert_iff (Le : Q → Q → Prop) : IsStageCert T Le ↔ Le = stageLe T :=
  ⟨fun h => h.eq_stageLe hT, fun h => h ▸ isStageCert_stageLe hT⟩

omit hT [Finite Q] in
/-- The derived elements are those the stage comparison puts below
themselves. -/
theorem stageLe_self_iff (q : Q) : stageLe T q q ↔ q ∈ lfpSet T :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => le_rfl⟩⟩

end StageComparison

end DescriptiveComplexity
