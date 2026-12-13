/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Connectivity
public import DescriptiveComplexity.Problems.Feedback.Defs
import all DescriptiveComplexity.OrderWalk

/-!
# Acyclicity

ACYCLIC (`DescriptiveComplexity.ACYCLIC`): has a directed graph no directed
cycle?

It is not first-order definable without an order
(`DescriptiveComplexity.acyclic_not_foDefinableFree`), by Hanf's theorem and
the structures over which REACH was shown inexpressible
(`DescriptiveComplexity.Cycles.efEquiv`), rewired without quantifiers
(`DescriptiveComplexity.cutGraph`): the edges entering the source and leaving
the target are dropped, and an edge from the target to the source is added.
On the long cycle this closes the path from the source to the target into a
cycle; on the two short ones it chains them into a single path.

Nor is it first-order definable with an order, order-invariantly
(`DescriptiveComplexity.acyclic_not_foDefinable`): EVEN reduces to it
(`DescriptiveComplexity.even_ordered_fo_reduction_acyclic`). Join every
element to the one two steps further, and the greatest element to the least:
the path from the least element through the elements of even rank reaches the
greatest one, closing a cycle, exactly when the order has an odd number of
elements.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

/-! ### The problem -/

variable (A : Type) [Language.graph.Structure A]

/-- A graph is **acyclic**: no vertex lies on a directed cycle. -/
def GraphAcyclic : Prop :=
  AcyclicRel fun a b : A => RelMap Language.adj ![a, b]

variable {A}

theorem graphAcyclic_iso {B : Type} [Language.graph.Structure B] (e : A ≃[Language.graph] B) :
    GraphAcyclic A ↔ GraphAcyclic B :=
  ⟨AcyclicRel.of_equiv e.toEquiv fun b b' h => (relMap_equiv₂ e.symm Language.adj b b').mp h,
    AcyclicRel.of_equiv e.symm.toEquiv fun a a' h => (relMap_equiv₂ e Language.adj a a').mp h⟩

/-- ACYCLIC, as a problem on directed graphs. -/
def ACYCLIC : DecisionProblem Language.graph where
  Holds := fun A _ => GraphAcyclic A
  iso_invariant := fun e => graphAcyclic_iso e

/-! ### Rewiring at the marks -/

/-- The edges of a graph with marked sources and targets, the edges entering
a source and leaving a target dropped, and an edge added from every target to
every source. -/
@[instance_reducible]
def cutGraph (M : Type) [Language.stGraph.Structure M] : Language.graph.Structure M where
  funMap f := isEmptyElim f
  RelMap {n} R :=
    match n, R with
    | _, .adj => fun x =>
      (RelMap sgEdge ![x 0, x 1] ∧ ¬RelMap sgSource ![x 1] ∧ ¬RelMap sgTarget ![x 0]) ∨
        (RelMap sgTarget ![x 0] ∧ RelMap sgSource ![x 1])

/-- Rewiring keeps a position legal. -/
theorem PartialIso.cutGraph {M N : Type} [Language.stGraph.Structure M]
    [Language.stGraph.Structure N] {j : ℕ} {a : Fin j → M} {b : Fin j → N}
    (h : PartialIso Language.stGraph a b) :
    @PartialIso Language.graph M N (DescriptiveComplexity.cutGraph M)
      (DescriptiveComplexity.cutGraph N) j a b := by
  refine ⟨h.1, fun l R g => ?_⟩
  cases R
  exact or_congr (and_congr (h.rel₂ sgEdge (g 0) (g 1))
      (and_congr (not_congr (h.rel₁ sgSource (g 1))) (not_congr (h.rel₁ sgTarget (g 0)))))
    (and_congr (h.rel₁ sgTarget (g 0)) (h.rel₁ sgSource (g 1)))

namespace Cycles

variable {w : ℕ}

/-- The long cycle, rewired at the marks. -/
def LongA (w : ℕ) : Type := Long w

/-- The two short cycles, rewired at the marks. -/
def ShortA (w : ℕ) : Type := Short w

instance : Language.stGraph.Structure (LongA w) :=
  inferInstanceAs (Language.stGraph.Structure (Long w))

instance : Language.stGraph.Structure (ShortA w) :=
  inferInstanceAs (Language.stGraph.Structure (Short w))

instance : Language.graph.Structure (LongA w) := cutGraph _

instance : Language.graph.Structure (ShortA w) := cutGraph _

instance : Finite (LongA w) := inferInstanceAs (Finite (Long w))

instance : Finite (ShortA w) := inferInstanceAs (Finite (Short w))

instance : Nonempty (LongA w) := inferInstanceAs (Nonempty (Long w))

instance : Nonempty (ShortA w) := inferInstanceAs (Nonempty (Short w))

/-- Along the path from the source, the target is reached only at the end, and
the source is not reached again. -/
theorem lnext_iterate_ne {k : ℕ} (hk : k < 4 * w + 4) :
    lnext^[k] (⟨false, mark w⟩ : Long w) ≠ ⟨true, mark w⟩ ∧
      lnext^[k + 1] (⟨false, mark w⟩ : Long w) ≠ ⟨false, mark w⟩ := by
  rw [lnext_iterate hk.le, lnext_iterate hk]
  have hm := mark_val (w := w)
  constructor
  · intro e
    have hb := congrArg Long.b e
    have hy := congrArg (fun u : Long w => u.y.val) e
    simp only [decide_eq_true_eq] at hb
    simp only [ZMod.val_natCast, hm] at hy
    rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hy
    omega
  · intro e
    have hb := congrArg Long.b e
    have hy := congrArg (fun u : Long w => u.y.val) e
    simp only [decide_eq_false_iff_not, not_le] at hb
    simp only [ZMod.val_natCast, hm, Nat.mod_eq_of_lt hb] at hy
    omega

/-- **The rewired long cycle has a cycle**: the path from the source to the
target, closed by the added edge. -/
theorem not_graphAcyclic_long : ¬GraphAcyclic (LongA w) := by
  intro h
  let toA : Long w → LongA w := id
  have hpath : ∀ k, k ≤ 4 * w + 4 → Relation.ReflTransGen
      (fun a b : LongA w => RelMap Language.adj ![a, b]) (toA ⟨false, mark w⟩)
      (toA (lnext^[k] ⟨false, mark w⟩)) := by
    intro k hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine (ih (by omega)).tail ?_
      obtain ⟨h₁, h₂⟩ := lnext_iterate_ne (w := w) (k := k) (by omega)
      rw [Function.iterate_succ_apply'] at h₂ ⊢
      exact Or.inl ⟨rfl, h₂, h₁⟩
  have hend : lnext^[4 * w + 4] (⟨false, mark w⟩ : Long w) = ⟨true, mark w⟩ := by
    rw [lnext_iterate le_rfl]
    simp only [Long.mk.injEq]
    refine ⟨by simp, ?_⟩
    rw [mark, Nat.cast_add, ZMod.natCast_self, add_zero]
  have hp := hpath _ le_rfl
  rw [hend] at hp
  have hts : RelMap Language.adj ![toA ⟨true, mark w⟩, toA ⟨false, mark w⟩] :=
    Or.inr ⟨rfl, rfl⟩
  exact h _ (Relation.TransGen.tail' hp hts)

/-- The rank of a point along the single path the rewired short cycles make:
the second cycle from just after the target, then the first from the
source. -/
def rank (u : Short w) : ℕ :=
  if u.b then (u.y - mark w - 1).val else 4 * w + 4 + (u.y - mark w).val

/-- A step of a cycle not wrapping around its zero increases the value. -/
theorem val_lt_succ {z : ZMod (4 * w + 4)} (hz : z + 1 ≠ 0) : z.val < (z + 1).val := by
  rw [val_succ]
  split_ifs with h
  · exact absurd (by rw [← ZMod.val_eq_zero, val_succ]; simp [h]) hz
  · omega

/-- **The rewired short cycles are acyclic**: the rank increases along every
edge. -/
theorem graphAcyclic_short : GraphAcyclic (ShortA w) := by
  refine (acyclicRel_iff_exists_order _).mpr
    ⟨fun a b : ShortA w => rank (a : Short w) < rank (b : Short w),
      fun _ _ _ => Nat.lt_trans, fun _ => lt_irrefl _, fun a b hab => ?_⟩
  change (b = snext a ∧ ¬b = ⟨false, mark w⟩ ∧ ¬a = ⟨true, mark w⟩) ∨
    (a = ⟨true, mark w⟩ ∧ b = ⟨false, mark w⟩) at hab
  rcases hab with ⟨rfl, hs, ht⟩ | ⟨rfl, rfl⟩
  · obtain ⟨ab, ay⟩ := a
    cases ab
    · simp only [rank, snext, Bool.false_eq_true, ↓reduceIte, add_lt_add_iff_left]
      rw [show ay + 1 - mark w = ay - mark w + 1 by ring]
      refine val_lt_succ fun e => hs ?_
      have e' : ay + 1 = mark w := by rw [← sub_eq_zero, ← e]; ring
      exact congrArg (Short.mk false) e'
    · simp only [rank, snext, ↓reduceIte]
      rw [show ay + 1 - mark w - 1 = ay - mark w - 1 + 1 by ring]
      refine val_lt_succ fun e => ht ?_
      have e' : ay = mark w := by rw [← sub_eq_zero, ← e]; ring
      exact congrArg (Short.mk true) e'
  · simp only [rank, ↓reduceIte, Bool.false_eq_true]
    have := ZMod.val_lt (mark w - mark w - 1)
    omega

end Cycles

/-- **ACYCLIC is not first-order definable** without an order: a sentence of
quantifier rank `n` cannot tell the long cycle of
`DescriptiveComplexity.Cycles.efEquiv`, rewired at its marks into a graph with
a cycle, from the two short ones, rewired into a path. -/
theorem acyclic_not_foDefinableFree : ¬FODefinableFree ACYCLIC :=
  not_foDefinableFree_of_efEquiv fun n =>
    ⟨Cycles.ShortA (3 ^ n), Cycles.LongA (3 ^ n), _, _, inferInstance, inferInstance,
      inferInstance, inferInstance, Cycles.graphAcyclic_short, Cycles.not_graphAcyclic_long,
      (EFEquiv.symm (M := Cycles.LongA (3 ^ n)) (N := Cycles.ShortA (3 ^ n))
        (Cycles.efEquiv n)).transfer fun _ _ h => h.cutGraph⟩

/-! ### With an order: the reduction from EVEN -/

/-- **A path closed into a cycle exactly when the order has an odd number of
elements**: every element is joined to the one two steps further, and the
greatest element to the least. -/
noncomputable def evenAcyclicInterp :
    FOInterpretation (Language.empty.sum Language.order) Language.graph Unit 1 where
  relFormula {n} R :=
    match n, R with
    | _, .adj => fun _ => step2F (0, 0) (1, 0) ⊔ (maxF (0, 0) ⊓ minF (1, 0))

section Semantics

variable {A : Type} [LinearOrder A]

/-- The adjacency of `DescriptiveComplexity.evenAcyclicInterp`, on the
elements. -/
def AcAdj (a b : A) : Prop :=
  Step2 a b ∨ ((∀ c, c ≤ a) ∧ ∀ c, b ≤ c)

theorem evenAcyclic_adj [Language.empty.Structure A] (p q : evenAcyclicInterp.Map A) :
    RelMap Language.adj ![p, q] ↔ AcAdj (p.2 0) (q.2 0) := by
  rw [FOInterpretation.relMap_map]
  exact Formula.realize_sup.trans (or_congr (realize_step2F _ _)
    (Formula.realize_inf.trans (and_congr (realize_maxF _) (realize_minF _))))

variable [Finite A] [Nonempty A]

/-- **The graph is acyclic exactly when the order has an even number of
elements.** With an even number, the added edge leaves an element of odd rank
for one of even rank, from which the path never comes back: ranks, shifted
by the size for the even ones, increase along every edge. -/
theorem acyclicRel_acAdj_iff : AcyclicRel (AcAdj (A := A)) ↔ Even (Nat.card A) := by
  obtain ⟨x, hx⟩ := exists_isMin_rank (A := A)
  obtain ⟨y, hy⟩ := exists_isMax_rank (A := A)
  constructor
  · intro hac
    by_contra hodd
    have hxy := (reach_min_max_iff hx hy).mpr hodd
    exact hac x (Relation.TransGen.tail'
      (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hxy) (Or.inr ⟨hy, hx⟩))
  · intro hev
    rw [Nat.even_iff] at hev
    have hcard := Nat.card_pos (α := A)
    let pot : A → ℕ := fun a => if orank a % 2 = 0 then Nat.card A + orank a else orank a
    refine (acyclicRel_iff_exists_order _).mpr ⟨fun a b => pot a < pot b,
      fun _ _ _ => Nat.lt_trans, fun _ => lt_irrefl _, fun a b hab => ?_⟩
    rcases hab with h2 | ⟨htop, hmin⟩
    · rw [step2_iff] at h2
      simp only [pot, h2]
      split_ifs <;> omega
    · simp only [pot, orank_isTop htop, orank_eq_zero hmin]
      split_ifs <;> omega

end Semantics

/-- **EVEN reduces to ACYCLIC**, by an ordered first-order reduction. -/
noncomputable def even_ordered_fo_reduction_acyclic : EVEN ≤ᶠᵒ[≤] ACYCLIC where
  Tag := Unit
  dim := 1
  toInterpretation := evenAcyclicInterp
  correct A _ _ _ _ := by
    rw [even_holds_iff, ← acyclicRel_acAdj_iff]
    change _ ↔ GraphAcyclic (evenAcyclicInterp.Map A)
    exact ⟨AcyclicRel.of_equiv (uptEquiv (I := evenAcyclicInterp)).symm
        fun p q h => (evenAcyclic_adj p q).mp h,
      AcyclicRel.of_equiv (uptEquiv (I := evenAcyclicInterp))
        fun a b h => (evenAcyclic_adj (A := A) (upt _ a) (upt _ b)).mpr h⟩

/-- **ACYCLIC is not first-order definable, even order-invariantly**: EVEN
reduces to it. -/
theorem acyclic_not_foDefinable : ¬FODefinable ACYCLIC := fun h =>
  even_not_foDefinable (h.of_orderedReduction even_ordered_fo_reduction_acyclic)

end DescriptiveComplexity
