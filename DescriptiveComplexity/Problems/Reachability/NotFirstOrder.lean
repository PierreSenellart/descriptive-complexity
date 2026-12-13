/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Games.Cycles
public import DescriptiveComplexity.Problems.EvenWalk

/-!
# REACH is not first-order

Two proofs, for the two notions of first-order definability:

* **without an order** (`DescriptiveComplexity.reach_not_foDefinableFree`), by
  Hanf's theorem: one cycle with the source and the target at opposite points
  and two cycles with the source on one and the target on the other look the
  same around every point (`DescriptiveComplexity.Cycles.efEquiv`);
* **with an order, order-invariantly**
  (`DescriptiveComplexity.reach_not_foDefinable`), by an ordered reduction
  from EVEN (`DescriptiveComplexity.even_ordered_fo_reduction_unreach`): join
  every element to the one two steps further, mark the least element as the
  source and the greatest as the target; the target is reachable exactly when
  the order has an odd number of elements
  (`DescriptiveComplexity.reach_min_max_iff`).

Neither proof gives the other: locality says nothing in the presence of an
order, and the reduction says nothing about sentences that do not use one.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

/-- **REACH is not first-order definable** without an order: a sentence of
quantifier rank `n` cannot tell one cycle of length `2 (4 · 3 ^ n + 4)`, with
the source and the target at opposite points, from two cycles of half that
length, with the source on one and the target on the other
(`DescriptiveComplexity.Cycles.efEquiv`). -/
theorem reach_not_foDefinableFree : ¬FODefinableFree REACH :=
  not_foDefinableFree_of_efEquiv fun n =>
    ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      Cycles.reachable_long, Cycles.not_reachable_short, Cycles.efEquiv n⟩

/-! ### The reduction from EVEN -/

/-- **The two-step walk on the order**: an edge from every element to the one
two steps further, the least element as the source and the greatest as the
target. -/
noncomputable def evenReachInterp :
    FOInterpretation (Language.empty.sum Language.order) Language.stGraph Unit 1 where
  relFormula {n} R :=
    match n, R with
    | _, .edge => fun _ => step2F (0, 0) (1, 0)
    | _, .source => fun _ => minF (0, 0)
    | _, .target => fun _ => maxF (0, 0)

section Semantics

variable {A : Type} [Language.empty.Structure A] [LinearOrder A]

theorem evenReach_edge (p q : evenReachInterp.Map A) : SGEdge p q ↔ Step2 (p.2 0) (q.2 0) := by
  change RelMap sgEdge ![p, q] ↔ _
  rw [FOInterpretation.relMap_map]
  exact realize_step2F _ _

theorem evenReach_source (p : evenReachInterp.Map A) : SGSource p ↔ ∀ a, p.2 0 ≤ a := by
  change RelMap sgSource ![p] ↔ _
  rw [FOInterpretation.relMap_map]
  exact realize_minF _

theorem evenReach_target (p : evenReachInterp.Map A) : SGTarget p ↔ ∀ a, a ≤ p.2 0 := by
  change RelMap sgTarget ![p] ↔ _
  rw [FOInterpretation.relMap_map]
  exact realize_maxF _

/-- **The target is reachable exactly when the order has an odd number of
elements.** -/
theorem reachable_evenReach_iff [Finite A] [Nonempty A] :
    Reachable (evenReachInterp.Map A) ↔ ¬Even (Nat.card A) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    rw [reflTransGen_upt evenReach_edge] at hst
    exact (reach_min_max_iff ((evenReach_source s).mp hs) ((evenReach_target t).mp ht)).mp hst
  · intro h
    obtain ⟨x, hx⟩ := exists_isMin_rank (A := A)
    obtain ⟨y, hy⟩ := exists_isMax_rank (A := A)
    refine ⟨upt _ x, upt _ y, (evenReach_source _).mpr hx, (evenReach_target _).mpr hy, ?_⟩
    rw [reflTransGen_upt evenReach_edge]
    exact (reach_min_max_iff hx hy).mpr h

end Semantics

/-- **EVEN reduces to UNREACH**, by an ordered first-order reduction. -/
noncomputable def even_ordered_fo_reduction_unreach : EVEN ≤ᶠᵒ[≤] UNREACH where
  Tag := Unit
  dim := 1
  toInterpretation := evenReachInterp
  correct A _ _ _ _ := by
    rw [even_holds_iff]
    change _ ↔ ¬Reachable (evenReachInterp.Map A)
    rw [reachable_evenReach_iff, not_not]

/-- **REACH is not first-order definable, even order-invariantly**: its
complement would be too, and EVEN reduces to it. -/
theorem reach_not_foDefinable : ¬FODefinable REACH := fun h =>
  even_not_foDefinable (h.compl.of_orderedReduction even_ordered_fo_reduction_unreach)

end DescriptiveComplexity
