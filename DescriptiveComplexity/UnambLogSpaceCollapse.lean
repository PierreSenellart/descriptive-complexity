/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Reduction
public import DescriptiveComplexity.TransitiveClosureUnambClosure
public import DescriptiveComplexity.TransitiveClosureReach
public import DescriptiveComplexity.DetLogSpace

/-!
# NL = UL

Nondeterministic logarithmic space is unambiguous logarithmic space
([Hoza 2026][hoza2026nl]): `DescriptiveComplexity.UL_eq_NL`.

The proof has three parts, each a theorem of this library.

* MIN-UNIQUE REACH – reachability from a source from which every reachable
  vertex has exactly one shortest path – is in UL
  (`DescriptiveComplexity.muReach_mem_UL`), by the machine of
  [Reinhardt and Allender 2000][reinhardt2000making].
* REACH reduces to it in deterministic logarithmic space
  (`DescriptiveComplexity.Isolation.reach_dtc_reduction_muReach`): the
  isolation theorem of [Hoza 2026][hoza2026nl] gives weights, a seed among
  polynomially many, under which shortest paths are unique, and the reduction
  draws one copy of the weighted graph for each seed.
* UL is closed under such reductions
  (`DescriptiveComplexity.mem_UL_of_dtcReduction`).

So REACH is in UL (`DescriptiveComplexity.reach_mem_UL`), and every problem of
NL reduces to REACH.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

variable {L : Language.{0, 0}}

/-- **`REACH ∈ UL`**: directed reachability is decided in unambiguous
logarithmic space ([Hoza 2026][hoza2026nl]). -/
theorem reach_mem_UL : REACH ∈ UL :=
  mem_UL_of_dtcReduction Isolation.reach_dtc_reduction_muReach muReach_mem_UL

/-- **NL ⊆ UL**: a problem of NL reduces to REACH. -/
theorem NL_subset_UL : NL ⊆ UL := fun _ _ P hP => by
  obtain ⟨f⟩ := reach_hard_of_tcDefinable P ((tcDefinable_iff_mem_NL P).mpr hP)
  exact UL.mem_of_orderedReduction f reach_mem_UL

/-- **NL = UL** ([Hoza 2026][hoza2026nl]): nondeterministic logarithmic space
is unambiguous logarithmic space. -/
theorem UL_eq_NL : UL = NL := by
  have hmem : ∀ {L' : Language.{0, 0}} [L'.IsRelational] (P : DecisionProblem L'),
      P ∈ UL ↔ P ∈ NL := fun P => ⟨fun h => UL_subset_NL h, fun h => NL_subset_UL h⟩
  refine ComplexityClass.ext hmem fun P => ?_
  constructor
  · intro h L' _ S hS L'' _ Q hQ
    exact h S hS Q ((hmem Q).mpr hQ)
  · intro h L' _ S hS L'' _ Q hQ
    exact h S hS Q ((hmem Q).mp hQ)

/-- **REACH is UL-complete.** -/
theorem reach_UL_complete : UL.Complete REACH :=
  ⟨reach_mem_UL, by rw [UL_eq_NL]; exact reach_NL_hard⟩

/-- **L ⊆ UL.** -/
theorem LOGSPACE_subset_UL : LOGSPACE ⊆ UL := fun _ _ _ h => NL_subset_UL (LOGSPACE_subset_NL h)

/-- **UL = coUL**: unambiguous logarithmic space is closed under complement,
as NL is. -/
theorem UL_eq_coUL : UL = coUL := by
  rw [coUL, UL_eq_NL]
  exact NL_eq_coNL

/-- **MIN-UNIQUE REACH is in NL**, and REACH reduces to it in deterministic
logarithmic space. -/
theorem muReach_mem_NL : MUREACH ∈ NL := UL_subset_NL muReach_mem_UL

end DescriptiveComplexity
