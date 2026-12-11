/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Reachability
public import DescriptiveComplexity.MinUnique.Spec
public import DescriptiveComplexity.UnambLogSpace

/-!
# MIN-UNIQUE REACH is in UL

MIN-UNIQUE REACH (`DescriptiveComplexity.MUREACH`) is reachability with a
promise built in: over graphs with marked sources and targets, it asks for a
marked source `s` that reaches a marked target *and* from which the graph is
min-unique, every vertex reachable from `s` having exactly one shortest path
from `s` (`DescriptiveComplexity.MinUnique.MinUniqueFrom`).

The theorem of [Reinhardt and Allender 2000][reinhardt2000making] is that this
problem is in UL (`DescriptiveComplexity.muReach_mem_UL`): on a min-unique graph,
inductive counting can be carried out by a machine with a single accepting run,
and whether the graph is min-unique is something the same machine finds out on
the way. The machine is `DescriptiveComplexity.MinUnique.MStep`, and
`DescriptiveComplexity.MinUnique.muSpec` is its run as a single transitive
closure, applied here to the walk along the edges that defines REACH.

The problem is not known to be the whole of REACH: a graph in which the target
is reachable need not be min-unique from any source. What makes it the heart of
`NL = UL` is that a reduction may *make* the graph min-unique.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure MinUnique

/-! ### The problem -/

section Defs

variable (A : Type) [Language.stGraph.Structure A]

/-- Some marked source reaches a marked target, and every vertex reachable
from that source has exactly one shortest path from it. -/
def MinUniqueReachable : Prop :=
  ∃ s : A, Good (SGEdge (A := A)) SGSource SGTarget s

end Defs

section Iso

variable {A B : Type} [Language.stGraph.Structure A] [Language.stGraph.Structure B]

/-- Min-unique reachability is isomorphism-invariant. -/
theorem minUniqueReachable_iso (e : A ≃[Language.stGraph] B) :
    MinUniqueReachable A ↔ MinUniqueReachable B := by
  have hg : ∀ s : A, Good (SGEdge (A := B)) SGSource SGTarget (e.toEquiv s) ↔
      Good (SGEdge (A := A)) SGSource SGTarget s :=
    good_map e.toEquiv (fun a b => relMap_equiv₂ e sgEdge a b)
      (fun a => relMap_equiv₁ e sgSource a) (fun a => relMap_equiv₁ e sgTarget a)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨e.toEquiv s, (hg s).mpr hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨e.toEquiv.symm s, (hg _).mp ?_⟩
    rwa [Equiv.apply_symm_apply]

end Iso

/-- MIN-UNIQUE REACH, as a problem on graphs with marked sources and targets:
some marked source reaches a marked target, and the graph is min-unique from
that source. -/
def MUREACH : DecisionProblem Language.stGraph where
  Holds := fun A inst => @MinUniqueReachable A inst
  iso_invariant := fun e => minUniqueReachable_iso e

/-! ### Membership in UL -/

section Mem

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

/-- The vertices of a graph are the nodes of the walk that defines REACH. -/
noncomputable def reachNodeEquiv : A ≃ reachSpec.Node A where
  toFun a := ((), fun _ => a)
  invFun n := n.2 0
  left_inv _ := rfl
  right_inv n := Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])

/-- Min-unique reachability, read on the walk that defines REACH. -/
theorem minUniqueReachable_iff :
    MinUniqueReachable A ↔
      ∃ s : reachSpec.Node A, Good (reachSpec.Step (A := A)) reachSpec.IsSrc reachSpec.IsTgt s := by
  have hg : ∀ s : A, Good (reachSpec.Step (A := A)) reachSpec.IsSrc reachSpec.IsTgt
      (reachNodeEquiv s) ↔ Good (SGEdge (A := A)) SGSource SGTarget s :=
    good_map reachNodeEquiv
      (fun a b => (step_reachSpec (A := A) ((), fun _ => a) ((), fun _ => b)).symm)
      (fun a => (realize_tcSourceF fun _ => a).symm) (fun a => (realize_tcTargetF fun _ => a).symm)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨reachNodeEquiv s, (hg s).mpr hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨reachNodeEquiv.symm s, (hg _).mp ?_⟩
    rwa [Equiv.apply_symm_apply]

end Mem

/-- **MIN-UNIQUE REACH is definable by an unambiguous transitive closure**: the
run of the machine of [Reinhardt and Allender 2000][reinhardt2000making] on the
graph. -/
theorem muReach_ulDefinable : ULDefinable MUREACH := by
  refine ⟨muSpec reachSpec, ?_⟩
  intro A _ _ _ _
  exact ⟨muSpec_unambiguous, minUniqueReachable_iff.trans muSpec_accepts_iff.symm⟩

/-- **MIN-UNIQUE REACH is in UL** ([Reinhardt and Allender 2000][reinhardt2000making]). -/
theorem muReach_mem_UL : MUREACH ∈ UL := (mem_UL_iff MUREACH).mpr muReach_ulDefinable

end DescriptiveComplexity
