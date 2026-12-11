/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.TransitiveClosurePull
public import DescriptiveComplexity.UnambiguousWalk
import all DescriptiveComplexity.TransitiveClosurePull

/-!
# Unambiguous transitive closure

A transitive closure is *unambiguous* on a structure when the walk it
describes has at most one accepting run there
(`DescriptiveComplexity.TCSpec.Unambiguous`, an instance of
`DescriptiveComplexity.UnambiguousWalk`). A problem defined by a transitive
closure that is unambiguous on every instance is the logical form of a problem
decided by an unambiguous logarithmic-space machine
([Buntrock, Jenner, Lange, and Rossmanith 1991][buntrock1991unambiguity];
[Àlvarez and Jenner 1993][alvarez1993very]): this is
`DescriptiveComplexity.ULDefinable`, the definability notion behind the class
`DescriptiveComplexity.UL`.

## A promise, and where it sits

Determinism could be made a formula (`DescriptiveComplexity.TCSpec.det`): “this
step has no competitor” is first-order. Unambiguity cannot. It speaks of whole
runs, and the list-free form of it (`DescriptiveComplexity.TCSpec.unambiguous_iff`)
speaks of *useful* nodes, those between a starting node and an accepting one,
which is a reachability condition and not a first-order one. So unambiguity is
carried as a hypothesis on the specification, and
`DescriptiveComplexity.ULDefinable` asks for it beside the equivalence, on every
nonempty finite structure and for every linear order of it – no-instances
included, where it says that nothing is reachable at all or that nothing has
to be said.

What a hypothesis costs is that it has to be re-established after each
construction. For the pullback through an interpretation it comes for free,
as determinism does: the nodes of the pulled walk are in bijection with those
of the original, steps and endpoints corresponding
(`DescriptiveComplexity.comapNodeEquiv`), and the number of accepting runs is a
property of the walk and not of its presentation
(`DescriptiveComplexity.TCSpec.unambiguous_congr`). Hence closure under ordered
first-order reductions, `DescriptiveComplexity.ULDefinable.of_orderedReduction`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace TCSpec

/-! ### Unambiguous specifications -/

section Unambiguous

variable {L : Language.{0, 0}} (spec : TCSpec L) (A : Type) [L.Structure A] [LinearOrder A]

/-- A specification is *unambiguous* on a structure when its walk has at most
one accepting run there: at most one list of nodes, chained by
`DescriptiveComplexity.TCSpec.Step`, leads from a starting node to an accepting
one. -/
def Unambiguous : Prop :=
  UnambiguousWalk (spec.Step (A := A)) spec.IsSrc spec.IsTgt

/-- A node is *useful* when some starting node reaches it and it reaches some
accepting node. -/
abbrev Useful (a : spec.Node A) : Prop :=
  UsefulNode (spec.Step (A := A)) spec.IsSrc spec.IsTgt a

variable {spec A}

/-- **Unambiguity without runs**: at most one starting node is useful, steps
are functional between useful nodes, and no useful accepting node has a useful
successor. -/
theorem unambiguous_iff :
    spec.Unambiguous A ↔
      (∀ a b, spec.IsSrc a → spec.IsSrc b → spec.Useful A a → spec.Useful A b → a = b) ∧
      (∀ a b c, spec.Useful A a → spec.Useful A b → spec.Useful A c →
        spec.Step a b → spec.Step a c → b = c) ∧
      (∀ a b, spec.IsTgt a → spec.Useful A a → spec.Useful A b → ¬ spec.Step a b) :=
  unambiguousWalk_iff

/-- A functional specification with one starting node, and no step out of an
accepting node, is unambiguous. -/
theorem unambiguous_of_functional (hsrc : ∀ a b : spec.Node A, spec.IsSrc a → spec.IsSrc b → a = b)
    (hfun : spec.Functional A) (hstop : ∀ a b : spec.Node A, spec.IsTgt a → ¬ spec.Step a b) :
    spec.Unambiguous A :=
  unambiguousWalk_of_functional hsrc hfun hstop

/-- A structure is accepted exactly when it has an accepting run. -/
theorem accepts_iff_exists_isAccWalk :
    spec.Accepts A ↔ ∃ l, IsAccWalk (spec.Step (A := A)) spec.IsSrc spec.IsTgt l :=
  exists_isAccWalk_iff.symm

end Unambiguous

/-! ### Transfer along a bijection of nodes -/

section Transfer

variable {L L' : Language.{0, 0}} {spec₁ : TCSpec L} {spec₂ : TCSpec L'}
  {A B : Type} [L.Structure A] [LinearOrder A] [L'.Structure B] [LinearOrder B]

/-- **Unambiguity transfers along a bijection of nodes** carrying steps to
steps and endpoints to endpoints: the number of accepting runs is a property of
the walk, not of its presentation. -/
theorem unambiguous_congr (e : spec₁.Node A ≃ spec₂.Node B)
    (hstep : ∀ a b, spec₁.Step a b ↔ spec₂.Step (e a) (e b))
    (hsrc : ∀ a, spec₁.IsSrc a ↔ spec₂.IsSrc (e a))
    (htgt : ∀ a, spec₁.IsTgt a ↔ spec₂.IsTgt (e a)) :
    spec₁.Unambiguous A ↔ spec₂.Unambiguous B :=
  unambiguousWalk_congr e hstep hsrc htgt

end Transfer

/-- **The pullback of an unambiguous walk is unambiguous**, and conversely: its
nodes over the base structure are those of the specification over the
interpreted structure. -/
theorem comap_unambiguous_iff {L L' : Language.{0, 0}} [L'.IsRelational] {Tag : Type}
    [Finite Tag] [LinearOrder Tag] {d : ℕ} (spec : TCSpec L')
    (I : FOInterpretation (L.sum Language.order) L' Tag d) {A : Type} [L.Structure A]
    [LinearOrder A] :
    letI := I.mapLinearOrder A
    (spec.comap I).Unambiguous A ↔ spec.Unambiguous (I.Map A) := by
  let := I.mapLinearOrder A
  exact unambiguous_congr (comapNodeEquiv spec I) (spec.comap_step_iff I)
    (spec.comap_isSrc_iff I) (spec.comap_isTgt_iff I)

end TCSpec

/-! ### Unambiguous FO(TC) definability -/

section Definable

variable {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational] {P : DecisionProblem L}
  {Q : DecisionProblem L'}

/-- A decision problem is *unambiguously FO(TC) definable* if, on nonempty
finite *ordered* structures, it is defined by a single transitive closure whose
walk has at most one accepting run: there is a `DescriptiveComplexity.TCSpec` that
is unambiguous on every structure, and whose accepting nodes are reachable from
its starting nodes exactly on the yes-instances.

Both halves are required for every linear order on the universe. Unambiguity
is a promise kept by the specification, not a condition on the instance: it is
asked of the no-instances as well, where it holds for want of any accepting
run. -/
def ULDefinable (P : DecisionProblem L) : Prop :=
  ∃ spec : TCSpec L,
    ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      spec.Unambiguous A ∧ (P A ↔ spec.Accepts A)

/-- Unambiguous FO(TC) definability only depends on the finite instances of a
problem. -/
theorem ulDefinable_congr {P Q : DecisionProblem L}
    (h : ∀ (A : Type) [L.Structure A] [Finite A], P A ↔ Q A) :
    ULDefinable P ↔ ULDefinable Q := by
  constructor <;> rintro ⟨spec, hspec⟩ <;> refine ⟨spec, ?_⟩ <;> intro A _ _ _ _
  · exact ⟨(hspec A).1, (h A).symm.trans (hspec A).2⟩
  · exact ⟨(hspec A).1, (h A).trans (hspec A).2⟩

/-- **Unambiguous FO(TC) ⊆ FO(TC)**, the definability-level `UL ⊆ NL`: forget
the promise. -/
theorem ULDefinable.tcDefinable (h : ULDefinable P) : TCDefinable P := by
  obtain ⟨spec, hspec⟩ := h
  exact ⟨spec, fun A _ _ _ _ => (hspec A).2⟩

/-- **Unambiguous FO(TC) definability is closed under ordered first-order
reductions**: the pullback of the walk has the same nodes, so the same
accepting runs. -/
theorem ULDefinable.of_orderedReduction (f : P ≤ᶠᵒ[≤] Q) (h : ULDefinable Q) :
    ULDefinable P := by
  obtain ⟨spec, hspec⟩ := h
  let := f.tagFinite
  let := f.tagNonempty
  let : LinearOrder f.Tag := finiteLinearOrder f.Tag
  refine ⟨spec.comap f.toInterpretation, ?_⟩
  intro A _ _ _ _
  let := f.toInterpretation.mapLinearOrder A
  have := f.toInterpretation.map_finite A
  have := f.toInterpretation.map_nonempty A
  exact ⟨(spec.comap_unambiguous_iff f.toInterpretation).mpr (hspec (f.toInterpretation.Map A)).1,
    (f.correct A).trans ((hspec (f.toInterpretation.Map A)).2.trans
      (spec.comap_accepts_iff f.toInterpretation).symm)⟩

/-- Unambiguous FO(TC) definability is closed under first-order reductions. -/
theorem ULDefinable.of_foReduction (f : P ≤ᶠᵒ Q) (h : ULDefinable Q) : ULDefinable P :=
  h.of_orderedReduction f.toOrdered

end Definable

end DescriptiveComplexity
