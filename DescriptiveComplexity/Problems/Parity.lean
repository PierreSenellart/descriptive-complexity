/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Vocabulary
public import DescriptiveComplexity.Problems.Even
import DescriptiveComplexity.DetLogSpace
public import DescriptiveComplexity.MarkWalk
import DescriptiveComplexity.TransitiveClosurePull
import all DescriptiveComplexity.FirstOrderPull
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.Problems.Even

/-!
# PARITY: the parity of a marked subset

The problem the switching lemma is about, and the one
`DescriptiveComplexity.EVEN` must not be confused with. The vocabulary is a
single unary predicate, so an instance is a finite set with a marked subset, and
the question is whether **the marked subset** has an even number of elements.

## Why it is here, given that EVEN is already here

`DescriptiveComplexity.EVEN` asks the parity of the *universe* – of the input's
length – and that is AC⁰: an AC⁰ circuit family is indexed by the length, and in
the logic the numeric predicates read the top rank
(`DescriptiveComplexity.even_ac0Definable`). PARITY asks the parity of *part of
the input*, and is the classical example of a problem **outside** AC⁰
([Ajtai 1983][ajtai1983sigma11]; [Furst, Saxe & Sipser 1984][furst1984parity];
[Håstad 1986][hastad1986almost]). Keeping both in the catalog is what makes the
distinction concrete rather than a warning in a docstring.

What is proved here is the *easy* side of that separation, and it is worth
having on its own:

* **PARITY is in LOGSPACE** (`DescriptiveComplexity.parity_mem_LOGSPACE`), by one
  deterministic walk along the order: move through the marked elements carrying
  one bit, the parity of the rank of the element held. The walk is
  `DescriptiveComplexity.parSpec`, an instance of the counter walk
  `DescriptiveComplexity.modSpec`, and it is *functional* outright
  (`DescriptiveComplexity.functional_modSpec`), so determinizing changes nothing
  (`DescriptiveComplexity.TCSpec.det_accepts_iff`).
* **PARITY is not first-order definable**, even order-invariantly
  (`DescriptiveComplexity.parity_not_foDefinable`): EVEN is the special case where
  everything is marked, an FO reduction of one line
  (`DescriptiveComplexity.evenParityInterp`), and first-order definability travels
  backward along reductions.

## What would finish the story, and is not here

`AC⁰ ⊊ LOGSPACE` is now **one theorem away**: PARITY ∉ AC⁰. That theorem is the
switching lemma ([Håstad 1986][hastad1986almost]), a major formalization on its
own, and nothing in this library
proves any AC⁰ lower bound. The gap is deliberate and documented; what is
recorded here is that the *other* three sides of the square – PARITY in LOGSPACE,
PARITY not in FO(≤), EVEN in AC⁰, AC⁰ inside PTIME – are theorems.
-/

@[expose] public section

/- The vocabulary of a marked subset lives in Mathlib's `FirstOrder.Language`
namespace, next to `Language.order` and the vocabularies of the rest of the
catalog. -/
namespace FirstOrder

namespace Language

/-- The relational vocabulary of a *marked subset*: a finite set with a
distinguished subset of it. -/
fo_language markedSet with markedSet where
  /-- `mark x`: the element `x` belongs to the marked subset. -/
  mark : 1

/-- The marking symbol, in the ordered expansion. Sum-language symbols are
referenced through an abbreviation with a declared type, never as a raw
`Sum.inl`, or `rw` fails to match at implicit transparency. -/
abbrev markedSetMarkO : (Language.markedSet.sum Language.order).Relations 1 :=
  Sum.inl markedSetMark

end Language

end FirstOrder

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### The problem -/

section Problem

variable (A : Type) [Language.markedSet.Structure A]

/-- The marked subset of a structure. -/
def Marked : Set A :=
  {x : A | RelMap Language.markedSetMark ![x]}

variable {A}

@[simp]
theorem mem_marked_iff (x : A) : x ∈ Marked A ↔ RelMap Language.markedSetMark ![x] :=
  Iff.rfl

end Problem

/-- **PARITY**: the marked subset has an even number of elements. Contrast
`DescriptiveComplexity.EVEN`, which asks this of the *universe*: that one is AC⁰,
this one is the classical AC⁰ lower bound. -/
def PARITY : DecisionProblem Language.markedSet where
  Holds := fun A _ => Even (Marked A).ncard
  iso_invariant := fun {A B} _ _ e => by
    have hcard : (Marked A).ncard = (Marked B).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun a => relMap_equiv₁ e _ a)
    rw [hcard]

/-- The value of PARITY, unfolded. -/
theorem parity_holds_iff (A : Type) [Language.markedSet.Structure A] :
    PARITY A ↔ Even (Marked A).ncard :=
  Iff.rfl

/-! ### PARITY is a deterministic walk

The walk of `DescriptiveComplexity.modSpec` at modulus two: it moves through the
marked elements in order, carrying the parity of the rank of the one it holds,
and accepts at the last one when that rank is even. An instance with nothing
marked has nothing to walk, and is accepted outright. -/

/-- **The parity walk**: the marked elements, with a counter modulo two. -/
noncomputable def parSpec : TCSpec Language.markedSet :=
  modSpec Language.markedSetMarkO 1 (fun m => decide (m = 0)) true

private theorem accepts_parSpec_iff {A : Type} [Language.markedSet.Structure A]
    [LinearOrder A] [Finite A] [Nonempty A] :
    parSpec.Accepts A ↔ Even (Marked A).ncard := by
  change _ ↔ Even (markedBy Language.markedSetMarkO A).ncard
  rw [parSpec, accepts_modSpec_iff, decide_eq_true_iff, even_iff_two_dvd]
  constructor
  · rintro (⟨-, h0⟩ | ⟨-, h⟩)
    · rw [h0]
      exact dvd_zero _
    · exact (ZMod.natCast_eq_zero_iff _ _).mp h
  · intro h
    by_cases h0 : (markedBy Language.markedSetMarkO A).ncard = 0
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr ⟨h0, (ZMod.natCast_eq_zero_iff _ _).mpr h⟩

/-- **PARITY is FO(DTC) definable**, by the deterministic parity walk: the
determinization changes nothing, the walk being functional. -/
theorem parity_dtcDefinable : DTCDefinable PARITY :=
  ⟨parSpec, fun A _ _ _ _ =>
    (parity_holds_iff A).trans
      ((accepts_parSpec_iff (A := A)).symm.trans
        (TCSpec.det_accepts_iff parSpec (functional_modSpec _ _ _ _)).symm)⟩

/-- **PARITY is in LOGSPACE.** With `DescriptiveComplexity.parity_not_foDefinable`
below, and the AC⁰ layer, this is three of the four sides of `AC⁰ ⊊ LOGSPACE`;
the fourth is PARITY ∉ AC⁰, which this library does not prove.
Registered in the Lax archive as
[`Lax945089.ParityInLogSpace.parity_mem_LOGSPACE`](https://laxarchive.org/lax-945089/Lax945089.ParityInLogSpace.html#s-Lax945089.ParityInLogSpace.parity_mem_LOGSPACE). -/
theorem parity_mem_LOGSPACE : PARITY ∈ LOGSPACE :=
  (mem_LOGSPACE_iff PARITY).mpr parity_dtcDefinable

/-! ### EVEN is the special case where everything is marked -/

/-- The interpretation marking every element: EVEN read as an instance of
PARITY, one dimension and one tag. -/
noncomputable def evenParityInterp :
    FOInterpretation Language.empty Language.markedSet Unit 1 where
  relFormula {_} _ _ := ⊤

/-- Every point of the interpreted structure is marked. -/
theorem marked_evenParityInterp (A : Type) [Language.empty.Structure A] :
    Marked (evenParityInterp.Map A) = Set.univ := by
  ext p
  rw [mem_marked_iff]
  simp only [Set.mem_univ, iff_true]
  rw [FOInterpretation.relMap_map]
  exact Formula.realize_top.mpr trivial

/-- **EVEN reduces to PARITY**: mark everything. -/
noncomputable def even_fo_reduction_parity : EVEN ≤ᶠᵒ PARITY where
  Tag := Unit
  dim := 1
  toInterpretation := evenParityInterp
  correct := fun A _ _ _ => by
    rw [parity_holds_iff, marked_evenParityInterp, Set.ncard_univ, even_holds_iff]
    refine Iff.of_eq (congrArg Even ?_)
    exact Nat.card_congr
      (((Equiv.punitProd (Fin 1 → A)).trans (Equiv.funUnique (Fin 1) A)).symm)

/-- **PARITY is not first-order definable**, even order-invariantly: EVEN is not
(`DescriptiveComplexity.even_not_foDefinable`), and it reduces to PARITY.
Registered in the Lax archive as
[`Lax945089.ParityInLogSpace.parity_not_foDefinable`](https://laxarchive.org/lax-945089/Lax945089.ParityInLogSpace.html#s-Lax945089.ParityInLogSpace.parity_not_foDefinable). -/
theorem parity_not_foDefinable : ¬FODefinable PARITY := fun h =>
  even_not_foDefinable (h.of_foReduction even_fo_reduction_parity)

end DescriptiveComplexity
