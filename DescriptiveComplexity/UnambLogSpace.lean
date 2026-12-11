/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.TransitiveClosureUnamb
public import DescriptiveComplexity.ImmermanSzelepcsenyi

/-!
# UL, by unambiguous transitive closure

**The class UL**: the problems defined by a transitive closure whose walk has
at most one accepting run on every instance
(`DescriptiveComplexity.ULDefinable`), the logical form of unambiguous
logarithmic space
([Buntrock, Jenner, Lange, and Rossmanith 1991][buntrock1991unambiguity];
[Àlvarez and Jenner 1993][alvarez1993very]). As for
`DescriptiveComplexity.LOGSPACE`, the class is what the logic defines, and no
machine model is involved.

It is a `DescriptiveComplexity.ComplexityClass` because the promise survives the
pullback through an interpretation
(`DescriptiveComplexity.ULDefinable.of_orderedReduction`), and it sits inside NL
by forgetting the promise (`DescriptiveComplexity.UL_subset_NL`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language

variable {L : Language.{0, 0}}

/-- **The class UL**: the problems defined by an unambiguous transitive closure,
one whose walk has at most one accepting run on every instance.

Hardness is stated cofinally, exactly as for the other classes of this library
(`DescriptiveComplexity.CofinalHard`). -/
noncomputable def UL : ComplexityClass :=
  .ofMem (fun P => ULDefinable P)
    (fun f h => h.of_foReduction f)
    (fun f h => h.of_orderedReduction f)
    (fun h => ulDefinable_congr h)

/-- Membership in UL is exactly unambiguous FO(TC) definability, by
definition. -/
theorem mem_UL_iff [L.IsRelational] (P : DecisionProblem L) : P ∈ UL ↔ ULDefinable P :=
  Iff.rfl

/-- coUL, the complement class of UL. -/
noncomputable abbrev coUL : ComplexityClass := UL.compl

/-- **UL ⊆ NL**: an unambiguous walk is a walk, and FO(TC) definability is
membership in NL (`DescriptiveComplexity.tcDefinable_iff_mem_NL`). -/
theorem UL_subset_NL : UL ⊆ NL :=
  fun _ _ P hP => (tcDefinable_iff_mem_NL P).mp (ULDefinable.tcDefinable hP)

end DescriptiveComplexity
