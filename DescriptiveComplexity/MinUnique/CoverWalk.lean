/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Graph
public import DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.OrderWalk

/-!
# Walking a finite linear order, counted

The cover relation of a finite linear order is a path: from an element, `n`
steps lead to the element whose rank is `n` more, and nowhere else
(`DescriptiveComplexity.MinUnique.steps_covBy_iff`). So a stretch of a graph
that follows the successor of an order – a counter, in lexicographic order on
tuples – has a length that is a difference of ranks, and from the least
element to the greatest it is one less than the number of elements
(`DescriptiveComplexity.MinUnique.steps_covBy_bot_top`).
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

variable {T : Type} [LinearOrder T] [Finite T]

/-- Covering, read on ranks. -/
theorem covBy_iff_orank_succ {x y : T} : x ⋖ y ↔ orank y = orank x + 1 := by
  refine ⟨orank_covBy, fun h => ⟨?_, fun c hc hc' => ?_⟩⟩
  · refine lt_of_not_ge fun hle => ?_
    have := orank_le_orank hle
    omega
  · have h1 := orank_lt_orank hc
    have h2 := orank_lt_orank hc'
    omega

/-- An element covers at most one element. -/
theorem covBy_unique {x y z : T} (hy : x ⋖ y) (hz : x ⋖ z) : y = z :=
  orank_inj ((orank_covBy hy).trans (orank_covBy hz).symm)

/-- **The cover relation is a path**: `n` steps add `n` to the rank. -/
theorem steps_covBy_iff {n : ℕ} {x y : T} :
    Steps (fun a b : T => a ⋖ b) n x y ↔ orank y = orank x + n := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun h => by rw [show x = y from h]; rfl, fun h => orank_inj (by omega)⟩
  | succ n ih =>
    constructor
    · rintro ⟨c, hc, hcy⟩
      have h1 := orank_covBy hc
      have h2 := ih.mp hcy
      omega
    · intro h
      obtain ⟨c, hc⟩ := exists_orank_eq (A := T) (m := orank x + 1)
        (by have := orank_lt_card y; omega)
      exact ⟨c, covBy_iff_orank_succ.mpr hc, ih.mpr (by omega)⟩

/-- **From the least element to the greatest**, the cover relation takes one
step less than there are elements. -/
theorem steps_covBy_bot_top {x y : T} (hx : ∀ a, x ≤ a) (hy : ∀ a, a ≤ y) :
    Steps (fun a b : T => a ⋖ b) (Nat.card T - 1) x y := by
  rw [steps_covBy_iff, orank_eq_zero hx, orank_isTop hy, zero_add]

end MinUnique

end DescriptiveComplexity
