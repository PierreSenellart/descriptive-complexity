/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.ZeroOneIP.Counting
public import DescriptiveComplexity.Problems.ZeroOneIP.Hardness
public import DescriptiveComplexity.Problems.Knapsack.CountingHardness
import DescriptiveComplexity.Counting.Subtractive
import all DescriptiveComplexity.Problems.Knapsack.Counting
import all DescriptiveComplexity.Problems.Knapsack.CountingHardness
import all DescriptiveComplexity.Problems.ZeroOneIP.Counting
import all DescriptiveComplexity.Problems.ZeroOneIP.Hardness

/-!
# #0-1 integer programming is parsimoniously `#P`-complete

The reduction of Knapsack to 0-1 integer programming
(`DescriptiveComplexity.Problems.ZeroOneIP.Hardness`) reads a subset-sum instance as a
program with one equation: the items become the columns, and the interpreted
universe is a copy of the input. A set of items is a `0-1` vector, and it sums
to the target exactly when the equation holds, so the solutions correspond
bijectively (`DescriptiveComplexity.IPRed.solEquiv`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

namespace IPRed

open Language Structure

variable (A : Type) [Language.binWeights.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- **The solutions of the one-equation program are the solutions of the
subset-sum instance**, bijectively. -/
def solEquiv {a₀ : A} (ha₀ : IsBot a₀) :
    {S : A → Prop // KnapsackSol A S} ≃
      {x : ipInterp.Map A → Prop // ZeroOneSol (ipInterp.Map A) x} where
  toFun S := ⟨colsOf S.val, ipInterp.map_finite A, isLinOrd_ipLe S.property.2.1,
    (zeroOneSol_colsOf S.property.2.2.1 S.property.2.2.2).1,
      (zeroOneSol_colsOf S.property.2.2.1 S.property.2.2.2).2⟩
  invFun x := ⟨itemsOfCols x.val, ‹Finite A›, isLinOrd_bwLe_of_ipLe x.property.2.1,
    (subsetSum_itemsOfCols ha₀ x.property.2.2.1 x.property.2.2.2).1,
    (subsetSum_itemsOfCols ha₀ x.property.2.2.1 x.property.2.2.2).2⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨x, hx⟩
    refine Subtype.ext (funext fun q => ?_)
    change x (ipPt (q.2 0)) = x q
    rw [← ipPt_surj q]

/-- **Correctness of the interpretation, for counting.** -/
theorem sharpZeroOneIP_map : SharpZeroOneIP (ipInterp.Map A) = SharpKnapsack A := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, IsBot a₀ := Finite.exists_min (id : A → A)
  rw [sharpZeroOneIP_apply, sharpKnapsack_apply]
  exact (Nat.card_congr (solEquiv A ha₀)).symm

end IPRed

open IPRed in
/-- **#Knapsack reduces parsimoniously to #0-1 integer programming.** -/
noncomputable def sharpKnapsack_ordered_parsimonious_sharpZeroOneIP :
    SharpKnapsack ≤ᵖ[≤] SharpZeroOneIP where
  Tag := Unit
  dim := 1
  toInterpretation := ipInterp
  correct A _ _ _ _ := (sharpZeroOneIP_map A).symm

/-- #0-1 integer programming is parsimoniously `#P`-hard. -/
theorem sharpZeroOneIP_sharpP_parsimoniousHard : SharpP.ParsimoniousHard SharpZeroOneIP :=
  SharpP.parsimoniousHard_of_orderedParsimonious
    sharpKnapsack_ordered_parsimonious_sharpZeroOneIP sharpKnapsack_sharpP_parsimoniousHard

/-- **#0-1 integer programming is parsimoniously `#P`-complete**, its entries
being written in binary.
Registered in the Lax archive as
[`Lax280166.ZeroOneIPComplete.sharpZeroOneIP_sharpP_parsimoniousComplete`](https://laxarchive.org/lax-280166/Lax280166.ZeroOneIPComplete.html#s-Lax280166.ZeroOneIPComplete.sharpZeroOneIP_sharpP_parsimoniousComplete). -/
theorem sharpZeroOneIP_sharpP_parsimoniousComplete :
    SharpP.ParsimoniousComplete SharpZeroOneIP :=
  ⟨sharpZeroOneIP_mem_sharpP, sharpZeroOneIP_sharpP_parsimoniousHard⟩

/-- `SharpZeroOneIP` is `#P`-complete: parsimoniously, hence under subtractive
reductions. -/
theorem sharpZeroOneIP_sharpP_complete : SharpP.Complete SharpZeroOneIP :=
  complete_sharpP_of_parsimoniousComplete sharpZeroOneIP_sharpP_parsimoniousComplete

end DescriptiveComplexity
