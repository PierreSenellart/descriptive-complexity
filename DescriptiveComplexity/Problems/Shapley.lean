/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Game
public import DescriptiveComplexity.Problems.Shapley.Membership
public import DescriptiveComplexity.Problems.Shapley.FromKnapsack
public import DescriptiveComplexity.Problems.Knapsack.CountingHardness
public import DescriptiveComplexity.Counting.TruthTableOneCall

/-!
# The Shapley–Shubik index is `#P`-complete

`DescriptiveComplexity.sharpShapleyShubik_sharpP_truthTableComplete`: the
Shapley–Shubik index of a player in a weighted voting game, with weights and
quota written in binary, is `#P`-complete under truth-table reductions
([Deng and Papadimitriou 1994][deng1994complexity]). The index is the Shapley
value of the player in the game
([Shapley and Shubik 1954][shapley1954method]); the problem counts the
orderings of the players in which the player is pivotal, which is the value
times the factorial of the number of players
(`DescriptiveComplexity.sharpShapleyShubik_eq_shapleyValue`, for the
textbook definition of the Shapley value of a cooperative game).

Membership guesses an ordering and checks, with two ripple-carry additions,
that the coalition before the player loses and wins once the player joins
(`DescriptiveComplexity.sharpShapleyShubik_mem_sharpP`). Hardness is from
#Knapsack, by interpolation
(`DescriptiveComplexity.sharpKnapsack_truthTable_sharpShapleyShubik`): one
game for each number of heavy players, and a linear system whose matrix is,
up to diagonal factors, a matrix of rising factorials, which has a
Vandermonde determinant.
-/

@[expose] public section

namespace DescriptiveComplexity

/-- **The Shapley–Shubik index is truth-table complete for `#P`.** -/
theorem sharpShapleyShubik_sharpP_truthTableComplete :
    SharpP.TruthTableComplete SharpShapleyShubik :=
  ⟨.of_mem sharpShapleyShubik_mem_sharpP,
    CountingClass.TruthTableHard.of_truthTable
      sharpKnapsack_truthTable_sharpShapleyShubik
      (oneCallComplete_sharpP_of_parsimoniousComplete
        sharpKnapsack_sharpP_parsimoniousComplete).truthTableComplete.2⟩

end DescriptiveComplexity
