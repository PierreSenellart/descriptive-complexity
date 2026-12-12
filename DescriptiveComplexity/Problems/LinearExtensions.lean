/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.LinearExtensions.FromCycleCover
public import DescriptiveComplexity.Counting.TruthTableCatalog

/-!
# Counting linear extensions is `#P`-complete

The number of linear extensions of a partial order is `#P`-complete
[Brightwell and Winkler 1991][brightwell1991counting], and stays so for the
orders of height two [Dittmer and Pak 2020][dittmer2020counting]:

* `DescriptiveComplexity.sharpLinearExtensions_sharpP_truthTableComplete`;
* `DescriptiveComplexity.sharpHeightTwoLinearExtensions_sharpP_truthTableComplete`.

Completeness is under truth-table reductions
(`DescriptiveComplexity.TruthTableReducible`), not parsimonious ones: the
number of linear extensions has a randomized approximation scheme, which a
parsimonious reduction from `#SAT` would carry over to it.

Hardness is by reduction from the permanent, i.e., from counting cycle covers
(`DescriptiveComplexity.sharpCycleCover_truthTable_of_countsLinExt`, in
`DescriptiveComplexity.Problems.LinearExtensions.FromCycleCover`), and not by
the reduction from `#3SAT` of the original proof: the number of cycle covers
is recovered from its residues modulo polynomially many primes, each read off
the number of linear extensions of one relation of height two. The reduction
of arbitrary relations to height two, in the manner of Dittmer and Pak, is
`DescriptiveComplexity.sharpLinearExtensions_truthTable_heightTwo`.
-/

@[expose] public section

namespace DescriptiveComplexity

/-- **Counting linear extensions is truth-table complete for `#P`.** -/
theorem sharpLinearExtensions_sharpP_truthTableComplete :
    SharpP.TruthTableComplete SharpLinearExtensions :=
  ⟨.of_mem sharpLinearExtensions_mem_sharpP,
    CountingClass.TruthTableHard.of_truthTable
      sharpCycleCover_truthTable_sharpLinearExtensions
      sharpCycleCover_sharpP_truthTableComplete.2⟩

/-- **Counting linear extensions in height two is truth-table complete for
`#P`.** -/
theorem sharpHeightTwoLinearExtensions_sharpP_truthTableComplete :
    SharpP.TruthTableComplete SharpHeightTwoLinearExtensions :=
  ⟨.of_mem sharpHeightTwoLinearExtensions_mem_sharpP,
    CountingClass.TruthTableHard.of_truthTable
      sharpCycleCover_truthTable_sharpHeightTwoLinearExtensions
      sharpCycleCover_sharpP_truthTableComplete.2⟩

end DescriptiveComplexity
