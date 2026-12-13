/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Matchings.FromCycleCover
public import DescriptiveComplexity.Counting.TruthTableCatalog

/-!
# Counting the matchings of a bipartite graph is `#P`-complete

`DescriptiveComplexity.sharpBipMatchings_sharpP_truthTableComplete`: the number
of matchings of a bipartite graph, of any size, is `#P`-complete under
truth-table reductions ([Valiant 1979][valiant1979enumeration]).

Hardness is from the permanent, i.e., from counting cycle covers, by
interpolation (`DescriptiveComplexity.sharpCycleCover_truthTable_sharpBipMatchings`,
in `DescriptiveComplexity.Problems.Matchings.FromCycleCover`): the cycle
covers are the perfect matchings of the double cover, and their number is
the constant coefficient of a polynomial whose values are numbers of
matchings, recovered by solving a Vandermonde system. Whether a bipartite
graph has a perfect matching can be decided in polynomial time, so the
hardness of counting does not come from a hard decision problem.
-/

@[expose] public section

namespace DescriptiveComplexity

/-- **Counting the matchings of a bipartite graph is truth-table complete for
`#P`.** -/
theorem sharpBipMatchings_sharpP_truthTableComplete :
    SharpP.TruthTableComplete SharpBipMatchings :=
  ⟨.of_mem sharpBipMatchings_mem_sharpP,
    CountingClass.TruthTableHard.of_truthTable
      sharpCycleCover_truthTable_sharpBipMatchings
      sharpCycleCover_sharpP_truthTableComplete.2⟩

end DescriptiveComplexity
