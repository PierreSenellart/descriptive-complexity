/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.TruthTableOneCall
public import DescriptiveComplexity.Problems.NaeSatCounting
public import DescriptiveComplexity.Problems.CycleCover.Completeness
public import DescriptiveComplexity.Problems.ThreeColorability.CountDraw
public import DescriptiveComplexity.Problems.CliqueFamily.CountingAll
public import DescriptiveComplexity.Problems.CliqueFamily.CountingBipartite
public import DescriptiveComplexity.Problems.Sat.CountingDnf
public import DescriptiveComplexity.Problems.Sat.CountingRestricted

/-!
# Problems complete for `#P` under truth-table reductions

The counting problems of the catalog that are complete for `#P` with one call
to the target are complete for `#P` under truth-table reductions
(`DescriptiveComplexity.CountingClass.OneCallComplete.truthTableComplete`), i.e.,
they are in its truth-table closure and every problem of `#P` truth-table reduces to
them:
a one-call reduction is a round with a single query, and its post-processing
is an arithmetic term.
-/

@[expose] public section

namespace DescriptiveComplexity

open CountingClass

/-- **#NAE-SAT is truth-table complete for `#P`.** -/
theorem sharpNaeSat_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpNAESAT :=
  sharpNaeSat_sharpP_oneCallComplete.truthTableComplete

/-- **#Set Splitting is truth-table complete for `#P`.** -/
theorem sharpSetSplitting_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpSetSplitting :=
  sharpSetSplitting_sharpP_oneCallComplete.truthTableComplete

/-- **Counting cycle covers is truth-table complete for `#P`.** -/
theorem sharpCycleCover_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpCycleCover :=
  sharpCycleCover_sharpP_oneCallComplete.truthTableComplete

/-- **#3-Colorability is truth-table complete for `#P`.** -/
theorem sharpThreeCol_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpThreeCol :=
  sharpThreeCol_sharpP_oneCallComplete.truthTableComplete

/-- **Counting all the independent sets is truth-table complete for `#P`.** -/
theorem sharpAllIndependentSets_sharpP_truthTableComplete :
    SharpP.TruthTableComplete SharpAllIndependentSets :=
  sharpAllIndependentSets_sharpP_oneCallComplete.truthTableComplete

/-- **#BIS is truth-table complete for `#P`.** -/
theorem sharpBIS_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpBIS :=
  sharpBIS_sharpP_oneCallComplete.truthTableComplete

/-- **#PP2DNF is truth-table complete for `#P`.** -/
theorem sharpPP2DNF_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpPP2DNF :=
  sharpPP2DNF_sharpP_oneCallComplete.truthTableComplete

/-- **#DNF is truth-table complete for `#P`.** -/
theorem sharpDnf_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpDNF :=
  sharpDnf_sharpP_oneCallComplete.truthTableComplete

/-- **Counting all the vertex covers is truth-table complete for `#P`.** -/
theorem sharpAllVertexCovers_sharpP_truthTableComplete :
    SharpP.TruthTableComplete SharpAllVertexCovers :=
  sharpAllVertexCovers_sharpP_oneCallComplete.truthTableComplete

/-- **#2-SAT is truth-table complete for `#P`.** -/
theorem sharpTwoSat_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpTwoSAT :=
  sharpTwoSat_sharpP_oneCallComplete.truthTableComplete

/-- **#HORN-SAT is truth-table complete for `#P`.** -/
theorem sharpHornSat_sharpP_truthTableComplete : SharpP.TruthTableComplete SharpHornSAT :=
  sharpHornSat_sharpP_oneCallComplete.truthTableComplete

/-- **#Monotone-2-SAT is truth-table complete for `#P`.** -/
theorem sharpMonotoneTwoSat_sharpP_truthTableComplete :
    SharpP.TruthTableComplete SharpMonotoneTwoSAT :=
  sharpMonotoneTwoSat_sharpP_oneCallComplete.truthTableComplete

end DescriptiveComplexity
