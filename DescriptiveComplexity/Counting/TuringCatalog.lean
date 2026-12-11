/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.TuringOneCall
public import DescriptiveComplexity.Problems.NaeSatCounting
public import DescriptiveComplexity.Problems.CycleCover.Completeness
public import DescriptiveComplexity.Problems.ThreeColorability.CountDraw
public import DescriptiveComplexity.Problems.CliqueFamily.CountingAll
public import DescriptiveComplexity.Problems.CliqueFamily.CountingBipartite
public import DescriptiveComplexity.Problems.Sat.CountingDnf
public import DescriptiveComplexity.Problems.Sat.CountingRestricted

/-!
# Problems complete for `FP^#P`

The counting problems of the catalog that are complete for `#P` with one call
to the target are complete for `FP^#P` under Turing reductions
(`DescriptiveComplexity.CountingClass.OneCallComplete.turingComplete_fpSharpP`):
a one-call reduction is a round with a single query, and its post-processing
is an arithmetic term.
-/

@[expose] public section

namespace DescriptiveComplexity

open CountingClass

/-- **#NAE-SAT is complete for `FP^#P`.** -/
theorem sharpNaeSat_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpNAESAT :=
  sharpNaeSat_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#Set Splitting is complete for `FP^#P`.** -/
theorem sharpSetSplitting_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpSetSplitting :=
  sharpSetSplitting_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **Counting cycle covers is complete for `FP^#P`.** -/
theorem sharpCycleCover_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpCycleCover :=
  sharpCycleCover_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#3-Colorability is complete for `FP^#P`.** -/
theorem sharpThreeCol_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpThreeCol :=
  sharpThreeCol_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **Counting all the independent sets is complete for `FP^#P`.** -/
theorem sharpAllIndependentSets_fpSharpP_turingComplete :
    FPSharpP.TuringComplete SharpAllIndependentSets :=
  sharpAllIndependentSets_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#BIS is complete for `FP^#P`.** -/
theorem sharpBIS_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpBIS :=
  sharpBIS_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#PP2DNF is complete for `FP^#P`.** -/
theorem sharpPP2DNF_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpPP2DNF :=
  sharpPP2DNF_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#DNF is complete for `FP^#P`.** -/
theorem sharpDnf_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpDNF :=
  sharpDnf_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **Counting all the vertex covers is complete for `FP^#P`.** -/
theorem sharpAllVertexCovers_fpSharpP_turingComplete :
    FPSharpP.TuringComplete SharpAllVertexCovers :=
  sharpAllVertexCovers_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#2-SAT is complete for `FP^#P`.** -/
theorem sharpTwoSat_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpTwoSAT :=
  sharpTwoSat_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#HORN-SAT is complete for `FP^#P`.** -/
theorem sharpHornSat_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpHornSAT :=
  sharpHornSat_sharpP_oneCallComplete.turingComplete_fpSharpP

/-- **#Monotone-2-SAT is complete for `FP^#P`.** -/
theorem sharpMonotoneTwoSat_fpSharpP_turingComplete : FPSharpP.TuringComplete SharpMonotoneTwoSAT :=
  sharpMonotoneTwoSat_sharpP_oneCallComplete.turingComplete_fpSharpP

end DescriptiveComplexity
