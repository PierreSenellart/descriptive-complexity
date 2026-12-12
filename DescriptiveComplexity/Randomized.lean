/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.Defs
public import DescriptiveComplexity.Randomized.Inclusions
public import DescriptiveComplexity.Randomized.Amplify
public import DescriptiveComplexity.Randomized.Counting
public import DescriptiveComplexity.Randomized.PIT

/-!
# Randomized classes

Umbrella file for RP, coRP, ZPP, and BPP, defined as operators on a
deterministic class: a random string is an assignment of a second-order block.

* `DescriptiveComplexity.Randomized.Defs` – the acceptance count, the
  operators `R·𝒞` and `BP·𝒞`, closure under reductions, and the classes.
* `DescriptiveComplexity.Randomized.Inclusions` – `PTIME ⊆ ZPP ⊆ RP ⊆ NP`,
  `coRP ⊆ coNP`, and BPP closed under complement.
* `DescriptiveComplexity.Randomized.Amplify` – two independent runs, and
  `RP ⊆ BPP`.
* `DescriptiveComplexity.Randomized.Counting` – acceptance counts of PTIME
  problems are witness counts, and `BPP ⊆ PP`.
* `DescriptiveComplexity.Randomized.PIT` – arithmetic circuit identity
  testing is in coRP.
-/
