/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Weights
public import DescriptiveComplexity.Isolation.Code
public import DescriptiveComplexity.Isolation.Graph
public import DescriptiveComplexity.Isolation.Counter
public import DescriptiveComplexity.Isolation.Gadget
public import DescriptiveComplexity.Isolation.Seed
public import DescriptiveComplexity.Isolation.Definable
public import DescriptiveComplexity.Isolation.Formulas
public import DescriptiveComplexity.Isolation.Reduction

/-!
# Isolating shortest paths, and the reduction of REACH to MIN-UNIQUE REACH

Umbrella file for the reduction of [Hoza 2026][hoza2026nl]: weights, read off
a seed of logarithmic length, under which the minimum-weight paths of a
layered digraph are unique, and a graph, drawn in logarithmic space, whose
shortest paths are those minimum-weight paths.

* `DescriptiveComplexity.Isolation.Weights` – the isolation theorem
  (`DescriptiveComplexity.Isolation.exists_minIsolating`).
* `DescriptiveComplexity.Isolation.Code` – a code of the distance the theorem
  needs, carried by a seed
  (`DescriptiveComplexity.Isolation.exists_code_minIsolating`).
* `DescriptiveComplexity.Isolation.Graph` – from weights to lengths: a vertex
  of weight `w` becomes a chain of `w` edges, and what it takes for a graph to
  draw those chains (`DescriptiveComplexity.Isolation.Draws`).
* `DescriptiveComplexity.Isolation.Counter` – stretches of a prescribed
  length: tuples below given bounds, walked in lexicographic order.
* `DescriptiveComplexity.Isolation.Gadget` – the graph of the reduction,
  stated on ranks (`DescriptiveComplexity.Isolation.Gadget.GE`).
* `DescriptiveComplexity.Isolation.Seed` – the seeds a vertex carries, the
  sizes, and correctness on the graph
  (`DescriptiveComplexity.Isolation.Gadget.exists_good_iff`).
* `DescriptiveComplexity.Isolation.Definable` – the predicates a reduction
  may read (`DescriptiveComplexity.Isolation.Dfn`).
* `DescriptiveComplexity.Isolation.Formulas` – the edges of the graph are
  definable (`DescriptiveComplexity.Isolation.Gadget.dfn_ge`).
* `DescriptiveComplexity.Isolation.Reduction` – the reduction
  (`DescriptiveComplexity.Isolation.reach_dtc_reduction_muReach`).

Nothing before `DescriptiveComplexity.Isolation.Definable` is first-order.
-/
