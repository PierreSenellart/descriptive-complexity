/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Graph
public import DescriptiveComplexity.MinUnique.CoverWalk
public import DescriptiveComplexity.MinUnique.Machine
public import DescriptiveComplexity.MinUnique.Sound
public import DescriptiveComplexity.MinUnique.Unambiguous
public import DescriptiveComplexity.MinUnique.Complete
public import DescriptiveComplexity.MinUnique.Table
public import DescriptiveComplexity.MinUnique.Spec

/-!
# Unambiguous inductive counting on min-unique graphs

Umbrella file for the machine of
[Reinhardt and Allender 2000][reinhardt2000making]: a nondeterministic machine
on a finite graph that looks for a source reaching a target from which every
shortest path is unique, and that has at most one accepting run on *every*
graph.

* `DescriptiveComplexity.MinUnique.Graph` – distances from a vertex, balls and
  spheres, and min-uniqueness (`DescriptiveComplexity.MinUnique.MinUniqueFrom`).
* `DescriptiveComplexity.MinUnique.Machine` – the machine
  (`DescriptiveComplexity.MinUnique.MStep`), on vertices and natural numbers.
* `DescriptiveComplexity.MinUnique.Sound`,
  `DescriptiveComplexity.MinUnique.Complete` and
  `DescriptiveComplexity.MinUnique.Unambiguous` – what it accepts, and that it
  has at most one accepting run.
* `DescriptiveComplexity.MinUnique.Table` – the machine as a table of atomic
  constraints on registers.
* `DescriptiveComplexity.MinUnique.CoverWalk` – the cover relation of a finite
  linear order is a path, whose lengths are differences of ranks.
* `DescriptiveComplexity.MinUnique.Spec` – the table inside a single
  unambiguous transitive closure (`DescriptiveComplexity.MinUnique.muSpec`).

Nothing before the last file is first-order.
-/
