/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Hilbert10.Defs
public import DescriptiveComplexity.Problems.Hilbert10.System
public import DescriptiveComplexity.Problems.Hilbert10.Gadgets
public import DescriptiveComplexity.Problems.Hilbert10.Coding
public import DescriptiveComplexity.Problems.Hilbert10.Hardness
public import DescriptiveComplexity.Problems.Hilbert10.Cert
public import DescriptiveComplexity.Problems.Hilbert10.Membership

/-!
# HILBERT10: does a system of Diophantine equations have a solution?

The umbrella of the `HILBERT10` files. The instance is a **system of
equations**: its elements are the unknowns, and its relations list equations
`x = 1`, `x + y = z`, and `x * y = z` between them. The yes-instances are the
systems with a solution in the natural numbers
(`DescriptiveComplexity.HILBERT10`, in
`DescriptiveComplexity.Problems.Hilbert10.Defs`). Every polynomial equation
unfolds into such a system, one unknown per subterm, so nothing is lost
against a single equation `p = 0`.

The problem is **RE-complete** (`DescriptiveComplexity.hilbert10_RE_complete`)
and therefore **undecidable**
(`DescriptiveComplexity.hilbert10_not_computable`), both in
`DescriptiveComplexity.Computability.Hilbert10Hard`.

**Membership** (`DescriptiveComplexity.hilbert10_mem_RE`) invents a numeral
segment holding the values of a solution, with an addition and a
multiplication table on it. The kernel asks each table only to be contained
in the true operation, by a recurrence along the successor
(`DescriptiveComplexity.Problems.Hilbert10.Cert` for the mathematics,
`DescriptiveComplexity.Problems.Hilbert10.Membership` for the syntax).

**Hardness** (`DescriptiveComplexity.hilbert10_RE_hard`): the reduction
(`DescriptiveComplexity.wfCodehalt_fo_reduction_hilbert10`) is first-order,
order-free, and of dimension one, from the halting problem for a
`Nat.Partrec.Code` drawn as a well-formed syntax tree
(`DescriptiveComplexity.WFCODEHALT`):

* `DescriptiveComplexity.Problems.Hilbert10.System` – a Diophantine set is the
  projection of the solutions of a finite system of elementary equations
  (`DescriptiveComplexity.Hilbert10.dioph_system`);
* `DescriptiveComplexity.Problems.Hilbert10.Gadgets` – the relations between
  the number of a code and those of its arguments, one per constructor, and
  the set of the numbers of the codes halting on `0`, each Diophantine. The
  last one is where the theorem of Davis, Putnam, Robinson, and Matiyasevich
  enters (`DescriptiveComplexity.rePred_dioph`, in
  `DescriptiveComplexity.Diophantine`);
* `DescriptiveComplexity.Problems.Hilbert10.Coding` – a tree has a halting
  code exactly when its nodes can be numbered consistently with those
  relations;
* `DescriptiveComplexity.Problems.Hilbert10.Hardness` – the interpretation
  that writes, at every node, the system of the relations that apply to it.

No program is compiled into equations by the reduction itself: the arithmetic
of *one fixed* set, the halting codes, is all that is ever made Diophantine,
and the instance only contributes the shape of its tree.
-/

@[expose] public section
