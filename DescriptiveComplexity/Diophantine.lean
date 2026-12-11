/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Diophantine.Arith
public import DescriptiveComplexity.Diophantine.BoundedForall
public import DescriptiveComplexity.Diophantine.Partrec

/-!
# Recursively enumerable sets are Diophantine

Umbrella file for the theorem of Davis, Putnam, Robinson, and Matiyasevich,
on top of Mathlib's `Dioph`: a recursively enumerable set of natural numbers
is the set of parameters at which some polynomial equation has a solution
(`DescriptiveComplexity.rePred_dioph`). Nothing here is about finite
structures; it is the number theory the reduction to
`DescriptiveComplexity.HILBERT10` rests on.

Mathlib supplies Matiyasevich's half, that exponentiation is Diophantine
(`Dioph.pow_dioph`, [Matiyasevich 1970][matiyasevich1970enumerable]). The
other half is built here, along the lines of
[Davis 1973][davis1973hilbert]:

1. `DescriptiveComplexity.Diophantine.Arith` – binomial coefficients, the
   factorial, and the products `∏ k < y, (1 + (k + 1) * t)` are Diophantine,
   each read off a quotient or a residue of a power.
2. `DescriptiveComplexity.Diophantine.BoundedForall` – **a bounded universal
   quantifier preserves Diophantine sets**
   (`DescriptiveComplexity.forall_lt_dioph`,
   [Davis, Putnam, and Robinson 1961][davis1961decision]): the witnesses of
   the `y` instances are packed into one number by the Chinese remainder
   theorem, at the moduli `1 + (k + 1) * Q!`.
3. `DescriptiveComplexity.Diophantine.Partrec` – **the graph of a partial
   recursive function is Diophantine**
   (`DescriptiveComplexity.diophGraph_of_partrec`), by induction on
   `Nat.Partrec`: primitive recursion guesses the sequence of intermediate
   values through Gödel's β function and checks it with a bounded universal
   quantifier, and so does unbounded search.
-/

@[expose] public section
