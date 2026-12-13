/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Defs
public import DescriptiveComplexity.Problems.Csp.Reduction
public import DescriptiveComplexity.Problems.Csp.Membership

/-!
# Constraint satisfaction problems

The CSP of a template `B` (`DescriptiveComplexity.CSP`) asks for a
homomorphism to `B`; for a finite template over a finite vocabulary it is in
NP (`DescriptiveComplexity.csp_mem_NP`), the homomorphism being guessed as one
unary relation per element of `B`. When `B'` pp-interprets `B`
(`DescriptiveComplexity.PPInterpretation`), `CSP(B)` reduces to `CSP(B')` by a
first-order reduction without order
(`DescriptiveComplexity.PPInterpretation.cspReduction`); pp-definability is
the case of dimension one (`DescriptiveComplexity.PPInterpretation.ofDefinable`).
This is the reduction on which the algebraic approach to CSPs rests
([Jeavons 1998][jeavons1998algebraic]), and the first step towards Schaefer's
dichotomy for Boolean templates ([Schaefer 1978][schaefer1978complexity]).
-/
