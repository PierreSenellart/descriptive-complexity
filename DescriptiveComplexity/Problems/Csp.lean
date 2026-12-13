/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Defs
public import DescriptiveComplexity.Problems.Csp.Reduction
public import DescriptiveComplexity.Problems.Csp.Membership
public import DescriptiveComplexity.Problems.Csp.Polymorphism
public import DescriptiveComplexity.Problems.Csp.BooleanClone
public import DescriptiveComplexity.Problems.Csp.Hardness
public import DescriptiveComplexity.Problems.Csp.Horn
public import DescriptiveComplexity.Problems.Csp.Krom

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
([Jeavons 1998][jeavons1998algebraic]).

## Schaefer's theorem

`DescriptiveComplexity.csp_schaefer`, Schaefer's dichotomy for Boolean
templates ([Schaefer 1978][schaefer1978complexity]) in the algebraic form of
[Chen 2006][chen2006rendezvous], except for the affine case:

* a template with a constant, conjunction, disjunction, or majority as a
  polymorphism has its CSP in PTIME, by SO-Horn
  (`DescriptiveComplexity.csp_mem_PTIME_of_horn`) or SO-Krom
  (`DescriptiveComplexity.csp_mem_NL_of_maj`) definitions checking the Horn
  or two-literal clauses its relations satisfy;
* a template with none of these nor minority as a polymorphism has an
  NP-complete CSP
  (`DescriptiveComplexity.csp_NP_complete_of_not_schaeferTractable`): its
  polymorphisms are projections and negated projections
  (`DescriptiveComplexity.eq_proj_or_neg_of_not_schaeferTractable`), so it
  pp-defines every relation closed under negation
  (`DescriptiveComplexity.exists_ppFormula_of_preserves`) and pp-interprets the
  triangle.

The remaining case, minority (affine relations, linear equations over the
two-element field), is in PTIME by Gaussian elimination, which is not
formalized here.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder SchaeferOp

/-- **Schaefer's theorem**, except for the affine case: the CSP of a Boolean
template is in PTIME when a constant, conjunction, disjunction, or majority is
a polymorphism, and NP-complete when none of these nor minority is. -/
theorem csp_schaefer {L : Language.{0, 0}} [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (B : L.Structure Bool) :
    ((IsPolymorphism (L := L) Bool (const false) ∨ IsPolymorphism (L := L) Bool (const true) ∨
        IsPolymorphism (L := L) Bool and2 ∨ IsPolymorphism (L := L) Bool or2 ∨
        IsPolymorphism (L := L) Bool maj3) → @CSP L _ Bool B ∈ PTIME) ∧
      (¬SchaeferTractable B → NP.Complete (@CSP L _ Bool B)) := by
  refine ⟨fun h => ?_, csp_NP_complete_of_not_schaeferTractable B⟩
  rcases h with h | h | h | h | h
  · exact csp_mem_PTIME_of_horn B (Or.inl h)
  · exact csp_mem_PTIME_of_horn B (Or.inr (Or.inl h))
  · exact csp_mem_PTIME_of_horn B (Or.inr (Or.inr (Or.inl h)))
  · exact csp_mem_PTIME_of_horn B (Or.inr (Or.inr (Or.inr h)))
  · exact csp_mem_PTIME_of_maj B h

end DescriptiveComplexity
