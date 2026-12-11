/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Computability.CodeHaltComplete
public import DescriptiveComplexity.Problems.Hilbert10.Hardness
public import DescriptiveComplexity.Problems.Hilbert10.Membership

/-!
# Hilbert's tenth problem is undecidable

The halves meet: the well-formed halting problem
`DescriptiveComplexity.WFCODEHALT` is RE-hard
(`DescriptiveComplexity.wfCodehalt_RE_hard`) and reduces to
`DescriptiveComplexity.HILBERT10` by writing the equations of the nodes of
the syntax tree (`DescriptiveComplexity.wfCodehalt_fo_reduction_hilbert10`),
so `HILBERT10` is RE-hard (`DescriptiveComplexity.hilbert10_RE_hard`); with
membership (`DescriptiveComplexity.hilbert10_mem_RE`) it is RE-complete
(`DescriptiveComplexity.hilbert10_RE_complete`).

Undecidability (`DescriptiveComplexity.hilbert10_not_computable`) follows with
no computability work of its own, an RE-hard problem being undecidable
(`DescriptiveComplexity.not_computablePred_of_RE_hard`): no algorithm decides
whether a system of Diophantine equations has a solution in the natural
numbers, which is the negative answer to Hilbert's tenth problem
([Matiyasevich 1970][matiyasevich1970enumerable],
[Davis 1973][davis1973hilbert]).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language

/-- **HILBERT10 is RE-hard**: the well-formed halting problem is, and the
equations of the nodes of a syntax tree carry hardness forward. -/
theorem hilbert10_RE_hard : RE.Hard HILBERT10 :=
  RE.hard_of_foReduction wfCodehalt_fo_reduction_hilbert10 wfCodehalt_RE_hard

/-- **HILBERT10 is RE-complete.** -/
theorem hilbert10_RE_complete : RE.Complete HILBERT10 :=
  ⟨hilbert10_mem_RE, hilbert10_RE_hard⟩

instance : DecidableEq ((n : ℕ) × Language.dioph.Relations n) :=
  inferInstanceAs (DecidableEq ((n : ℕ) × diophRel n))

/-- **The vocabulary of systems of equations, presented**: three symbols, one
unary and two ternary. -/
def diophVocab : FinVocab Language.dioph :=
  FinVocab.ofList [⟨1, .one⟩, ⟨3, .add⟩, ⟨3, .mul⟩]
    (by decide) (by rintro ⟨n, R⟩; cases R <;> simp)

/-- **Hilbert's tenth problem is undecidable**: no numbering of the systems of
Diophantine equations has a computable characteristic function for the
solvable ones. -/
theorem hilbert10_not_computable (V : FinVocab Language.dioph) :
    ¬ComputablePred (HILBERT10.toPred V) :=
  not_computablePred_of_RE_hard hilbert10_RE_hard V

end DescriptiveComplexity
