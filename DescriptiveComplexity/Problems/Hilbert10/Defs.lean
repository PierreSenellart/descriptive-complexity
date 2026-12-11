/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Interpretation
import all DescriptiveComplexity.Interpretation

/-!
# HILBERT10: does a system of Diophantine equations have a solution?

Hilbert's tenth problem, as a problem on finite structures. The instance is a
**system of equations** in the normal form every polynomial system reduces to:
the elements are the unknowns, and three relations list the equations, each of
one of the shapes

```
x = 1        x + y = z        x * y = z
```

The yes-instances are the systems with a solution in the natural numbers
(`DescriptiveComplexity.HILBERT10`).

This is Hilbert's problem in the form Matiyasevich's theorem is usually applied
to, and it loses nothing: a polynomial equation is turned into such a system by
naming its subterms, and conversely the system is the single equation saying
that the sum of the squares of `x - 1`, `x + y - z` and `x * y - z`, over all
the listed equations, vanishes. Natural-number unknowns rather than integers is
the convention of Mathlib's `Dioph` and of
[Davis 1973][davis1973hilbert]; the two versions of the problem reduce to each
other by Lagrange's four-square theorem.

Nothing is promised of an instance, and nothing needs to be: an unknown that
occurs in no equation is free, and a relation holding of arbitrary triples is
just a larger system.
-/

@[expose] public section

/- The language of Diophantine systems lives in Mathlib's
`FirstOrder.Language` namespace, next to `Language.graph` and
`Language.order`. -/
namespace FirstOrder

namespace Language

/-- Relation symbols of Diophantine systems. -/
inductive diophRel : ℕ → Type
  /-- `one x`: the equation `x = 1`. -/
  | one : diophRel 1
  /-- `add x y z`: the equation `x + y = z`. -/
  | add : diophRel 3
  /-- `mul x y z`: the equation `x * y = z`. -/
  | mul : diophRel 3
  deriving DecidableEq

/-- The relational language of Diophantine systems: one relation for each of
the three shapes of equations. -/
protected def dioph : Language :=
  ⟨fun _ => Empty, diophRel⟩
  deriving IsRelational

/-- The symbol of the equations `x = 1`. -/
abbrev dOne : Language.dioph.Relations 1 := .one

/-- The symbol of the equations `x + y = z`. -/
abbrev dAdd : Language.dioph.Relations 3 := .add

/-- The symbol of the equations `x * y = z`. -/
abbrev dMul : Language.dioph.Relations 3 := .mul

end Language

end FirstOrder

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

section Solutions

variable {A B : Type} [Language.dioph.Structure A] [Language.dioph.Structure B]

/-- The system contains the equation `a = 1`. -/
def DOne (a : A) : Prop := RelMap dOne ![a]

/-- The system contains the equation `a + b = c`. -/
def DAdd (a b c : A) : Prop := RelMap dAdd ![a, b, c]

/-- The system contains the equation `a * b = c`. -/
def DMul (a b c : A) : Prop := RelMap dMul ![a, b, c]

/-- **A solution of the system**: an assignment of natural numbers to the
unknowns satisfying every listed equation. -/
structure IsSolution (ν : A → ℕ) : Prop where
  /-- The equations `a = 1`. -/
  one : ∀ a, DOne a → ν a = 1
  /-- The equations `a + b = c`. -/
  add : ∀ a b c, DAdd a b c → ν a + ν b = ν c
  /-- The equations `a * b = c`. -/
  mul : ∀ a b c, DMul a b c → ν a * ν b = ν c

/-- A solution, read along an isomorphism of systems. -/
theorem IsSolution.comp_equiv {ν : B → ℕ} (h : IsSolution ν) (e : A ≃[Language.dioph] B) :
    IsSolution (ν ∘ e) where
  one a ha := h.one _ ((relMap_equiv₁ e dOne a).mp ha)
  add a b c hc := h.add _ _ _ ((relMap_equiv₃ e dAdd a b c).mp hc)
  mul a b c hc := h.mul _ _ _ ((relMap_equiv₃ e dMul a b c).mp hc)

end Solutions

/-- **HILBERT10**: does the system of Diophantine equations drawn in the
instance have a solution in the natural numbers? -/
def HILBERT10 : DecisionProblem Language.dioph where
  Holds A _ := ∃ ν : A → ℕ, IsSolution ν
  iso_invariant := fun {_ _} _ _ e =>
    ⟨fun ⟨ν, h⟩ => ⟨ν ∘ e.symm, h.comp_equiv e.symm⟩, fun ⟨ν, h⟩ => ⟨ν ∘ e, h.comp_equiv e⟩⟩

@[simp]
theorem hilbert10_holds_iff (A : Type) [Language.dioph.Structure A] :
    HILBERT10 A ↔ ∃ ν : A → ℕ, IsSolution ν :=
  Iff.rfl

end DescriptiveComplexity
