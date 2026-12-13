/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.SecondOrder
public import DescriptiveComplexity.Interpretation

/-!
# Datalog programs and the queries they define

A **Datalog program** is a finite set of rules `R(x̄) ← A₁, …, Aₘ`, each atom
of the body being either an atom of the input vocabulary (an *extensional*
atom) or an atom of a relation the program defines (an *intensional* one). Its
semantics is the least model: the intensional facts derivable by firing the
rules from the input structure. A program with a designated goal relation
defines a Boolean query, true when some goal fact is derived
(`DescriptiveComplexity.DatalogQuery`).

The language here is pure Datalog: positive atoms only, no equality, no
order, no constants. Equalities between variables are written by repeating a
variable.

## The problem

For a **fixed** program, evaluating the query is a decision problem on the
input structures: its complexity is the *data complexity* of the program
([Vardi 1982][vardi1982complexity]). Every program defines a problem in
polynomial time, and some program defines a `PTIME`-complete one
(`DescriptiveComplexity.Problems.Datalog`).

## Representation

The intensional relations are the relation variables of a block
(`DescriptiveComplexity.SOBlock`), and an intensional atom is a
`DescriptiveComplexity.SOAtom`, as in the rules of FO(LFP); the `k`
variables of a program are shared by its rules. The least model is an
inductive predicate (`DescriptiveComplexity.DatalogProgram.Derives`), so it
is defined on every structure, finite or not.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

variable {L : Language.{0, 0}}

/-- An extensional atom `R(x_{i₁}, …, x_{iₙ})` over `k` variables. -/
structure EDBAtom (L : Language.{0, 0}) (k : ℕ) where
  /-- The arity of the relation. -/
  n : ℕ
  /-- The relation of the input vocabulary. -/
  rel : L.Relations n
  /-- The arguments, as indices among the `k` variables. -/
  args : Fin n → Fin k

/-- A Datalog rule `head ← edb, idb` over `k` variables. -/
structure DatalogRule (L : Language.{0, 0}) (B : SOBlock) (k : ℕ) where
  /-- The head: an intensional atom. -/
  head : SOAtom B k
  /-- The extensional atoms of the body. -/
  edb : List (EDBAtom L k)
  /-- The intensional atoms of the body. -/
  idb : List (SOAtom B k)

/-- A **Datalog program** over the vocabulary `L`, with a goal relation. -/
structure DatalogProgram (L : Language.{0, 0}) : Type 1 where
  /-- The intensional relations. -/
  B : SOBlock
  /-- The number of variables shared by the rules. -/
  k : ℕ
  /-- The rules. -/
  rules : List (DatalogRule L B k)
  /-- The goal relation. -/
  goal : B.ι

namespace DatalogProgram

variable (P : DatalogProgram L) {A : Type} [L.Structure A]

/-- **The least model of a program**: the intensional facts derived by firing
the rules, a rule firing at a valuation of its variables when its
extensional atoms hold in the structure and its intensional atoms have been
derived. -/
inductive Derives : (Σ i : P.B.ι, Fin (P.B.arity i) → A) → Prop
  | rule {r : DatalogRule L P.B P.k} (hr : r ∈ P.rules) (v : Fin P.k → A)
      (he : ∀ a ∈ r.edb, RelMap a.rel fun j => v (a.args j))
      (hi : ∀ b ∈ r.idb, Derives ⟨b.idx, fun j => v (b.args j)⟩) :
      Derives ⟨r.head.idx, fun j => v (r.head.args j)⟩

variable (A) in
/-- The query of a program: some goal fact is derived. -/
def Accepts : Prop :=
  ∃ x : Fin (P.B.arity P.goal) → A, P.Derives ⟨P.goal, x⟩

variable {P}

/-- Derived facts transport along an isomorphism. -/
theorem derives_map {M N : Type} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    {q : Σ i : P.B.ι, Fin (P.B.arity i) → M} (h : P.Derives q) :
    P.Derives ⟨q.1, fun j => e (q.2 j)⟩ := by
  induction h with
  | @rule r hr v he _ ih =>
    exact .rule hr (fun j => e (v j))
      (fun a ha => (StrongHomClass.map_rel e a.rel _).mpr (he a ha)) ih

theorem accepts_of_iso {M N : Type} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (h : P.Accepts M) : P.Accepts N := by
  obtain ⟨x, hx⟩ := h
  exact ⟨fun j => e (x j), derives_map e hx⟩

end DatalogProgram

/-- **The query of a fixed Datalog program**, as a decision problem: is some
goal fact derived from the input structure? -/
def DatalogQuery [L.IsRelational] (P : DatalogProgram L) : DecisionProblem L where
  Holds A _ := P.Accepts A
  iso_invariant e := ⟨DatalogProgram.accepts_of_iso e, DatalogProgram.accepts_of_iso e.symm⟩

theorem datalogQuery_apply [L.IsRelational] (P : DatalogProgram L) (A : Type) [L.Structure A] :
    DatalogQuery P A ↔ P.Accepts A :=
  Iff.rfl

end DescriptiveComplexity
