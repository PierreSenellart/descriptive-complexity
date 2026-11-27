import Mathlib
import DescriptiveComplexity.Decoding

/-!
Problem file of the tests of the linter (`template/scripts/CodingLint.lean`).

An instance is a list of pairs of numbers and a number written in binary. The
vocabulary, a trivial problem, and an encoder and a decoder that the linter
accepts are defined here; each test case is a statement file `Spec.lean` that
replaces one piece of them. The proofs are `sorry`: the linter reads what the
encoder and the decoder compute with, not their proofs.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

structure Instance where
  /-- A list of pairs; its length counts toward the size. -/
  edges : List (ℕ × ℕ)
  /-- A number written in binary: its bit length counts toward the size, its
  value does not. -/
  num : ℕ

def size (x : Instance) : ℕ := x.edges.length + Nat.size x.num

def IsYes (_ : Instance) : Prop := True

inductive Rel : ℕ → Type
  | edge : Rel 2
  | bit : Rel 1

def L : Language := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

def P : DecisionProblem L := ⟨fun _ _ => True, fun _ => Iff.rfl⟩

/-- The universe of the reference encoding: one element per pair and per bit. -/
abbrev U (x : Instance) : Type := Fin (x.edges.length + Nat.size x.num + 1)

def rel (x : Instance) : ∀ {n}, Rel n → (Fin n → U x) → Bool
  | _, .edge, t => decide ((t 0).val < (t 1).val)
  | _, .bit, t => x.num.testBit (t 0).val

/-- An encoder that the linter accepts. -/
def baseEncoding : Encoding L Instance where
  size := size
  Univ := U
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x := rel x
  card_le := sorry
  le_card := sorry

/-- The pairs of a structure. -/
def readEdges (S : FinPresentation L) : List (ℕ × ℕ) :=
  ((List.finRange S.card ×ˢ List.finRange S.card).filter
    fun p => S.relBool (.edge : Rel 2) ![p.1, p.2]).map fun p => (p.1.val, p.2.val)

/-- The number of a structure, read from its bits. -/
def readNum (S : FinPresentation L) : ℕ :=
  Nat.ofBits fun i : Fin S.card => S.relBool (.bit : Rel 1) ![i]

/-- A decoder that the linter accepts. -/
def baseDec (S : FinPresentation L) : Option Instance := some ⟨readEdges S, readNum S⟩

end Problem
