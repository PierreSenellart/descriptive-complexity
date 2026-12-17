/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.CodeHalt.Defs
import DescriptiveComplexity.Syntax

/-!
# WFCODEHALT: the halting problem on well-formed syntax trees

`DescriptiveComplexity.CODEHALT` promises nothing of its instances: a node may
carry two constructor marks, have two first children, and the instance two
roots, the yes-instances being those in which *some* reading of *some* root
halts. That is the right problem to prove hard, and the wrong one to reduce
*from*: a reduction would have to follow every reading at once.

`DescriptiveComplexity.WFCODEHALT` is the same problem restricted to the
instances that are trees in the first-order checkable sense
(`DescriptiveComplexity.CodeGood`): at most one mark per node, functional child
relations, exactly one root. Being well formed is a first-order sentence
(`DescriptiveComplexity.codeGoodF`), so a reduction from this problem may test
it and send an ill-formed instance to a fixed no-instance; and the reduction
that makes `CODEHALT` hard only ever draws well-formed instances, so the
restricted problem is just as hard
(`DescriptiveComplexity.orderedReduction_wfCodehalt`, in
`DescriptiveComplexity.Problems.CodeHalt.Hardness`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-- The symbol of a constructor mark. -/
def codeMarkSym : CodeTag → Language.code.Relations 1
  | .zero => cZero
  | .succ => cSucc
  | .left => cLeft
  | .right => cRight
  | .pair => cPair
  | .comp => cComp
  | .prec => cPrec
  | .rfind => cRfind

theorem mark_iff_relMap_codeMarkSym {A : Type} [Language.code.Structure A] (t : CodeTag) (a : A) :
    Mark t a ↔ RelMap (codeMarkSym t) ![a] := by
  cases t <;> rfl

instance : Fintype CodeTag :=
  ⟨{.zero, .succ, .left, .right, .pair, .comp, .prec, .rfind}, by intro x; cases x <;> simp⟩

/-- **A well-formed code instance with a root**: at most one constructor mark
per node, functional child relations, and exactly one root. -/
structure CodeGood (A : Type) [Language.code.Structure A] : Prop where
  /-- Exclusive marks and functional children. -/
  wf : CodeWF A
  /-- There is a root. -/
  root : ∃ r : A, CRoot r
  /-- There is only one. -/
  root_unique : ∀ r r' : A, CRoot r → CRoot r' → r = r'

/-- Being well formed with a root, as a first-order formula with no free
variable – over an arbitrary type of variables, so that it can be used as a
guard inside a defining formula. -/
noncomputable def codeGoodF {α : Type} : Language.code.Formula α :=
  fo% (∀ x, ⋀ p : {p : CodeTag × CodeTag // p.1 ≠ p.2},
        ¬ ((codeMarkSym p.val.1)(x) ∧ (codeMarkSym p.val.2)(x))) ∧
    (∀ x y z, cArg1(x, y) ∧ cArg1(x, z) → y ≐ z) ∧
    (∀ x y z, cArg2(x, y) ∧ cArg2(x, z) → y ≐ z) ∧
    (∃ r, cRoot(r)) ∧ (∀ r s, cRoot(r) ∧ cRoot(s) → r ≐ s)

theorem realize_codeGoodF {α : Type} {A : Type} [Language.code.Structure A] (v : α → A) :
    (codeGoodF : Language.code.Formula α).Realize v ↔ CodeGood A := by
  simp only [codeGoodF, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_iInf, Formula.realize_imp, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨hex, h1, h2, ⟨r, hr⟩, hru⟩
    refine ⟨⟨fun a t t' ht ht' => ?_, fun a b b' hb hb' => ?_, fun a b b' hb hb' => ?_⟩,
      ⟨r 0, hr⟩, fun r r' hr hr' => ?_⟩
    · by_contra hne
      exact hex (fun _ => a) ⟨(t, t'), hne⟩
        ⟨(mark_iff_relMap_codeMarkSym t a).mp ht, (mark_iff_relMap_codeMarkSym t' a).mp ht'⟩
    · exact h1 ![a, b, b'] ⟨hb, hb'⟩
    · exact h2 ![a, b, b'] ⟨hb, hb'⟩
    · exact hru ![r, r'] ⟨hr, hr'⟩
  · rintro ⟨⟨hex, h1, h2⟩, ⟨r, hr⟩, hru⟩
    refine ⟨fun x p => ?_, fun x h => h1 _ _ _ h.1 h.2, fun x h => h2 _ _ _ h.1 h.2,
      ⟨fun _ => r, hr⟩, fun x h => hru _ _ h.1 h.2⟩
    rintro ⟨ht, ht'⟩
    exact p.property (hex _ _ _ ((mark_iff_relMap_codeMarkSym _ _).mpr ht)
      ((mark_iff_relMap_codeMarkSym _ _).mpr ht'))

/-- Being well formed is invariant under isomorphism. -/
theorem codeGood_equiv {A B : Type} [Language.code.Structure A] [Language.code.Structure B]
    (e : A ≃[Language.code] B) : CodeGood A ↔ CodeGood B := by
  have h := StrongHomClass.realize_sentence e (codeGoodF : Language.code.Sentence)
  rwa [Sentence.Realize, realize_codeGoodF, Sentence.Realize, realize_codeGoodF] at h

/-- **WFCODEHALT**: does the partial recursive code drawn by the instance halt
on input `0`, the instance being a well-formed syntax tree with one root? -/
def WFCODEHALT : DecisionProblem Language.code where
  Holds A _ := CODEHALT A ∧ CodeGood A
  iso_invariant := fun e => and_congr (CODEHALT.iso_invariant e) (codeGood_equiv e)

@[simp]
theorem wfCodehalt_holds_iff (A : Type) [Language.code.Structure A] :
    WFCODEHALT A ↔ CODEHALT A ∧ CodeGood A :=
  Iff.rfl

end DescriptiveComplexity
