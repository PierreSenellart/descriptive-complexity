/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Defines
public import DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.OrderWalk

/-!
# What the step of a sweep over a tower reads

The step of a sweep (`DescriptiveComplexity.Digits.sweep`) over a tower is a
formula of the ordered vocabulary expanded by the relations of the tower and
by those of the sweep. To write it with
`DescriptiveComplexity.Defines`, the family of structures is the instances
together with an assignment of the relations of the sweep
(`DescriptiveComplexity.Digits.SwEnv`), and the atoms are:

* the formulas of the tower, read at the limit of the tower
  (`DescriptiveComplexity.Digits.SwEnv.defines_tower`), among them those of
  the ordered vocabulary (`DescriptiveComplexity.Digits.SwEnv.defines_base`)
  and the lexicographic order of tuples;
* the rows of the sweep, read in the assignment
  (`DescriptiveComplexity.Digits.SwEnv.defines_row`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

namespace Digits

variable {K : Language.{0, 0}}

/-- **An instance, with an assignment of the relations of a block**: the
members of the family over which the step of a sweep over the tower `e` is
read. -/
structure SwEnv (e : StepDef (K.sum Language.order)) (B : SOBlock) : Type 1 where
  /-- The universe. -/
  A : Type
  [str : K.Structure A]
  [ord : LinearOrder A]
  [fin : Finite A]
  [ne : Nonempty A]
  /-- The assignment of the relations of the block. -/
  ρ : B.Assignment A

attribute [instance] SwEnv.str SwEnv.ord SwEnv.fin SwEnv.ne

namespace SwEnv

variable {e : StepDef (K.sum Language.order)} {B : SOBlock}

/-- The structure a step is read in. -/
@[instance_reducible]
noncomputable def strOf (x : SwEnv e B) :
    (((K.sum Language.order).sum e.B.lang).sum B.lang).Structure x.A :=
  @SOBlock.structure₁ _ B x.A (ctxStr e x.A) x.ρ

variable {α : Type}

/-- **A formula of the tower**, read at its limit. -/
theorem defines_tower (φ : ((K.sum Language.order).sum e.B.lang).Formula α) :
    Defines SwEnv.A (strOf (e := e) (B := B)) fun x v =>
      @Formula.Realize _ x.A (ctxStr e x.A) α φ v := by
  refine ⟨LHom.sumInl.onFormula φ, fun x v => ?_⟩
  let := ctxStr e x.A
  let := B.structure x.ρ
  exact LHom.realize_onFormula _ φ

/-- **A formula of the ordered vocabulary.** -/
theorem defines_base (φ : (K.sum Language.order).Formula α) :
    Defines SwEnv.A (strOf (e := e) (B := B)) fun _ v => φ.Realize v :=
  (defines_tower (LHom.sumInl.onFormula φ)).congr fun x v => by
    let := e.B.structure (e.inflLimit x.A)
    exact (LHom.realize_onFormula _ φ).symm

/-- **A relation of the tower**, at given variables. -/
theorem defines_rel {r : ℕ} (j : e.B.lang.Relations r) (xs : Fin r → α) :
    Defines SwEnv.A (strOf (e := e) (B := B)) fun x v =>
      e.inflLimit x.A j.val fun k => v (xs (Fin.cast j.property k)) :=
  (defines_tower (ctxAt j xs)).congr fun _ _ => Iff.rfl

/-- The lexicographic order of tuples. -/
theorem defines_lexLe {n : ℕ} (xs ys : Fin n → α) :
    Defines SwEnv.A (strOf (e := e) (B := B)) fun x (v : α → x.A) =>
      toLex (v ∘ xs) ≤ toLex (v ∘ ys) :=
  (defines_base (lexSelLeF xs ys)).congr fun _ _ => (realize_lexSelLeF xs ys).symm

/-- The least tuple. -/
theorem defines_bot {n : ℕ} (xs : Fin n → α) :
    Defines SwEnv.A (strOf (e := e) (B := B)) fun x (v : α → x.A) =>
      ∀ c : Lex (Fin n → x.A), toLex (v ∘ xs) ≤ c :=
  (defines_base (minTupF xs)).congr fun _ _ =>
    tup_isBot_iff.trans (realize_minTupF xs).symm

/-- The greatest tuple. -/
theorem defines_top {n : ℕ} (xs : Fin n → α) :
    Defines SwEnv.A (strOf (e := e) (B := B)) fun x (v : α → x.A) =>
      ∀ c : Lex (Fin n → x.A), c ≤ toLex (v ∘ xs) :=
  (defines_base (maxTupF xs)).congr fun _ _ =>
    tup_isTop_iff.trans (realize_maxTupF xs).symm

/-- Covering in the lexicographic order. -/
theorem defines_covBy {n : ℕ} (xs ys : Fin n → α) :
    Defines SwEnv.A (strOf (e := e) (B := B)) fun x (v : α → x.A) =>
      toLex (v ∘ xs) ⋖ toLex (v ∘ ys) :=
  (defines_base (succTupF xs ys)).congr fun _ _ =>
    tupSucc_iff_covBy.symm.trans (realize_succTupF xs ys).symm

end SwEnv

/-- **A row of the sweep**, read in the assignment. -/
theorem SwEnv.defines_row {e : StepDef (K.sum Language.order)} {a q ℓ : ℕ} {α : Type}
    (ws : Fin a → α) (is : Fin q → α) (ps : Fin ℓ → α) :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := sweepBlock a q ℓ)) fun x v =>
      x.ρ true (j3 (v ∘ ws) (v ∘ is) (v ∘ ps)) :=
  (Defines.formula (rowAt ws is ps)).congr fun x v => by
    let := ctxStr e x.A
    exact (realize_rowAt (M := (K.sum Language.order).sum e.B.lang) x.ρ ws is ps v).symm

end Digits

end DescriptiveComplexity
