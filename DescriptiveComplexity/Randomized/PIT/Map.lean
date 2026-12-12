/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.FixedPointInflationaryLFP
public import DescriptiveComplexity.FixedPointOrderTransfer
import all DescriptiveComplexity.FixedPointStep
import all DescriptiveComplexity.FixedPointInflationary

/-!
# A simultaneous induction read in an expanded vocabulary

`DescriptiveComplexity.StepDef.mapL`: the formulas of a simultaneous induction
over `L`, translated along a map of vocabularies `φ : L →ᴸ L'`. On a structure
where `φ` is an expansion, the translated induction has the same stages and
the same value (`DescriptiveComplexity.StepDef.ifpHolds_mapL`).

This is how an induction written over an ordered vocabulary `K.sum order` is
read over a vocabulary carrying its own order symbol, as the randomized
classes have it: the map sends the order symbol to the instance's own, and the
problem the induction defines is in PTIME
(`DescriptiveComplexity.StepDef.toProblem_mem_PTIME`), being order-free
FO(IFP) definable.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace StepDef

variable {L L' : Language.{0, 0}} (φ : L →ᴸ L') (d : StepDef L)

/-- The induction `d`, its formulas translated along `φ`. -/
noncomputable def mapL : StepDef L' where
  B := d.B
  step := fun i => (LHom.sumMap φ (LHom.id d.B.lang)).onFormula (d.step i)
  out := (LHom.sumMap φ (LHom.id d.B.lang)).onSentence d.out

variable {A : Type} [L.Structure A] [L'.Structure A] [φ.IsExpansionOn A]

private theorem realize_mapL {α : Type} (ρ : d.B.Assignment A) (ψ : (L.sum d.B.lang).Formula α)
    (v : α → A) :
    (@Formula.Realize _ A (d.B.structure₁ (L := L') ρ) _
      ((LHom.sumMap φ (LHom.id d.B.lang)).onFormula ψ) v) ↔
      @Formula.Realize _ A (d.B.structure₁ (L := L) ρ) _ ψ v := by
  let := d.B.structure₁ (L := L) ρ
  let := d.B.structure₁ (L := L') ρ
  exact LHom.realize_onFormula (φ := LHom.sumMap φ (LHom.id d.B.lang)) ψ

private theorem next_mapL (ρ : d.B.Assignment A) : (d.mapL φ).next ρ = d.next ρ := by
  funext i x
  exact propext (d.realize_mapL φ ρ (d.step i) x)

private theorem inflStage_mapL (n : ℕ) : (d.mapL φ).inflStage A n = d.inflStage A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i x
    rw [(d.mapL φ).inflStage_succ, d.inflStage_succ, ih]
    refine propext (or_congr Iff.rfl ?_)
    exact iff_of_eq (congrFun (congrFun (d.next_mapL φ (d.inflStage A n)) i) x)

/-- **The translated induction has the same value.** -/
theorem inflLimit_mapL : (d.mapL φ).inflLimit A = d.inflLimit A := by
  funext i x
  exact propext (exists_congr fun n => iff_of_eq
    (congrFun (congrFun (d.inflStage_mapL φ n) i) x))

/-- **The translated induction holds exactly when the original one does.** -/
theorem ifpHolds_mapL : (d.mapL φ).IFPHolds A ↔ d.IFPHolds A := by
  rw [IFPHolds, IFPHolds, d.inflLimit_mapL φ]
  exact d.realize_mapL φ (d.inflLimit A) d.out default

/-- The value of an induction is isomorphism-invariant. -/
theorem ifpHolds_iso (d : StepDef L) {M N : Type} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : d.IFPHolds M ↔ d.IFPHolds N :=
  d.ifpHolds_equiv e

/-- The problem an induction defines, order-free. -/
def toProblem [L.IsRelational] (d : StepDef L) : DecisionProblem L where
  Holds := fun A _ => d.IFPHolds A
  iso_invariant := fun e => d.ifpHolds_iso e

/-- **The problem an induction defines is in PTIME.** -/
theorem toProblem_mem_PTIME [L.IsRelational] (d : StepDef L) : d.toProblem ∈ PTIME :=
  (ifpDefinable_iff_mem_PTIME _).mp
    (IFPDefinableFree.ifpDefinable ⟨d, fun _ _ _ _ => Iff.rfl⟩)

end StepDef

end DescriptiveComplexity
