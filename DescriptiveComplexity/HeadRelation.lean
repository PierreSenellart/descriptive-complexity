/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.HeadBit
public import DescriptiveComplexity.TransitiveClosureReductionDet
import all DescriptiveComplexity.HeadAutomaton
import all DescriptiveComplexity.HeadProgram
import all DescriptiveComplexity.HeadBit
import all DescriptiveComplexity.TransitiveClosureParam
import all DescriptiveComplexity.TransitiveClosureReductionDet

/-!
# A head program as a relation a reduction may read

A logarithmic-space reduction (`DescriptiveComplexity.DTCReduction`) is an
interpretation whose formulas may read the reachability relations of a family
of deterministic walks. A deterministic head program
(`DescriptiveComplexity.HeadProgram`) is such a walk, and what it decides of
the elements its interface heads stand on is then a *formula* of the
reduction, with those elements free:

* `DescriptiveComplexity.HeadProgram.relSpec` is the walk, the deterministic
  compilation of the program read as a specification;
* `DescriptiveComplexity.HeadProgram.exitF` is the formula “started with its
  heads on these elements, the program reaches this exit”;
* `DescriptiveComplexity.HeadProgram.realize_exitF_of_decides`: for a program
  that decides a property, the formula of the `true` exit holds exactly where
  the property does.

So the arithmetic that head programs compute – `BIT`, sums, products – is
available to a reduction, one relation at a time.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace HeadProgram

variable {L : Language.{0, 0}} {K : ℕ} (F : HeadProgram L K)

/-- **The walk of a head program**: its deterministic compilation, as a
specification. -/
noncomputable abbrev relSpec : TCSpec L := (F.compile true).toSpec

/-- **The program reaches an exit**, as a formula over the vocabulary expanded
by the reachability relations of its walk: the heads start on the elements
`arg` names. -/
noncomputable def exitF {α : Type} (b : Bool) (arg : Fin K → α) :
    ((L.sum Language.order).sum F.relSpec.toFamily.block.lang).Formula α :=
  Formula.iExs (Fin K)
    (Relations.formula (varInSym (L.sum Language.order) F.relSpec.toFamily.block
        ⟨(), ((Sum.inl F.entry : F.Site), (Sum.inr b : F.Site))⟩) fun j =>
      Term.var (ParamTCSpec.pack (s := F.relSpec.toParam) (V := α ⊕ Fin K)
        (fun t => Sum.inl (arg t)) (fun t => Sum.inr t) Fin.elim0 j))

variable {A : Type} [L.Structure A] [LinearOrder A]

/-- The walk of a head program is functional, as a family. -/
theorem relSpec_functional : F.relSpec.toFamily.Functional A := by
  intro _ z a b c hb hc
  exact (F.compile true).functional_toSpec (F.isDeterministic_compile_true) a b c
    ((F.relSpec.stepAt_toParam z a b).mp hb) ((F.relSpec.stepAt_toParam z a c).mp hc)

variable {F}

/-- **The exit formula says what the program reaches**, the relation variables
holding the determinized reachability relations of its walk. -/
theorem realize_exitF (hdet : F.Deterministic A) {α : Type} (b : Bool) (arg : Fin K → α)
    (v : α → A) :
    (@Formula.Realize _ A
      (F.relSpec.toFamily.block.structure₁ (L := L.sum Language.order)
        (F.relSpec.toFamily.det.reachAssign A)) _ (F.exitF b arg) v) ↔
      ∃ y : Fin K → A, F.Reach ((Sum.inl F.entry : F.Site), fun t => v (arg t))
        ((Sum.inr b : F.Site), y) := by
  rw [TCFamily.reachAssign_det_of_functional F.relSpec_functional]
  let := F.relSpec.toFamily.block.structure₁ (L := L.sum Language.order)
    (F.relSpec.toFamily.reachAssign A)
  rw [exitF, Formula.realize_iExs]
  refine exists_congr fun y => ?_
  rw [Formula.realize_rel]
  refine Iff.trans (iff_of_eq (congrArg (F.relSpec.toFamily.reachAssign A
    ⟨(), ((Sum.inl F.entry : F.Site), (Sum.inr b : F.Site))⟩)
    (ParamTCSpec.pack_comp (s := F.relSpec.toParam) (Sum.elim v y) _ _ _))) ?_
  refine Iff.trans (TCFamily.reachAssign_pack (F := F.relSpec.toFamily)
    ⟨(), ((Sum.inl F.entry : F.Site), (Sum.inr b : F.Site))⟩ _ _ _) ?_
  refine Iff.trans (F.relSpec.reachAt_toParam _ _ _) ?_
  refine Iff.trans ((F.compile true).reach_toSpec _ _) ?_
  exact F.reach_compile true (F.step_compile_true hdet)

/-- **A program that decides a property defines it**: the formula of its
`true` exit holds exactly where the property does. -/
theorem realize_exitF_of_decides (hdet : F.Deterministic A) {m : ℕ}
    {P : (Fin K → A) → Prop} (hdec : F.Decides A m P) {α : Type} (arg : Fin K → α)
    (v : α → A) :
    (@Formula.Realize _ A
      (F.relSpec.toFamily.block.structure₁ (L := L.sum Language.order)
        (F.relSpec.toFamily.det.reachAssign A)) _ (F.exitF true arg) v) ↔
      P fun t => v (arg t) := by
  rw [realize_exitF hdet]
  constructor
  · rintro ⟨y, hy⟩
    exact (hdec.sound hy).1.mp rfl
  · intro hP
    obtain ⟨y, -, hy⟩ := hdec.complete (x := fun t => v (arg t)) (b := true)
      (y := fun t => v (arg t)) ⟨⟨fun _ => hP, fun _ => rfl⟩, fun _ _ => rfl⟩
    exact ⟨y, hy⟩

/-! ### The bit relation -/

section Bit

variable (L)

/-- **The program of the bit relation**, on ten heads: the index on head `0`,
the value on head `1`. -/
noncomputable abbrev bitRelP : HeadProgram L 10 := bitP 0 1 2 3 4 5 6 7 8 9

/-- **`BIT`, as a formula of a reduction**: the bit of the rank of `x` at the
index the rank of `i` is set. -/
noncomputable def bitF {α : Type} (i x : α) :
    ((L.sum Language.order).sum (bitRelP L).relSpec.toFamily.block.lang).Formula α :=
  (bitRelP L).exitF true fun t => if t = 1 then x else i

variable {L}

theorem realize_bitF [Finite A] {α : Type} (i x : α) (v : α → A) :
    (@Formula.Realize _ A
      ((bitRelP L).relSpec.toFamily.block.structure₁ (L := L.sum Language.order)
        ((bitRelP L).relSpec.toFamily.det.reachAssign A)) _ (bitF L i x) v) ↔
      (orank (v x)).testBit (orank (v i)) = true := by
  have hh : BitHeads (K := 10) 0 1 2 3 4 5 6 7 8 9 2 2 7 :=
    ⟨by decide, by decide, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact realize_exitF_of_decides (deterministic_bitP 0 1 2 3 4 5 6 7 8 9)
    (decides_bitP hh (by decide)) _ v

end Bit

end HeadProgram

end DescriptiveComplexity
