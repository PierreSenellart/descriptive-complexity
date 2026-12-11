/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.HeadRelation
public import DescriptiveComplexity.Problems.Reachability

/-!
# Predicates a logarithmic-space reduction of graphs may read

A reduction that draws a graph has to give one formula per relation of the
target, the same at every instance. Writing those formulas by hand, and then
proving what each one says, costs more than the mathematics. This file avoids
both: a predicate on valuations is *definable*
(`DescriptiveComplexity.Isolation.Dfn`) when some formula says it at every
finite ordered graph with marked sources and targets, and the definable
predicates are closed under the connectives, the quantifiers over an element
or over a tuple, and finite conjunctions and disjunctions. A predicate is then
shown definable by following its own shape, and the formula is never written.

The formulas are over the ordered vocabulary of marked graphs expanded by the
reachability relations of the walk that reads a bit of a rank
(`DescriptiveComplexity.HeadProgram.bitRelP`), so besides the order and the
relations of the graph they may read `BIT`:
`DescriptiveComplexity.Isolation.Dfn.bit`.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

open FirstOrder Language Structure

/-- **An instance**: a finite, nonempty, linearly ordered graph with marked
sources and targets. Bundled so that a predicate takes one argument for it. -/
structure Env : Type 1 where
  /-- The universe. -/
  A : Type
  /-- The graph. -/
  [str : Language.stGraph.Structure A]
  /-- The order. -/
  [ord : LinearOrder A]
  [fin : Finite A]
  [ne : Nonempty A]

attribute [instance] Env.str Env.ord Env.fin Env.ne

/-- The walk the formulas read: the one that tests a bit of a rank. -/
noncomputable abbrev bfam : TCFamily (Language.stGraph.sum Language.order) :=
  (HeadProgram.bitRelP Language.stGraph).relSpec.toFamily

/-- The vocabulary of the formulas. -/
noncomputable abbrev LX : Language :=
  (Language.stGraph.sum Language.order).sum bfam.block.lang

/-- The structure the formulas are read over. -/
@[instance_reducible]
noncomputable def xStr (A : Type) [Language.stGraph.Structure A] [LinearOrder A] :
    LX.Structure A :=
  bfam.block.structure₁ (L := Language.stGraph.sum Language.order) (bfam.det.reachAssign A)

/-- **A definable predicate**: one formula says it at every instance. -/
def Dfn {α : Type} (P : ∀ e : Env, (α → e.A) → Prop) : Prop :=
  ∃ φ : LX.Formula α, ∀ (e : Env) (v : α → e.A),
    @Formula.Realize LX e.A (xStr e.A) α φ v ↔ P e v

namespace Dfn

variable {α β : Type} {P Q : ∀ e : Env, (α → e.A) → Prop}

theorem congr (h : Dfn Q) (hiff : ∀ (e : Env) (v : α → e.A), P e v ↔ Q e v) : Dfn P := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun e v => (hφ e v).trans (hiff e v).symm⟩

/-- A statement that does not depend on the instance. -/
theorem const (p : Prop) : Dfn (α := α) fun _ _ => p := by
  by_cases hp : p
  · refine ⟨⊤, fun e v => iff_of_true ?_ hp⟩
    let := xStr e.A
    exact Formula.realize_top.mpr trivial
  · exact ⟨⊥, fun e v => iff_of_false (fun h => h) hp⟩

theorem and (hP : Dfn P) (hQ : Dfn Q) : Dfn fun e v => P e v ∧ Q e v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ ⊓ ψ, fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_inf]
  exact and_congr (hφ e v) (hψ e v)

theorem or (hP : Dfn P) (hQ : Dfn Q) : Dfn fun e v => P e v ∨ Q e v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ ⊔ ψ, fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_sup]
  exact or_congr (hφ e v) (hψ e v)

theorem not (hP : Dfn P) : Dfn fun e v => ¬P e v := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨∼φ, fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_not]
  exact not_congr (hφ e v)

theorem imp (hP : Dfn P) (hQ : Dfn Q) : Dfn fun e v => P e v → Q e v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  refine ⟨φ.imp ψ, fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_imp]
  exact imp_congr (hφ e v) (hψ e v)

/-- A finite conjunction. -/
theorem fall {ι : Type} [Finite ι] {P : ι → ∀ e : Env, (α → e.A) → Prop}
    (h : ∀ i, Dfn (P i)) : Dfn fun e v => ∀ i, P i e v := by
  choose φ hφ using h
  refine ⟨Formula.iInf φ, fun e v => ?_⟩
  let := xStr e.A
  exact (BoundedFormula.realize_iInf (f := φ)).trans (forall_congr' fun i => hφ i e v)

/-- A finite disjunction. -/
theorem fex {ι : Type} [Finite ι] {P : ι → ∀ e : Env, (α → e.A) → Prop}
    (h : ∀ i, Dfn (P i)) : Dfn fun e v => ∃ i, P i e v := by
  choose φ hφ using h
  refine ⟨Formula.iSup φ, fun e v => ?_⟩
  let := xStr e.A
  exact (BoundedFormula.realize_iSup (f := φ)).trans (exists_congr fun i => hφ i e v)

/-- Some tuple. -/
theorem exT [Finite β] {Q : ∀ e : Env, (α → e.A) → (β → e.A) → Prop}
    (h : Dfn (α := α ⊕ β) fun e v => Q e (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    Dfn fun e v => ∃ w : β → e.A, Q e v w := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.iExs β, fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_iExs]
  exact exists_congr fun w => hφ e (Sum.elim v w)

/-- Every tuple. -/
theorem allT [Finite β] {Q : ∀ e : Env, (α → e.A) → (β → e.A) → Prop}
    (h : Dfn (α := α ⊕ β) fun e v => Q e (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    Dfn fun e v => ∀ w : β → e.A, Q e v w := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.iAlls β, fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_iAlls]
  exact forall_congr' fun w => hφ e (Sum.elim v w)

/-- Some element. -/
theorem ex {Q : ∀ e : Env, (α → e.A) → e.A → Prop}
    (h : Dfn (α := α ⊕ Unit) fun e v => Q e (v ∘ Sum.inl) (v (Sum.inr ()))) :
    Dfn fun e v => ∃ a : e.A, Q e v a :=
  (exT (β := Unit) (Q := fun e v w => Q e v (w ())) h).congr fun _ _ =>
    ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨w, hw⟩ => ⟨w (), hw⟩⟩

/-- Every element. -/
theorem all {Q : ∀ e : Env, (α → e.A) → e.A → Prop}
    (h : Dfn (α := α ⊕ Unit) fun e v => Q e (v ∘ Sum.inl) (v (Sum.inr ()))) :
    Dfn fun e v => ∀ a : e.A, Q e v a :=
  (allT (β := Unit) (Q := fun e v w => Q e v (w ())) h).congr fun _ _ =>
    ⟨fun h w => h (w ()), fun h a => h fun _ => a⟩

/-- The variables renamed. -/
theorem relabel {P : ∀ e : Env, (β → e.A) → Prop} (h : Dfn P) (g : β → α) :
    Dfn fun e (v : α → e.A) => P e (v ∘ g) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.relabel g, fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_relabel]
  exact hφ e (v ∘ g)

/-! ### The atoms -/

theorem eq (x y : α) : Dfn fun e (v : α → e.A) => v x = v y := by
  refine ⟨Term.equal (Term.var x) (Term.var y), fun e v => ?_⟩
  let := xStr e.A
  rw [Formula.realize_equal]
  exact Iff.rfl

/-- A formula of the ordered vocabulary of marked graphs. -/
theorem base (φ : (Language.stGraph.sum Language.order).Formula α) :
    Dfn fun e (v : α → e.A) => φ.Realize v := by
  refine ⟨LHom.sumInl.onFormula φ, fun e v => ?_⟩
  let := xStr e.A
  exact LHom.realize_onFormula _ φ

theorem le (x y : α) : Dfn fun e (v : α → e.A) => v x ≤ v y :=
  (base (leF x y)).congr fun _ _ => (realize_leF x y).symm

theorem lt (x y : α) : Dfn fun e (v : α → e.A) => v x < v y :=
  (base (ltF x y)).congr fun _ _ => (realize_ltF x y).symm

theorem edge (x y : α) : Dfn fun e (v : α → e.A) => SGEdge (v x) (v y) :=
  (base (Relations.formula₂ sgEdgeO (Term.var x) (Term.var y))).congr fun _ _ => by
    rw [Formula.realize_rel₂]
    exact Iff.rfl

theorem source (x : α) : Dfn fun e (v : α → e.A) => SGSource (v x) :=
  (base (Relations.formula₁ sgSourceO (Term.var x))).congr fun _ _ => by
    rw [Formula.realize_rel₁]
    exact Iff.rfl

theorem target (x : α) : Dfn fun e (v : α → e.A) => SGTarget (v x) :=
  (base (Relations.formula₁ sgTargetO (Term.var x))).congr fun _ _ => by
    rw [Formula.realize_rel₁]
    exact Iff.rfl

/-- **`BIT`**: the bit of the rank of `x` at the rank of `i`. -/
theorem bit (i x : α) :
    Dfn fun e (v : α → e.A) => (orank (v x)).testBit (orank (v i)) = true :=
  ⟨HeadProgram.bitF Language.stGraph i x, fun _ v => HeadProgram.realize_bitF i x v⟩

end Dfn

end Isolation

end DescriptiveComplexity
