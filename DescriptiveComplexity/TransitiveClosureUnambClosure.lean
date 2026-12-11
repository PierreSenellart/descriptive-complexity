/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.TransitiveClosureFlattenUnamb
public import DescriptiveComplexity.TransitiveClosureReductionClosure
public import DescriptiveComplexity.UnambLogSpace
import all DescriptiveComplexity.FixedPointStep
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.TransitiveClosureDecide
import all DescriptiveComplexity.TransitiveClosureDecideReachDet
import all DescriptiveComplexity.TransitiveClosureFlatten
import all DescriptiveComplexity.TransitiveClosureParam
import all DescriptiveComplexity.TransitiveClosureParamPull
import all DescriptiveComplexity.TransitiveClosureReduction
import all DescriptiveComplexity.TransitiveClosureReductionClosure
import all DescriptiveComplexity.TransitiveClosureReductionDet
import all DescriptiveComplexity.TransitiveClosureSentenceDecide

/-!
# UL is closed under logarithmic-space reductions

`DescriptiveComplexity.ULDefinable.of_dtcReduction`: a problem that reduces by
an FO(DTC) reduction to one defined by an unambiguous transitive closure is
itself defined by one. So `DescriptiveComplexity.UL` is closed under `≤ᵈᵗᶜ`
(`DescriptiveComplexity.mem_UL_of_dtcReduction`), the many-one
logarithmic-space reduction.

The proof follows the closure of FO(TC) under its reductions
(`DescriptiveComplexity.TCDefinable.of_tcReduction`) up to the point where the
walk is pulled back through the interpretation and each of its formulas has a
functional decider, and then parts from it. That proof ends in a decider for
the *sentence* “some source reaches some target”, which searches and counts
and keeps no trace of how many runs there were. Here the end is the flat walk
itself:

* the pulled walk gets one starting mode and one final mode
  (`DescriptiveComplexity.ParamTCSpec.withEnds`), a step out of the first
  being the source formula and a step into the second the target formula, so
  that these two formulas are decided like every other step and the walk runs
  between two *given* nodes;
* it is flattened, guessing the successor
  (`DescriptiveComplexity.ParamTCSpec.flat_unambiguous`);
* the flat walk, which has no parameters left, is read as a specification
  whose only starting node and only accepting node are the two given ones
  (`DescriptiveComplexity.CoordWalk.closeSpec`).

Each of the three keeps the accepting runs in bijection.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### One starting mode and one final mode -/

namespace ParamTCSpec

variable {L₁ : Language.{0, 0}} (s : ParamTCSpec L₁) (src tgt : s.Mode → L₁.Formula (Fin s.k))

/-- **The walk with its ends made steps**: a starting mode (`false`) whose
steps lead to the starting nodes, and a final mode (`true`) entered from the
accepting ones. -/
@[reducible]
def withEnds : ParamTCSpec L₁ where
  Mode := s.Mode ⊕ Bool
  k := s.k
  par := s.par
  step m n :=
    match m, n with
    | Sum.inl m, Sum.inl n => s.step m n
    | Sum.inr false, Sum.inl n => (src n).relabel fun i => Sum.inl (Sum.inr i)
    | Sum.inl m, Sum.inr true => (tgt m).relabel fun i => Sum.inl (Sum.inl i)
    | _, _ => ⊥

variable {s src tgt} {A : Type} [L₁.Structure A] {z : Fin s.par → A}

theorem withEnds_stepAt_inl_inl (a b : s.Node A) :
    (s.withEnds src tgt).StepAt z (Sum.inl a.1, a.2) (Sum.inl b.1, b.2) ↔ s.StepAt z a b :=
  Iff.rfl

theorem withEnds_stepAt_start (x : Fin s.k → A) (b : s.Node A) :
    (s.withEnds src tgt).StepAt z (Sum.inr false, x) (Sum.inl b.1, b.2) ↔
      (src b.1).Realize b.2 := by
  change ((src b.1).relabel fun i => Sum.inl (Sum.inr i)).Realize _ ↔ _
  rw [Formula.realize_relabel]
  rfl

theorem withEnds_stepAt_final (a : s.Node A) (y : Fin s.k → A) :
    (s.withEnds src tgt).StepAt z (Sum.inl a.1, a.2) (Sum.inr true, y) ↔
      (tgt a.1).Realize a.2 := by
  change ((tgt a.1).relabel fun i => Sum.inl (Sum.inl i)).Realize _ ↔ _
  rw [Formula.realize_relabel]
  rfl

/-- The shape of a step of the walk with ends. -/
theorem withEnds_stepAt_cases {c d : (s.withEnds src tgt).Node A}
    (h : (s.withEnds src tgt).StepAt z c d) :
    (∃ a b : s.Node A, c = (Sum.inl a.1, a.2) ∧ d = (Sum.inl b.1, b.2) ∧ s.StepAt z a b) ∨
      (∃ (x : Fin s.k → A) (b : s.Node A), c = (Sum.inr false, x) ∧ d = (Sum.inl b.1, b.2) ∧
        (src b.1).Realize b.2) ∨
      (∃ (a : s.Node A) (y : Fin s.k → A), c = (Sum.inl a.1, a.2) ∧ d = (Sum.inr true, y) ∧
        (tgt a.1).Realize a.2) := by
  obtain ⟨m, x⟩ := c
  obtain ⟨n, y⟩ := d
  rcases m with m | _ | _ <;> rcases n with n | _ | _
  · exact Or.inl ⟨(m, x), (n, y), rfl, rfl, h⟩
  · exact h.elim
  · exact Or.inr (Or.inr ⟨(m, x), y, rfl, rfl, (withEnds_stepAt_final (s := s) (m, x) y).mp h⟩)
  · exact Or.inr (Or.inl ⟨x, (n, y), rfl, rfl, (withEnds_stepAt_start (s := s) x (n, y)).mp h⟩)
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · exact h.elim

/-- From a node of the given walk, the walk with ends reaches a node the given
walk reaches, or the final mode from an accepting node it reaches. -/
theorem withEnds_reach_of_inl {u : s.Node A} {c : (s.withEnds src tgt).Node A}
    (h : (s.withEnds src tgt).ReachAt z (Sum.inl u.1, u.2) c) :
    (∃ v : s.Node A, c = (Sum.inl v.1, v.2) ∧ s.ReachAt z u v) ∨
      (∃ (v : s.Node A) (y : Fin s.k → A), c = (Sum.inr true, y) ∧ s.ReachAt z u v ∧
        (tgt v.1).Realize v.2) := by
  induction h with
  | refl => exact Or.inl ⟨u, rfl, Relation.ReflTransGen.refl⟩
  | @tail c d _ hcd ih =>
    rcases withEnds_stepAt_cases hcd with ⟨a, b, rfl, rfl, hab⟩ | ⟨x, b, rfl, -, -⟩ |
      ⟨a, y, rfl, rfl, ha⟩
    · rcases ih with ⟨v, hv, huv⟩ | ⟨v, y, hv, -⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hv
        have : a = v := Prod.ext (Sum.inl.inj h1) h2
        subst this
        exact Or.inl ⟨b, rfl, huv.tail hab⟩
      · exact absurd (congrArg Prod.fst hv) Sum.inl_ne_inr
    · rcases ih with ⟨v, hv, -⟩ | ⟨v, y, hv, -⟩
      · exact absurd (congrArg Prod.fst hv).symm Sum.inl_ne_inr
      · exact absurd (Sum.inr.inj (congrArg Prod.fst hv)) Bool.false_ne_true
    · rcases ih with ⟨v, hv, huv⟩ | ⟨v, y', hv, -⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hv
        have : a = v := Prod.ext (Sum.inl.inj h1) h2
        subst this
        exact Or.inr ⟨a, y, rfl, huv, ha⟩
      · exact absurd (congrArg Prod.fst hv) Sum.inl_ne_inr

/-- The given walk is a part of the walk with ends. -/
theorem withEnds_reach_inl {u v : s.Node A} (h : s.ReachAt z u v) :
    (s.withEnds src tgt).ReachAt z (Sum.inl u.1, u.2) (Sum.inl v.1, v.2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail hab

/-- The final mode has no step. -/
theorem withEnds_reach_final {y : Fin s.k → A} {c : (s.withEnds src tgt).Node A}
    (h : (s.withEnds src tgt).ReachAt z (Sum.inr true, y) c) : c = (Sum.inr true, y) := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨d, hd, -⟩
  · exact h.symm
  · rcases withEnds_stepAt_cases hd with ⟨a, b, ha, -⟩ | ⟨x, b, ha, -⟩ | ⟨a, y', ha, -⟩
    · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr
    · exact absurd (Sum.inr.inj (congrArg Prod.fst ha)).symm Bool.false_ne_true
    · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr

/-- From the starting mode, the walk with ends stays put or goes through a
starting node. -/
theorem withEnds_reach_of_start {x : Fin s.k → A} {c : (s.withEnds src tgt).Node A}
    (h : (s.withEnds src tgt).ReachAt z (Sum.inr false, x) c) :
    c = (Sum.inr false, x) ∨ ∃ u : s.Node A, (src u.1).Realize u.2 ∧
      (s.withEnds src tgt).ReachAt z (Sum.inl u.1, u.2) c := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨d, hd, hdc⟩
  · exact Or.inl h.symm
  · rcases withEnds_stepAt_cases hd with ⟨a, b, ha, -⟩ | ⟨x', b, -, rfl, hb⟩ | ⟨a, y', ha, -⟩
    · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr
    · exact Or.inr ⟨b, hb, hdc⟩
    · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr

/-- **Acceptance of the walk with ends**: its starting mode reaches its final
mode exactly when some starting node reaches some accepting one. -/
theorem withEnds_reach_iff (x₀ : Fin s.k → A) :
    (s.withEnds src tgt).ReachAt z (Sum.inr false, x₀) (Sum.inr true, x₀) ↔
      ∃ u v : s.Node A, (src u.1).Realize u.2 ∧ (tgt v.1).Realize v.2 ∧ s.ReachAt z u v := by
  constructor
  · intro h
    rcases withEnds_reach_of_start h with h | ⟨u, hu, hr⟩
    · exact absurd (Sum.inr.inj (congrArg Prod.fst h)).symm Bool.false_ne_true
    · rcases withEnds_reach_of_inl hr with ⟨v, hv, -⟩ | ⟨v, y, -, huv, hv⟩
      · exact absurd (congrArg Prod.fst hv).symm Sum.inl_ne_inr
      · exact ⟨u, v, hu, hv, huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    exact Relation.ReflTransGen.head ((withEnds_stepAt_start x₀ u).mpr hu)
      ((withEnds_reach_inl huv).tail ((withEnds_stepAt_final v x₀).mpr hv))

/-- **The walk with ends is unambiguous** between its starting mode and its
final mode when the given walk is, between its starting nodes and its
accepting ones. -/
theorem withEnds_unambiguous (x₀ : Fin s.k → A)
    (h : UnambiguousWalk (s.StepAt z) (fun u : s.Node A => (src u.1).Realize u.2)
      (fun v : s.Node A => (tgt v.1).Realize v.2)) :
    UnambiguousWalk ((s.withEnds src tgt).StepAt z)
      (· = ((Sum.inr false : s.Mode ⊕ Bool), x₀)) (· = ((Sum.inr true : s.Mode ⊕ Bool), x₀)) := by
  obtain ⟨hsrc, hfun, hstop⟩ := unambiguousWalk_iff.mp h
  -- a node of the given walk that the walk with ends leads to the final mode is useful
  have hto : ∀ u : s.Node A,
      (s.withEnds src tgt).ReachAt z (Sum.inl u.1, u.2) (Sum.inr true, x₀) →
      ∃ v : s.Node A, (tgt v.1).Realize v.2 ∧ s.ReachAt z u v := by
    intro u hr
    rcases withEnds_reach_of_inl hr with ⟨v, hv, -⟩ | ⟨v, y, -, huv, hv⟩
    · exact absurd (congrArg Prod.fst hv).symm Sum.inl_ne_inr
    · exact ⟨v, hv, huv⟩
  have hfrom : ∀ u : s.Node A,
      (s.withEnds src tgt).ReachAt z (Sum.inr false, x₀) (Sum.inl u.1, u.2) →
      ∃ w : s.Node A, (src w.1).Realize w.2 ∧ s.ReachAt z w u := by
    intro u hr
    rcases withEnds_reach_of_start hr with h | ⟨w, hw, hr'⟩
    · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
    · rcases withEnds_reach_of_inl hr' with ⟨v, hv, hwv⟩ | ⟨v, y, hv, -⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hv
        have : u = v := Prod.ext (Sum.inl.inj h1) h2
        subst this
        exact ⟨w, hw, hwv⟩
      · exact absurd (congrArg Prod.fst hv) Sum.inl_ne_inr
  refine unambiguousWalk_iff.mpr ⟨fun a b ha hb _ _ => ha.trans hb.symm, ?_, ?_⟩
  · rintro a b c ⟨⟨_, rfl, hsa⟩, -⟩ ⟨-, _, rfl, hbt⟩ ⟨-, _, rfl, hct⟩ hab hac
    rcases withEnds_stepAt_cases hab with ⟨a₁, b₁, rfl, rfl, h₁⟩ | ⟨x, b₁, rfl, rfl, h₁⟩ |
      ⟨a₁, y₁, rfl, rfl, h₁⟩
    · obtain ⟨w, hw, hwa⟩ := hfrom a₁ hsa
      obtain ⟨v₁, hv₁, hr₁⟩ := hto b₁ hbt
      rcases withEnds_stepAt_cases hac with ⟨a₂, b₂, ha, rfl, h₂⟩ | ⟨x, b₂, ha, -, -⟩ |
        ⟨a₂, y₂, ha, rfl, h₂⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj ha
        have : a₁ = a₂ := Prod.ext (Sum.inl.inj e1) e2
        subst this
        obtain ⟨v₂, hv₂, hr₂⟩ := hto b₂ hct
        rw [hfun a₁ b₁ b₂ ⟨⟨w, hw, hwa⟩, v₁, hv₁, Relation.ReflTransGen.head h₁ hr₁⟩
          ⟨⟨w, hw, hwa.tail h₁⟩, v₁, hv₁, hr₁⟩ ⟨⟨w, hw, hwa.tail h₂⟩, v₂, hv₂, hr₂⟩ h₁ h₂]
      · exact absurd (congrArg Prod.fst ha) Sum.inl_ne_inr
      · obtain ⟨e1, e2⟩ := Prod.mk.inj ha
        have : a₁ = a₂ := Prod.ext (Sum.inl.inj e1) e2
        subst this
        exact absurd h₁ (hstop a₁ b₁ h₂
          ⟨⟨w, hw, hwa⟩, v₁, hv₁, Relation.ReflTransGen.head h₁ hr₁⟩
          ⟨⟨w, hw, hwa.tail h₁⟩, v₁, hv₁, hr₁⟩)
    · rcases withEnds_stepAt_cases hac with ⟨a₂, b₂, ha, -⟩ | ⟨x', b₂, -, rfl, h₂⟩ |
        ⟨a₂, y₂, ha, -⟩
      · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr
      · obtain ⟨v₁, hv₁, hr₁⟩ := hto b₁ hbt
        obtain ⟨v₂, hv₂, hr₂⟩ := hto b₂ hct
        rw [hsrc b₁ b₂ h₁ h₂ ⟨⟨b₁, h₁, Relation.ReflTransGen.refl⟩, v₁, hv₁, hr₁⟩
          ⟨⟨b₂, h₂, Relation.ReflTransGen.refl⟩, v₂, hv₂, hr₂⟩]
      · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr
    · obtain ⟨w, hw, hwa⟩ := hfrom a₁ hsa
      have hb := withEnds_reach_final hbt
      rcases withEnds_stepAt_cases hac with ⟨a₂, b₂, ha, rfl, h₂⟩ | ⟨x, b₂, ha, -, -⟩ |
        ⟨a₂, y₂, ha, rfl, h₂⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj ha
        have : a₁ = a₂ := Prod.ext (Sum.inl.inj e1) e2
        subst this
        obtain ⟨v₂, hv₂, hr₂⟩ := hto b₂ hct
        exact absurd h₂ (hstop a₁ b₂ h₁
          ⟨⟨w, hw, hwa⟩, v₂, hv₂, Relation.ReflTransGen.head h₂ hr₂⟩
          ⟨⟨w, hw, hwa.tail h₂⟩, v₂, hv₂, hr₂⟩)
      · exact absurd (congrArg Prod.fst ha) Sum.inl_ne_inr
      · rw [← hb, ← withEnds_reach_final hct]
  · rintro _ b rfl - - hab
    rcases withEnds_stepAt_cases hab with ⟨a, b, ha, -⟩ | ⟨x, b, ha, -⟩ | ⟨a, y', ha, -⟩
    · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr
    · exact absurd (Sum.inr.inj (congrArg Prod.fst ha)).symm Bool.false_ne_true
    · exact absurd (congrArg Prod.fst ha).symm Sum.inl_ne_inr

end ParamTCSpec

/-! ### A walk without parameters, between two modes, as a specification -/

namespace CoordWalk

variable {L : Language.{0, 0}} (C : CoordWalk (L.sum Language.order))
  (hpar : Fin C.par → Empty) (ms mt : C.Mode)

open Classical in
/-- **A walk without parameters as a specification**, starting at the mode
`ms` and accepting at the mode `mt`, in both cases at the least tuple. -/
@[reducible]
noncomputable def closeSpec : TCSpec L where
  Mode := C.Mode
  k := Nat.card C.Coord
  step m n := (C.step m n).relabel
    (Sum.elim (Sum.map C.coordEquiv C.coordEquiv) fun i => (hpar i).elim)
  src m := if m = ms then minTupF id else ⊥
  tgt m := if m = mt then minTupF id else ⊥

variable {A : Type} [L.Structure A] [LinearOrder A]

/-- A node of the specification, read as a node of the walk. -/
noncomputable def closeDec (a : (C.closeSpec hpar ms mt).Node A) : C.Node A :=
  (a.1, a.2 ∘ C.coordEquiv)

/-- A node of the walk, read as a node of the specification. -/
noncomputable def closeEnc (c : C.Node A) : (C.closeSpec hpar ms mt).Node A :=
  (c.1, c.2 ∘ C.coordEquiv.symm)

variable {C hpar ms mt}

omit [L.Structure A] [LinearOrder A] in
theorem closeDec_closeEnc (c : C.Node A) : C.closeDec hpar ms mt (C.closeEnc hpar ms mt c) = c :=
  Prod.ext rfl (funext fun i => congrArg c.2 (C.coordEquiv.symm_apply_apply i))

omit [L.Structure A] [LinearOrder A] in
theorem closeDec_injective :
    Function.Injective (C.closeDec hpar ms mt (A := A)) := by
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.mk.inj hab
  refine Prod.ext h1 (funext fun i => ?_)
  have := congrFun h2 (C.coordEquiv.symm i)
  simpa using this

theorem closeSpec_step (z : Fin C.par → A) (a b : (C.closeSpec hpar ms mt).Node A) :
    (C.closeSpec hpar ms mt).Step a b ↔
      C.StepAt z (C.closeDec hpar ms mt a) (C.closeDec hpar ms mt b) := by
  change ((C.step a.1 b.1).relabel _).Realize (Sum.elim a.2 b.2) ↔ _
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg (Formula.Realize (M := A) (C.step a.1 b.1)) (funext fun i => ?_))
  rcases i with (i | i) | i
  · rfl
  · rfl
  · exact (hpar i).elim

theorem closeSpec_reach (z : Fin C.par → A) (a b : (C.closeSpec hpar ms mt).Node A) :
    (C.closeSpec hpar ms mt).Reach a b ↔
      C.ReachAt z (C.closeDec hpar ms mt a) (C.closeDec hpar ms mt b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hcd ih => exact ih.tail ((closeSpec_step z _ _).mp hcd)
  · intro h
    have key : ∀ c d : C.Node A, C.ReachAt z c d →
        (C.closeSpec hpar ms mt).Reach (C.closeEnc hpar ms mt c) (C.closeEnc hpar ms mt d) := by
      intro c d hcd
      induction hcd with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        refine ih.tail ((closeSpec_step z _ _).mpr ?_)
        rw [closeDec_closeEnc, closeDec_closeEnc]
        exact hxy
    have := key _ _ h
    rwa [closeDec_injective (closeDec_closeEnc (C.closeDec hpar ms mt a)),
      closeDec_injective (closeDec_closeEnc (C.closeDec hpar ms mt b))] at this

omit [L.Structure A] in
/-- A tuple of least elements, among the tuples of the specification. -/
private theorem minTup_iff {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a) (m m₀ : C.Mode)
    (x : Fin (Nat.card C.Coord) → A) :
    (∀ (p : Fin (Nat.card C.Coord)) (a : A), x p ≤ a) ∧ m = m₀ ↔
      ((m, x ∘ C.coordEquiv) : C.Node A) = (m₀, fun _ => a₀) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact Prod.ext rfl (funext fun c => le_antisymm (h _ a₀) (hbot _))
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine ⟨fun p a => ?_, h1⟩
    have := congrFun h2 (C.coordEquiv.symm p)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this]
    exact hbot a

theorem closeSpec_isSrc {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a) (a : (C.closeSpec hpar ms mt).Node A) :
    (C.closeSpec hpar ms mt).IsSrc a ↔ C.closeDec hpar ms mt a = (ms, fun _ => a₀) := by
  classical
  rw [closeDec, ← minTup_iff hbot]
  change (if a.1 = ms then minTupF id else ⊥ : (L.sum Language.order).Formula _).Realize a.2 ↔ _
  by_cases h : a.1 = ms
  · simp only [h, ↓reduceIte, realize_minTupF]
    exact ⟨fun h' => ⟨h', trivial⟩, fun h' => h'.1⟩
  · simp only [h, ↓reduceIte]
    exact ⟨fun h' => h'.elim, fun h' => h'.2.elim⟩

theorem closeSpec_isTgt {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a) (a : (C.closeSpec hpar ms mt).Node A) :
    (C.closeSpec hpar ms mt).IsTgt a ↔ C.closeDec hpar ms mt a = (mt, fun _ => a₀) := by
  classical
  rw [closeDec, ← minTup_iff hbot]
  change (if a.1 = mt then minTupF id else ⊥ : (L.sum Language.order).Formula _).Realize a.2 ↔ _
  by_cases h : a.1 = mt
  · simp only [h, ↓reduceIte, realize_minTupF]
    exact ⟨fun h' => ⟨h', trivial⟩, fun h' => h'.1⟩
  · simp only [h, ↓reduceIte]
    exact ⟨fun h' => h'.elim, fun h' => h'.2.elim⟩

/-- **The specification accepts** exactly when the walk leads from the one
node to the other. -/
theorem closeSpec_accepts {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a) (z : Fin C.par → A) :
    (C.closeSpec hpar ms mt).Accepts A ↔
      C.ReachAt z (ms, fun _ => a₀) (mt, fun _ => a₀) := by
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    rw [closeSpec_isSrc hbot] at hu
    rw [closeSpec_isTgt hbot] at hv
    rw [← hu, ← hv]
    exact (closeSpec_reach z u v).mp huv
  · intro h
    refine ⟨C.closeEnc hpar ms mt (ms, fun _ => a₀), C.closeEnc hpar ms mt (mt, fun _ => a₀),
      (closeSpec_isSrc hbot _).mpr (closeDec_closeEnc _),
      (closeSpec_isTgt hbot _).mpr (closeDec_closeEnc _), (closeSpec_reach z _ _).mpr ?_⟩
    rw [closeDec_closeEnc, closeDec_closeEnc]
    exact h

/-- **The specification is unambiguous** when the walk is, between the two
nodes. -/
theorem closeSpec_unambiguous {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a) (z : Fin C.par → A)
    (h : UnambiguousWalk (C.StepAt z) (· = ((ms, fun _ => a₀) : C.Node A))
      (· = ((mt, fun _ => a₀) : C.Node A))) :
    (C.closeSpec hpar ms mt).Unambiguous A :=
  h.of_injective (C.closeDec hpar ms mt) closeDec_injective
    (fun a b hab => (closeSpec_step z a b).mp hab)
    (fun a ha => (closeSpec_isSrc hbot a).mp ha) (fun a ha => (closeSpec_isTgt hbot a).mp ha)

end CoordWalk

/-! ### The pulled walk of an unambiguous specification -/

section Interp

variable {L L' : Language.{0, 0}} [L'.IsRelational] {Tag : Type} [Finite Tag] [LinearOrder Tag]
  {dim : ℕ} (I : TCInterpretation (L.sum Language.order) L' Tag dim) (spec : TCSpec L')
  (A : Type) [L.Structure A] [LinearOrder A]

/-- **The pullback of an unambiguous walk is unambiguous**: in-domain nodes
are the nodes of the interpreted structure, and the others take no part in a
run. -/
theorem TCInterpretation.pulled_unambiguous
    (h : letI := I.mapLinearOrder A; spec.Unambiguous (I.Map A)) :
    letI := I.expStructure A
    UnambiguousWalk ((spec.pullSpec I.ordInterp).StepAt (spec.pullPar I.ordInterp A))
      (fun a : (spec.pullSpec I.ordInterp).Node A => (spec.pullSrc I.ordInterp a.1).Realize a.2)
      (fun a : (spec.pullSpec I.ordInterp).Node A =>
        (spec.pullTgt I.ordInterp a.1).Realize a.2) := by
  classical
  let := I.expStructure A
  let := I.mapLinearOrder A
  let e := I.toRel.ordExtendSrcLEquiv LHom.sumInl (I.expStructure A)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  by_cases hne : Nonempty (spec.Node (I.Map A))
  · obtain ⟨dflt⟩ := hne
    let f : (spec.pullSpec I.ordInterp).Node A → spec.Node (I.Map A) := fun a =>
      if ha : ParamTCSpec.InDom a then ParamTCSpec.decode a ha else dflt
    have hf : ∀ (a : (spec.pullSpec I.ordInterp).Node A) (ha : ParamTCSpec.InDom a),
        f a = ParamTCSpec.decode a ha := fun a ha => by
      simp only [f, ha, ↓reduceDIte]
      rfl
    let : LinearOrder (I.toRel.MapRel A) := I.mapLinearOrder A
    refine UnambiguousWalk.of_injOn h f (fun a => ParamTCSpec.InDom a) ?_ ?_ ?_ ?_
    · intro a b ha hb hab
      rw [hf a ha, hf b hb] at hab
      rw [← spec.encode_decode I.ordInterp a ha, ← spec.encode_decode I.ordInterp b hb]
      exact congrArg _ hab
    · intro a b hab
      obtain ⟨ha, hb, hz, hs⟩ := (ParamTCSpec.stepAt_comapRel_iff a b).mp hab
      rw [Subsingleton.elim (ParamTCSpec.decodePar hz) (fun i : Fin 0 => i.elim0)] at hs
      refine ⟨hb, ?_⟩
      have h1 := (ParamTCSpec.stepAt_of_equiv e spec.toParam (fun i => i.elim0) _ _).mpr hs
      rw [spec.stepAt_toParam] at h1
      rw [hf a ha, hf b hb]
      exact h1
    · intro a hsrc
      obtain ⟨ha, hs⟩ := (spec.realize_pullSrc I.ordInterp a).mp hsrc
      refine ⟨ha, ?_⟩
      rw [hf a ha]
      exact (realize_formula_of_equiv e (spec.src a.1.1) _).mpr hs
    · intro a htgt
      obtain ⟨ha, hs⟩ := (spec.realize_pullTgt I.ordInterp a).mp htgt
      rw [hf a ha]
      exact (realize_formula_of_equiv e (spec.tgt a.1.1) _).mpr hs
  · rintro l l' ⟨-, hl, hs, -⟩ -
    obtain ⟨ha, -⟩ := (spec.realize_pullSrc I.ordInterp _).mp hs
    exact absurd ⟨ParamTCSpec.decode _ ha⟩ hne

end Interp

/-! ### The closure -/

section Closure

variable {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational] {P : DecisionProblem L}
  {Q : DecisionProblem L'}

/-- **Unambiguous FO(TC) definability is closed under FO(DTC) reductions.** -/
theorem ULDefinable.of_dtcReduction (f : P ≤ᵈᵗᶜ Q) (h : ULDefinable Q) : ULDefinable P := by
  classical
  obtain ⟨spec, hspec⟩ := h
  let := f.tagFinite
  let : LinearOrder f.Tag := finiteLinearOrder f.Tag
  set I : TCInterpretation (L.sum Language.order) L' f.Tag f.dim := ⟨f.fam.det, f.toRel⟩
  set S := (spec.pullSpec I.ordInterp).withEnds (spec.pullSrc I.ordInterp)
    (spec.pullTgt I.ordInterp)
  have hD := f.fam.decides_detReachDeciders
  have hDf := f.fam.functional_detReachDeciders
  choose Dstep hstep using fun m n => Decider.exists_of_formula₀
    (fun A _ _ => f.fam.det.reachAssign A) f.fam.detReachDeciders hD (S.step m n)
  let toEmpty : Fin S.par → Empty := fun i => (Fin.cast (Nat.zero_mul _) i).elim0
  refine ⟨(S.flat Dstep false).closeSpec toEmpty (Sum.inl (Sum.inr false))
    (Sum.inl (Sum.inr true)), ?_⟩
  intro A _ _ _ _
  let := I.mapLinearOrder A
  have : Finite (I.Map A) := I.map_finite A
  have : Nonempty (I.Map A) := f.map_nonempty A
  obtain ⟨a₀, hbot⟩ := exists_bot A
  let instE := I.expStructure A
  have hstepf : ∀ p : S.Mode × S.Mode, (Dstep p.1 p.2).Functional A :=
    fun p => (hstep p.1 p.2).2 A (fun q => hDf A q)
  have hDS : S.DecidesSteps Dstep (spec.pullPar I.ordInterp A) :=
    fun p x y => (hstep p.1 p.2).1 A _
  have henc : ∀ b : Bool, S.flatEnc Dstep false a₀ (Sum.inr b, fun _ => a₀) =
      ((Sum.inl (Sum.inr b) : S.FlatMode Dstep), fun _ => a₀) := by
    intro b
    refine Prod.ext rfl (funext fun i => ?_)
    rcases i with (i | i) | i <;> rfl
  have hacc := (CoordWalk.closeSpec_accepts (C := S.flat Dstep false) (hpar := toEmpty)
    (ms := Sum.inl (Sum.inr false)) (mt := Sum.inl (Sum.inr true)) hbot
    (spec.pullPar I.ordInterp A))
  refine ⟨?_, ?_⟩
  · refine CoordWalk.closeSpec_unambiguous hbot (spec.pullPar I.ordInterp A) ?_
    rw [← henc false, ← henc true]
    exact S.flat_unambiguous Dstep hDS hstepf hbot _ _
      (ParamTCSpec.withEnds_unambiguous _ (I.pulled_unambiguous spec A (hspec (I.Map A)).1))
  · rw [hacc, ← henc false, ← henc true, S.reachAt_flat_iff Dstep hDS hbot,
      ParamTCSpec.withEnds_reach_iff, f.correct A, (hspec (I.Map A)).2,
      I.accepts_iff_pulled spec A]
    rfl

/-- **UL is closed under FO(DTC) reductions**, the many-one logarithmic-space
reductions. -/
theorem mem_UL_of_dtcReduction (f : P ≤ᵈᵗᶜ Q) (h : Q ∈ UL) : P ∈ UL :=
  (mem_UL_iff P).mpr (ULDefinable.of_dtcReduction f ((mem_UL_iff Q).mp h))

end Closure

end DescriptiveComplexity
