/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Syntax
public import DescriptiveComplexity.Problems.Hilbert10.Defs
public import DescriptiveComplexity.Problems.Hilbert10.Coding
public import Mathlib.Basic.Finite.Sigma

/-!
# The halting problem reduces to Hilbert's tenth problem

**`DescriptiveComplexity.wfCodehalt_fo_reduction_hilbert10`**: an order-free
first-order reduction `WFCODEHALT ≤ᶠᵒ HILBERT10`, of dimension one.

The instance is a syntax tree, and the system drawn has, for every node `x`,

* the three unknowns of `DescriptiveComplexity.Hilbert10.Port`: one for the number of
  the code the node draws, and a copy of that of each child;
* an unknown that the equation `z + z = z` makes `0`, through which the
  copies are linked: `a1 x + z x = e a` for the first child `a` of `x`;
* the auxiliary unknowns of every kind of system
  (`DescriptiveComplexity.Hilbert10.GW`), and the equations of the kinds whose guard
  holds at the node (`DescriptiveComplexity.Hilbert10.Guard`).

Every equation except a link is between unknowns of one node, so a defining
formula says “the three arguments are the same node, and the guard of a kind
containing this equation holds there”. Which kinds contain an equation is a
question about the *tags* alone, and the systems are fixed
(`DescriptiveComplexity.Hilbert10.gcs`), so the answer is a constant the formula
branches on.

The auxiliary unknowns of a kind whose guard fails at a node occur in no
equation, as do the copies at a node without children: unconstrained unknowns
are harmless, which is why the reduction needs no order to name canonical
ones. Correctness is `DescriptiveComplexity.Hilbert10.wfCodehalt_iff_exists_coded`, once
a solution of the drawn system has been read as the three numbers per node of
`DescriptiveComplexity.Hilbert10.Coded` (`DescriptiveComplexity.Hilbert10.hilbert10_map_iff`).
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Hilbert10

open FirstOrder

open Language Structure

/-! ### The guards, as formulas -/

section GuardFormulas

variable {α : Type}

/-- A node that cannot draw a code, as a formula. -/
noncomputable def badNodeF (x : α) : Language.code.Formula α :=
  fo%[x] (⋀ t : CodeTag, ¬ (codeMarkSym t)(x)) ∨
    (⋁ t : {t : CodeTag // Needs1 t}, (codeMarkSym t.val)(x) ∧ ¬ ∃ a, cArg1(x, a)) ∨
    (⋁ t : {t : CodeTag // Needs2 t}, (codeMarkSym t.val)(x) ∧ ¬ ∃ b, cArg2(x, b))

/-- The guard of a kind of system, as a formula. -/
noncomputable def guardF : HGadget → α → Language.code.Formula α
  | .mark t, x => (codeMarkSym t).formula₁ (Term.var x)
  | .zero, x => badNodeF x
  | .root, x => cRoot.formula₁ (Term.var x)
  | .bad, _ => ∼codeGoodF

/-- A formula under a condition on the tags. -/
noncomputable def guardIf (c : Prop) [Decidable c] (φ : Language.code.Formula α) :
    Language.code.Formula α :=
  if c then φ else ⊥

variable {A : Type} [Language.code.Structure A]

theorem realize_guardIf (c : Prop) [Decidable c] (φ : Language.code.Formula α) (v : α → A) :
    (guardIf c φ).Realize v ↔ c ∧ φ.Realize v := by
  unfold guardIf
  split_ifs with h
  · exact (and_iff_right h).symm
  · exact ⟨fun hf => hf.elim, fun hf => h hf.1⟩

theorem realize_badNodeF (x : α) (v : α → A) : (badNodeF x).Realize v ↔ BadNode (v x) := by
  simp only [badNodeF, BadNode, Formula.realize_sup, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iSup, Formula.realize_not, Formula.realize_iExs, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, mark_iff_relMap_codeMarkSym]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · constructor
    · rintro ⟨t, ht, hna⟩
      exact ⟨t.val, t.property, ht, fun ⟨a, ha⟩ => hna ⟨fun _ => a, ha⟩⟩
    · rintro ⟨t, hn, ht, hna⟩
      exact ⟨⟨t, hn⟩, ht, fun ⟨a, ha⟩ => hna ⟨a 0, ha⟩⟩
  · constructor
    · rintro ⟨t, ht, hnb⟩
      exact ⟨t.val, t.property, ht, fun ⟨b, hb⟩ => hnb ⟨fun _ => b, hb⟩⟩
    · rintro ⟨t, hn, ht, hnb⟩
      exact ⟨⟨t, hn⟩, ht, fun ⟨b, hb⟩ => hnb ⟨b 0, hb⟩⟩

theorem realize_guardF (g : HGadget) (x : α) (v : α → A) :
    (guardF g x).Realize v ↔ Guard g (v x) := by
  cases g with
  | mark t =>
    simp only [guardF, Guard, Formula.realize_rel₁, Term.realize_var, mark_iff_relMap_codeMarkSym]
  | zero => exact realize_badNodeF x v
  | root => simp only [guardF, Guard, CRoot, Formula.realize_rel₁, Term.realize_var]
  | bad => simp only [guardF, Guard, Formula.realize_not, realize_codeGoodF]

end GuardFormulas

/-! ### The interpretation -/

/-- The unknowns drawn at each node: the three ports, the zero, and the
auxiliary unknowns of every kind of system. -/
abbrev HTag : Type := Port ⊕ Unit ⊕ (Σ g : HGadget, GW g)

/-- The tag of the zero. -/
abbrev zTag : HTag := Sum.inr (Sum.inl ())

/-- The tag of a port. -/
abbrev portTag (p : Port) : HTag := Sum.inl p

/-- The tags of the unknowns of the system of a kind. -/
def gtag (g : HGadget) : Port ⊕ GW g → HTag :=
  Sum.elim Sum.inl fun w => Sum.inr (Sum.inr ⟨g, w⟩)

/-- The equations of the system of a kind, between tags. -/
noncomputable def gcon (g : HGadget) : Set (DCon HTag) := DCon.map (gtag g) '' gcs g

section Formulas

open Classical in
/-- The defining formula of the equations `x = 1`. -/
noncomputable def oneEqF (τ : Fin 1 → HTag) : Language.code.Formula (Fin 1 × Fin 1) :=
  fo%⟨u⟩ ⋁ g : HGadget, (guardIf (DCon.one (τ 0) ∈ gcon g))⦃(guardF g)⟨u⟩⦄

open Classical in
/-- The defining formula of the equations `x + y = z`: an equation of a system
drawn at one node, the equation of the zero, or a link to a child. -/
noncomputable def addEqF (τ : Fin 3 → HTag) : Language.code.Formula (Fin 3 × Fin 1) :=
  fo%⟨u, v, w⟩
    (u ≐ v ∧ v ≐ w ∧ ⋁ g : HGadget,
      (guardIf (DCon.add (τ 0) (τ 1) (τ 2) ∈ gcon g))⦃(guardF g)⟨u⟩⦄) ∨
    (guardIf (τ 0 = zTag ∧ τ 1 = zTag ∧ τ 2 = zTag))⦃u ≐ v ∧ v ≐ w⦄ ∨
    (guardIf (τ 0 = portTag .a1 ∧ τ 1 = zTag ∧ τ 2 = portTag .e))⦃u ≐ v ∧ cArg1(u, w)⦄ ∨
    (guardIf (τ 0 = portTag .a2 ∧ τ 1 = zTag ∧ τ 2 = portTag .e))⦃u ≐ v ∧ cArg2(u, w)⦄

open Classical in
/-- The defining formula of the equations `x * y = z`. -/
noncomputable def mulEqF (τ : Fin 3 → HTag) : Language.code.Formula (Fin 3 × Fin 1) :=
  fo%⟨u, v, w⟩
    u ≐ v ∧ v ≐ w ∧ ⋁ g : HGadget,
      (guardIf (DCon.mul (τ 0) (τ 1) (τ 2) ∈ gcon g))⦃(guardF g)⟨u⟩⦄

variable {A : Type} [Language.code.Structure A]

theorem realize_oneEqF (τ : Fin 1 → HTag) (v : Fin 1 × Fin 1 → A) :
    (oneEqF τ).Realize v ↔ ∃ g, DCon.one (τ 0) ∈ gcon g ∧ Guard g (v (0, 0)) := by
  simp only [oneEqF, Formula.realize_iSup, realize_guardIf, realize_guardF]

theorem realize_addEqF (τ : Fin 3 → HTag) (v : Fin 3 × Fin 1 → A) :
    (addEqF τ).Realize v ↔
      (v (0, 0) = v (1, 0) ∧ v (1, 0) = v (2, 0) ∧
        ∃ g, DCon.add (τ 0) (τ 1) (τ 2) ∈ gcon g ∧ Guard g (v (0, 0))) ∨
      ((τ 0 = zTag ∧ τ 1 = zTag ∧ τ 2 = zTag) ∧ v (0, 0) = v (1, 0) ∧ v (1, 0) = v (2, 0)) ∨
      ((τ 0 = portTag .a1 ∧ τ 1 = zTag ∧ τ 2 = portTag .e) ∧
        v (0, 0) = v (1, 0) ∧ CArg1 (v (0, 0)) (v (2, 0))) ∨
      ((τ 0 = portTag .a2 ∧ τ 1 = zTag ∧ τ 2 = portTag .e) ∧
        v (0, 0) = v (1, 0) ∧ CArg2 (v (0, 0)) (v (2, 0))) := by
  simp only [addEqF, CArg1, CArg2, Formula.realize_sup, Formula.realize_inf, Formula.realize_iSup,
    Formula.realize_equal, Formula.realize_rel₂, Term.realize_var, realize_guardIf,
    realize_guardF]

theorem realize_mulEqF (τ : Fin 3 → HTag) (v : Fin 3 × Fin 1 → A) :
    (mulEqF τ).Realize v ↔
      v (0, 0) = v (1, 0) ∧ v (1, 0) = v (2, 0) ∧
        ∃ g, DCon.mul (τ 0) (τ 1) (τ 2) ∈ gcon g ∧ Guard g (v (0, 0)) := by
  simp only [mulEqF, Formula.realize_inf, Formula.realize_iSup, Formula.realize_equal,
    Term.realize_var, realize_guardIf, realize_guardF]

end Formulas

/-- **The system of a syntax tree.** -/
noncomputable def hilbertInterp : FOInterpretation Language.code Language.dioph HTag 1 where
  relFormula {n} R :=
    match n, R with
    | _, .one => oneEqF
    | _, .add => addEqF
    | _, .mul => mulEqF

section Points

variable {A : Type} [Language.code.Structure A]

/-- The unknown of tag `τ` at the node `x`. -/
def hpt (τ : HTag) (x : A) : hilbertInterp.Map A := (τ, fun _ => x)

omit [Language.code.Structure A] in
theorem exists_hpt (q : hilbertInterp.Map A) : ∃ τ x, q = hpt τ x := by
  obtain ⟨τ, w⟩ := q
  refine ⟨τ, w 0, Prod.ext rfl (funext fun i => ?_)⟩
  rw [Fin.fin_one_eq_zero i]
  rfl

theorem dOne_hpt (τ : HTag) (x : A) :
    DOne (hpt τ x) ↔ ∃ g, DCon.one τ ∈ gcon g ∧ Guard g x := by
  unfold DOne
  rw [FOInterpretation.relMap_map]
  rw [show hilbertInterp.relFormula dOne = oneEqF from rfl]
  exact realize_oneEqF (A := A) _ _

theorem dAdd_hpt (τ₁ τ₂ τ₃ : HTag) (x₁ x₂ x₃ : A) :
    DAdd (hpt τ₁ x₁) (hpt τ₂ x₂) (hpt τ₃ x₃) ↔
      (x₁ = x₂ ∧ x₂ = x₃ ∧ ∃ g, DCon.add τ₁ τ₂ τ₃ ∈ gcon g ∧ Guard g x₁) ∨
      ((τ₁ = zTag ∧ τ₂ = zTag ∧ τ₃ = zTag) ∧ x₁ = x₂ ∧ x₂ = x₃) ∨
      ((τ₁ = portTag .a1 ∧ τ₂ = zTag ∧ τ₃ = portTag .e) ∧ x₁ = x₂ ∧ CArg1 x₁ x₃) ∨
      ((τ₁ = portTag .a2 ∧ τ₂ = zTag ∧ τ₃ = portTag .e) ∧ x₁ = x₂ ∧ CArg2 x₁ x₃) := by
  unfold DAdd
  rw [FOInterpretation.relMap_map]
  rw [show hilbertInterp.relFormula dAdd = addEqF from rfl]
  exact realize_addEqF (A := A) _ _

theorem dMul_hpt (τ₁ τ₂ τ₃ : HTag) (x₁ x₂ x₃ : A) :
    DMul (hpt τ₁ x₁) (hpt τ₂ x₂) (hpt τ₃ x₃) ↔
      x₁ = x₂ ∧ x₂ = x₃ ∧ ∃ g, DCon.mul τ₁ τ₂ τ₃ ∈ gcon g ∧ Guard g x₁ := by
  unfold DMul
  rw [FOInterpretation.relMap_map]
  rw [show hilbertInterp.relFormula dMul = mulEqF from rfl]
  exact realize_mulEqF (A := A) _ _

end Points

/-! ### Solutions of the drawn system -/

section Transfer

variable {A : Type} [Language.code.Structure A]

/-- A solution of the systems of the nodes, as an assignment of the unknowns
drawn: the three numbers of a node at its ports, `0` at its zero, and the
values `W` of the auxiliary unknowns. -/
def solOf (E I1 I2 : A → ℕ) (W : ∀ g : HGadget, A → GW g → ℕ) : HTag → A → ℕ
  | .inl .e, x => E x
  | .inl .a1, x => I1 x
  | .inl .a2, x => I2 x
  | .inr (.inl _), _ => 0
  | .inr (.inr ⟨g, w⟩), x => W g x w

/-- An assignment of the unknowns of one node solves the system of a kind
exactly when it satisfies its equations between tags. -/
theorem sysSat_gcon (g : HGadget) (N : HTag → ℕ) :
    SysSat (gcon g) N ↔ SysSat (gcs g) (N ∘ gtag g) :=
  sysSat_image _ _ _

/-- **From a solution of the drawn system to numbers at the nodes.** -/
theorem coded_of_isSolution {ν : hilbertInterp.Map A → ℕ} (h : IsSolution ν) :
    Coded (fun x => ν (hpt (portTag .e) x)) (fun x => ν (hpt (portTag .a1) x))
      (fun x => ν (hpt (portTag .a2) x)) := by
  have hz : ∀ x : A, ν (hpt zTag x) = 0 := fun x => by
    have := h.add _ _ _ ((dAdd_hpt zTag zTag zTag x x x).mpr
      (Or.inr (Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩)))
    omega
  refine ⟨fun g x hg => ?_, fun x a ha => ?_, fun x b hb => ?_⟩
  · have hs : SysSat (gcon g) fun τ => ν (hpt τ x) := by
      intro d hd
      cases d with
      | one a => exact h.one _ ((dOne_hpt a x).mpr ⟨g, hd, hg⟩)
      | add a b c =>
        exact h.add _ _ _ ((dAdd_hpt a b c x x x).mpr (Or.inl ⟨rfl, rfl, g, hd, hg⟩))
      | mul a b c => exact h.mul _ _ _ ((dMul_hpt a b c x x x).mpr ⟨rfl, rfl, g, hd, hg⟩)
    have hmem : (fun p : Port => ν (hpt (portTag p) x)) ∈ gadgetSet g := by
      refine (gcs_spec g _).mpr ⟨fun w => ν (hpt (Sum.inr (Sum.inr ⟨g, w⟩)) x), ?_⟩
      have e : (fun τ => ν (hpt τ x)) ∘ gtag g =
          Sum.elim (fun p : Port => ν (hpt (portTag p) x))
            fun w => ν (hpt (Sum.inr (Sum.inr ⟨g, w⟩)) x) := by
        funext t
        cases t <;> rfl
      exact e ▸ (sysSat_gcon g _).mp hs
    exact hmem
  · have := h.add _ _ _ ((dAdd_hpt (portTag .a1) zTag (portTag .e) x x a).mpr
      (Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl, ha⟩))))
    have hz := hz x
    change ν (hpt (portTag .a1) x) = ν (hpt (portTag .e) a)
    omega
  · have := h.add _ _ _ ((dAdd_hpt (portTag .a2) zTag (portTag .e) x x b).mpr
      (Or.inr (Or.inr (Or.inr ⟨⟨rfl, rfl, rfl⟩, rfl, hb⟩))))
    have hz := hz x
    change ν (hpt (portTag .a2) x) = ν (hpt (portTag .e) b)
    omega

/-- **From numbers at the nodes to a solution of the drawn system.** -/
theorem exists_isSolution {E I1 I2 : A → ℕ} (h : Coded E I1 I2) :
    ∃ ν : hilbertInterp.Map A → ℕ, IsSolution ν := by
  have hex : ∀ (g : HGadget) (x : A), ∃ w : GW g → ℕ, Guard g x →
      SysSat (gcs g) (Sum.elim (fun p : Port => solOf E I1 I2 (fun _ _ _ => 0) (.inl p) x) w) := by
    intro g x
    by_cases hg : Guard g x
    · have hmem : (fun p : Port => solOf E I1 I2 (fun _ _ _ => 0) (.inl p) x) ∈ gadgetSet g :=
        h.gad g x hg
      obtain ⟨w, hw⟩ := (gcs_spec g _).mp hmem
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun hg' => absurd hg' hg⟩
  choose W hW using hex
  have hsys : ∀ (g : HGadget) (x : A), Guard g x →
      SysSat (gcon g) fun τ => solOf E I1 I2 W τ x := by
    intro g x hg
    refine (sysSat_gcon g _).mpr ?_
    have e : (fun τ => solOf E I1 I2 W τ x) ∘ gtag g =
        Sum.elim (fun p : Port => solOf E I1 I2 (fun _ _ _ => 0) (.inl p) x) (W g x) := by
      funext t
      rcases t with p | w
      · cases p <;> rfl
      · rfl
    exact e ▸ hW g x hg
  refine ⟨fun q => solOf E I1 I2 W q.1 (q.2 0), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨τ, x, rfl⟩ := exists_hpt a
    obtain ⟨g, hd, hg⟩ := (dOne_hpt τ x).mp ha
    exact hsys g x hg _ hd
  · intro a b c habc
    obtain ⟨τ₁, x₁, rfl⟩ := exists_hpt a
    obtain ⟨τ₂, x₂, rfl⟩ := exists_hpt b
    obtain ⟨τ₃, x₃, rfl⟩ := exists_hpt c
    rcases (dAdd_hpt τ₁ τ₂ τ₃ x₁ x₂ x₃).mp habc with
      ⟨rfl, rfl, g, hd, hg⟩ | ⟨⟨rfl, rfl, rfl⟩, -, -⟩ | ⟨⟨rfl, rfl, rfl⟩, rfl, ha⟩ |
      ⟨⟨rfl, rfl, rfl⟩, rfl, hb⟩
    · exact hsys g _ hg _ hd
    · rfl
    · exact h.link1 _ _ ha
    · exact h.link2 _ _ hb
  · intro a b c habc
    obtain ⟨τ₁, x₁, rfl⟩ := exists_hpt a
    obtain ⟨τ₂, x₂, rfl⟩ := exists_hpt b
    obtain ⟨τ₃, x₃, rfl⟩ := exists_hpt c
    obtain ⟨rfl, rfl, g, hd, hg⟩ := (dMul_hpt τ₁ τ₂ τ₃ x₁ x₂ x₃).mp habc
    exact hsys g _ hg _ hd

/-- **The drawn system has a solution exactly when the nodes can be
numbered.** -/
theorem hilbert10_map_iff :
    HILBERT10 (hilbertInterp.Map A) ↔ ∃ E I1 I2 : A → ℕ, Coded E I1 I2 :=
  ⟨fun ⟨_, h⟩ => ⟨_, _, _, coded_of_isSolution h⟩, fun ⟨_, _, _, h⟩ => exists_isSolution h⟩

end Transfer

instance : Finite HTag := inferInstance

end Hilbert10

/-! ### The reduction -/

open Hilbert10

/-- **WFCODEHALT reduces to HILBERT10**, by a first-order reduction that uses
no order: the instance is a syntax tree, and the system drawn says of every
node that its unknown numbers the code the node draws, and of the root that
this code halts. -/
noncomputable def wfCodehalt_fo_reduction_hilbert10 : WFCODEHALT ≤ᶠᵒ HILBERT10 where
  Tag := HTag
  dim := 1
  toInterpretation := hilbertInterp
  correct := fun A _ _ _ => by
    rw [wfCodehalt_iff_exists_coded, hilbert10_map_iff]

end DescriptiveComplexity
