/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Defs
public import DescriptiveComplexity.Problems.Knapsack.Defs
public import DescriptiveComplexity.Counting.TruthTableParam
public import DescriptiveComplexity.OrderWalk
public import DescriptiveComplexity.Relativized
import Mathlib.Tactic.FinCases

/-!
# The weighted voting games of the reduction from #Knapsack

`DescriptiveComplexity.ShapleyKnap.query`: from a binary-weighted instance
(the vocabulary of Knapsack) and a parameter `p`, a weighted voting game with

* the items, of doubled weights;
* the focus, of weight `1`;
* `r + 1` heavy players, `r` the rank of `p`, of a common weight `W` larger
  than twice the total weight of the items;
* the quota `2t + 1 + W`, `t` the target.

The bit positions of the game are a new lowest position, then the positions
of the instance, which doubles the weights they carry, then one position for
each element, which carry `W`. All numbers are bit patterns: nothing is added.

The universe of the query is isomorphic to a type of semantic points,
`DescriptiveComplexity.ShapleyKnap.SPt`, with the game read off directly
(`DescriptiveComplexity.ShapleyKnap.queryLEquiv`); the arithmetic and the
count are done there.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ShapleyKnap

/-! ### The semantic points -/

section Points

variable (A : Type) [Language.binWeights.Structure A] [LinearOrder A] (p : A)

/-- The points of the game: the lowest position, the copies of the positions
of the instance, one high position for each element, the items, the focus,
and the heavy players, the elements up to `p`. -/
inductive SPt : Type
  | lo
  | pos (y : {y : A // BWPosn y})
  | hi (y : A)
  | itm (x : {x : A // BWItem x})
  | foc
  | big (z : {z : A // z ≤ p})

variable {A p}

/-- The rank of the kind of a point, in the order of the game. -/
def SPt.rk : SPt A p → ℕ
  | .lo => 0
  | .pos _ => 1
  | .hi _ => 2
  | .itm _ => 3
  | .foc => 4
  | .big _ => 5

/-- The players: the items, the focus, and the heavy players. -/
def spPlayer : SPt A p → Prop
  | .itm _ => True
  | .foc => True
  | .big _ => True
  | _ => False

/-- The bit positions. -/
def spPosn : SPt A p → Prop
  | .lo => True
  | .pos _ => True
  | .hi _ => True
  | _ => False

/-- The weights: an item has the bits of its weight, shifted by the lowest
position; the focus has the lowest bit; a heavy player has every high
bit. -/
def spBit : SPt A p → SPt A p → Prop
  | .itm x, .pos y => BWBit x.val y.val
  | .foc, .lo => True
  | .big _, .hi _ => True
  | _, _ => False

/-- The quota: the lowest bit, the bits of the target, and every high bit. -/
def spQuota : SPt A p → Prop
  | .lo => True
  | .pos y => BWTgt y.val
  | .hi _ => True
  | _ => False

/-- The focus. -/
def spFocus : SPt A p → Prop
  | .foc => True
  | _ => False

/-- The order: by kind, then by the order of the instance. -/
def spLe : SPt A p → SPt A p → Prop
  | .pos y, .pos y' => BWLe y.val y'.val
  | .hi y, .hi y' => BWLe y y'
  | .itm x, .itm x' => BWLe x.val x'.val
  | .big z, .big z' => BWLe z.val z'.val
  | u, v => u.rk ≤ v.rk

variable (A p) in
/-- The game, as a structure on the semantic points. -/
@[instance_reducible]
def spStructure : Language.voting.Structure (SPt A p) where
  funMap f := isEmptyElim f
  RelMap {n} r :=
    match n, r with
    | _, .player => fun w => spPlayer (w 0)
    | _, .posn => fun w => spPosn (w 0)
    | _, .bit => fun w => spBit (w 0) (w 1)
    | _, .quota => fun w => spQuota (w 0)
    | _, .focus => fun w => spFocus (w 0)
    | _, .le => fun w => spLe (w 0) (w 1)

end Points

/-! ### The query -/

/-- The tags of the query, one for each kind of point. -/
inductive STag : Type
  | lo | pos | hi | itm | foc | big
  deriving DecidableEq

instance : Fintype STag :=
  ⟨{.lo, .pos, .hi, .itm, .foc, .big}, by intro x; cases x <;> simp⟩

/-- The rank of a tag, in the order of the game. -/
def STag.rk : STag → ℕ
  | .lo => 0
  | .pos => 1
  | .hi => 2
  | .itm => 3
  | .foc => 4
  | .big => 5

/-- The ordered vocabulary of binary-weighted instances. -/
abbrev bwOrd : Language.{0, 0} := Language.binWeights.sum Language.order

/-- The vocabulary of the queries. -/
abbrev bwQ : Language.{0, 0} := bwOrd.sum (paramLang 1)

section Formulas

variable {α : Type}

/-- `x` is an item. -/
def itemF (x : α) : bwOrd.Formula α :=
  Relations.formula₁ (Sum.inl bwItem : bwOrd.Relations 1) (Term.var x)

/-- `x` is a position. -/
def posnF (x : α) : bwOrd.Formula α :=
  Relations.formula₁ (Sum.inl bwPosn : bwOrd.Relations 1) (Term.var x)

/-- The target has a bit at `x`. -/
def tgtF (x : α) : bwOrd.Formula α :=
  Relations.formula₁ (Sum.inl bwTgt : bwOrd.Relations 1) (Term.var x)

/-- The weight of `x` has a bit at `y`. -/
def bitF (x y : α) : bwOrd.Formula α :=
  Relations.formula₂ (Sum.inl bwBit : bwOrd.Relations 2) (Term.var x) (Term.var y)

/-- `x` is below `y` in the order of the instance. -/
def bwLeF (x y : α) : bwOrd.Formula α :=
  Relations.formula₂ (Sum.inl bwLe : bwOrd.Relations 2) (Term.var x) (Term.var y)

end Formulas

/-- The domain: one point for the lowest position and for the focus, the
least element standing for it; a copy of each position, of each element,
and of each item; and the elements up to the parameter. -/
noncomputable def domF : STag → bwQ.Formula (Fin 1)
  | .lo => LHom.sumInl.onFormula (minF (L := Language.binWeights) 0)
  | .pos => LHom.sumInl.onFormula (posnF 0)
  | .hi => ⊤
  | .itm => LHom.sumInl.onFormula (itemF 0)
  | .foc => LHom.sumInl.onFormula (minF (L := Language.binWeights) 0)
  | .big => Formula.atParams (leF (L := Language.binWeights) (Sum.inl 0) (Sum.inr 0))

/-- The players. -/
def playerF : STag → bwOrd.Formula (Fin 1 × Fin 1)
  | .itm => ⊤
  | .foc => ⊤
  | .big => ⊤
  | _ => ⊥

/-- The positions. -/
def posnTF : STag → bwOrd.Formula (Fin 1 × Fin 1)
  | .lo => ⊤
  | .pos => ⊤
  | .hi => ⊤
  | _ => ⊥

/-- The bits of the weights. -/
def bitTF : STag → STag → bwOrd.Formula (Fin 2 × Fin 1)
  | .itm, .pos => bitF (0, 0) (1, 0)
  | .foc, .lo => ⊤
  | .big, .hi => ⊤
  | _, _ => ⊥

/-- The bits of the quota. -/
def quotaF : STag → bwOrd.Formula (Fin 1 × Fin 1)
  | .lo => ⊤
  | .pos => tgtF (0, 0)
  | .hi => ⊤
  | _ => ⊥

/-- The focus. -/
def focusF : STag → bwOrd.Formula (Fin 1 × Fin 1)
  | .foc => ⊤
  | _ => ⊥

/-- The order within a kind. -/
def sameLeF : STag → bwOrd.Formula (Fin 2 × Fin 1)
  | .lo => ⊤
  | .foc => ⊤
  | _ => bwLeF (0, 0) (1, 0)

/-- The order: by kind, then by the order of the instance. -/
def leTF (t t' : STag) : bwOrd.Formula (Fin 2 × Fin 1) :=
  if t.rk < t'.rk then ⊤ else if t = t' then sameLeF t else ⊥

/-- **The query at a parameter `p`**: the weighted voting game of the
reduction, with `r + 1` heavy players for `p` of rank `r`. -/
noncomputable def query : RelFOInterpretation bwQ Language.voting STag 1 where
  relFormula {n} R :=
    match n, R with
    | _, .player => fun t => LHom.sumInl.onFormula (playerF (t 0))
    | _, .posn => fun t => LHom.sumInl.onFormula (posnTF (t 0))
    | _, .bit => fun t => LHom.sumInl.onFormula (bitTF (t 0) (t 1))
    | _, .quota => fun t => LHom.sumInl.onFormula (quotaF (t 0))
    | _, .focus => fun t => LHom.sumInl.onFormula (focusF (t 0))
    | _, .le => fun t => LHom.sumInl.onFormula (leTF (t 0) (t 1))
  domFormula := domF

/-! ### What the query defines -/

section Semantics

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] (p : Fin 1 → A)

theorem realize_itemF {α : Type} (x : α) (v : α → A) : (itemF x).Realize v ↔ BWItem (v x) :=
  Formula.realize_rel₁.trans (relMap_sumInl _ _)

theorem realize_posnF {α : Type} (x : α) (v : α → A) : (posnF x).Realize v ↔ BWPosn (v x) :=
  Formula.realize_rel₁.trans (relMap_sumInl _ _)

theorem realize_tgtF {α : Type} (x : α) (v : α → A) : (tgtF x).Realize v ↔ BWTgt (v x) :=
  Formula.realize_rel₁.trans (relMap_sumInl _ _)

theorem realize_bitF {α : Type} (x y : α) (v : α → A) :
    (bitF x y).Realize v ↔ BWBit (v x) (v y) :=
  Formula.realize_rel₂.trans (relMap_sumInl _ _)

theorem realize_bwLeF {α : Type} (x y : α) (v : α → A) :
    (bwLeF x y).Realize v ↔ BWLe (v x) (v y) :=
  Formula.realize_rel₂.trans (relMap_sumInl _ _)

theorem realize_domF (t : STag) (w : Fin 1 → A) :
    letI := paramStructure p
    (domF t).Realize w ↔ match t with
      | .lo => ∀ a, w 0 ≤ a
      | .pos => BWPosn (w 0)
      | .hi => True
      | .itm => BWItem (w 0)
      | .foc => ∀ a, w 0 ≤ a
      | .big => w 0 ≤ p 0 := by
  let := paramStructure p
  cases t
  · change (LHom.sumInl.onFormula _ : bwQ.Formula _).Realize _ ↔ _
    rw [LHom.realize_onFormula, realize_minF]
  · change (LHom.sumInl.onFormula _ : bwQ.Formula _).Realize _ ↔ _
    rw [LHom.realize_onFormula, realize_posnF]
  · change (⊤ : bwQ.Formula (Fin 1)).Realize w ↔ True
    simp
  · change (LHom.sumInl.onFormula _ : bwQ.Formula _).Realize _ ↔ _
    rw [LHom.realize_onFormula, realize_itemF]
  · change (LHom.sumInl.onFormula _ : bwQ.Formula _).Realize _ ↔ _
    rw [LHom.realize_onFormula, realize_minF]
  · exact (Formula.realize_atParams p w _).trans (by simp)

end Semantics

section MinElt

variable {A : Type} [LinearOrder A] [Finite A] [Nonempty A]

/-- The least element. -/
noncomputable def minElt (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : A :=
  Classical.choose (Finite.exists_min (id : A → A))

theorem minElt_le (a : A) : minElt A ≤ a :=
  Classical.choose_spec (Finite.exists_min (id : A → A)) a

theorem eq_minElt {a : A} (h : ∀ b, a ≤ b) : a = minElt A :=
  le_antisymm (h _) (minElt_le a)

end MinElt

theorem fun_fin_one_eq {α : Type} (w : Fin 1 → α) : (fun _ => w 0) = w :=
  funext fun j => by rw [Subsingleton.elim j 0]

section Equiv

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] (p : Fin 1 → A)
  [Finite A] [Nonempty A]

/-- The point of the query a semantic point stands for. -/
noncomputable def ofSPt : SPt A (p 0) → (letI := paramStructure p; query.MapRel A)
  | .lo => ⟨(.lo, fun _ => minElt A), (realize_domF p .lo _).mpr minElt_le⟩
  | .pos y => ⟨(.pos, fun _ => y.val), (realize_domF p .pos _).mpr y.property⟩
  | .hi y => ⟨(.hi, fun _ => y), (realize_domF p .hi _).mpr trivial⟩
  | .itm x => ⟨(.itm, fun _ => x.val), (realize_domF p .itm _).mpr x.property⟩
  | .foc => ⟨(.foc, fun _ => minElt A), (realize_domF p .foc _).mpr minElt_le⟩
  | .big z => ⟨(.big, fun _ => z.val), (realize_domF p .big _).mpr z.property⟩

/-- The semantic point a point of the query stands for. -/
noncomputable def toSPt : (letI := paramStructure p; query.MapRel A) → SPt A (p 0)
  | ⟨(.lo, _), _⟩ => .lo
  | ⟨(.pos, w), h⟩ => .pos ⟨w 0, (realize_domF p .pos w).mp h⟩
  | ⟨(.hi, w), _⟩ => .hi (w 0)
  | ⟨(.itm, w), h⟩ => .itm ⟨w 0, (realize_domF p .itm w).mp h⟩
  | ⟨(.foc, _), _⟩ => .foc
  | ⟨(.big, w), h⟩ => .big ⟨w 0, (realize_domF p .big w).mp h⟩

/-- **The points of the query are the semantic points.** -/
noncomputable def queryEquiv : (letI := paramStructure p; query.MapRel A) ≃ SPt A (p 0) where
  toFun := toSPt p
  invFun := ofSPt p
  left_inv := by
    let := paramStructure p
    rintro ⟨⟨t, w⟩, h⟩
    cases t <;> refine Subtype.ext (Prod.ext rfl ?_)
    · exact funext fun j => (eq_minElt ((realize_domF p .lo w).mp h)).symm.trans
        (by rw [Subsingleton.elim j 0])
    all_goals try exact fun_fin_one_eq w
    exact funext fun j => (eq_minElt ((realize_domF p .foc w).mp h)).symm.trans
      (by rw [Subsingleton.elim j 0])
  right_inv := by
    rintro (_ | _ | _ | _ | _ | _) <;> rfl

/-- The point of the query and its tag and coordinate. -/
theorem queryEquiv_symm_val (u : SPt A (p 0)) :
    ((queryEquiv p).symm u).val = ((ofSPt p u).val) := rfl

section Rel

variable {n : ℕ}

theorem player_ofSPt (a : SPt A (p 0)) :
    letI := paramStructure p
    VTPlayer (ofSPt p a) ↔ spPlayer a := by
  let := paramStructure p
  rw [VTPlayer, RelFOInterpretation.relMap_mapRel]
  cases a <;> simp [query, playerF, ofSPt, spPlayer]

theorem posn_ofSPt (a : SPt A (p 0)) :
    letI := paramStructure p
    VTPosn (ofSPt p a) ↔ spPosn a := by
  let := paramStructure p
  rw [VTPosn, RelFOInterpretation.relMap_mapRel]
  cases a <;> simp [query, posnTF, ofSPt, spPosn]

theorem quota_ofSPt (a : SPt A (p 0)) :
    letI := paramStructure p
    VTQuota (ofSPt p a) ↔ spQuota a := by
  let := paramStructure p
  rw [VTQuota, RelFOInterpretation.relMap_mapRel]
  cases a <;> simp [query, quotaF, ofSPt, spQuota, realize_tgtF]

theorem focus_ofSPt (a : SPt A (p 0)) :
    letI := paramStructure p
    VTFocus (ofSPt p a) ↔ spFocus a := by
  let := paramStructure p
  rw [VTFocus, RelFOInterpretation.relMap_mapRel]
  cases a <;> simp [query, focusF, ofSPt, spFocus]

theorem bit_ofSPt (a b : SPt A (p 0)) :
    letI := paramStructure p
    VTBit (ofSPt p a) (ofSPt p b) ↔ spBit a b := by
  let := paramStructure p
  rw [VTBit, RelFOInterpretation.relMap_mapRel]
  cases a <;> cases b <;> simp [query, bitTF, ofSPt, spBit, realize_bitF]

theorem le_ofSPt (a b : SPt A (p 0)) :
    letI := paramStructure p
    VTLe (ofSPt p a) (ofSPt p b) ↔ spLe a b := by
  let := paramStructure p
  rw [VTLe, RelFOInterpretation.relMap_mapRel]
  cases a <;> cases b <;>
    simp [query, leTF, sameLeF, STag.rk, SPt.rk, ofSPt, spLe, realize_bwLeF]

end Rel

/-- **The query is the semantic game**, as structures over the vocabulary of
weighted voting games. -/
noncomputable def queryLEquiv :
    @Language.Equiv Language.voting (letI := paramStructure p; query.MapRel A) (SPt A (p 0))
      (letI := paramStructure p; RelFOInterpretation.mapRelStructure query A)
      (spStructure A (p 0)) := by
  let := paramStructure p
  let := spStructure A (p 0)
  refine { toEquiv := queryEquiv p, map_fun' := fun f => isEmptyElim f,
           map_rel' := fun {n} r x => ?_ }
  have hx : ∀ i, x i = ofSPt p (queryEquiv p (x i)) := fun i =>
    ((queryEquiv p).symm_apply_apply _).symm
  have e1 : ∀ x : Fin 1 → query.MapRel A, x = ![x 0] := fun x =>
    funext fun i => by fin_cases i; rfl
  have e2 : ∀ x : Fin 2 → query.MapRel A, x = ![x 0, x 1] := fun x =>
    funext fun i => by fin_cases i <;> rfl
  cases r
  · conv_rhs => rw [e1 x, hx 0]
    exact (player_ofSPt p _).symm
  · conv_rhs => rw [e1 x, hx 0]
    exact (posn_ofSPt p _).symm
  · conv_rhs => rw [e2 x, hx 0, hx 1]
    exact (bit_ofSPt p _ _).symm
  · conv_rhs => rw [e1 x, hx 0]
    exact (quota_ofSPt p _).symm
  · conv_rhs => rw [e1 x, hx 0]
    exact (focus_ofSPt p _).symm
  · conv_rhs => rw [e2 x, hx 0, hx 1]
    exact (le_ofSPt p _ _).symm

/-- The count of the query is the count of the semantic game. -/
theorem sharpShapleyShubik_query :
    letI := paramStructure p
    SharpShapleyShubik (query.MapRel A) =
      @SharpShapleyShubik.Count (SPt A (p 0)) (spStructure A (p 0)) :=
  letI := paramStructure p
  letI := spStructure A (p 0)
  SharpShapleyShubik.iso_invariant (queryLEquiv p)


end Equiv

end ShapleyKnap

end DescriptiveComplexity
