/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.SatUnsat.Hardness
public import DescriptiveComplexity.Problems.ThreeSat.FromSat
public import DescriptiveComplexity.Problems.ThreeSat.ToSat
import all DescriptiveComplexity.Problems.ThreeSat.Defs
import all DescriptiveComplexity.Problems.ThreeSat.ToSat

/-!
# 3SAT-3UNSAT, SAT-UNSAT for formulas in 3-CNF

**3SAT-3UNSAT**: given two CNF formulas in which every clause has at most three literals, is the
first one satisfiable *and* the second one not? It is the form of SAT-UNSAT
([Papadimitriou & Yannakakis 1984][papadimitriou1984complexity]) to reduce from when a gadget has
a fixed number of places for the literals of a clause. As for 3SAT, the width bound is part of the
yes-instances: both formulas have to satisfy it.

Both formulas of a pair live on the same universe, so that each of them is an instance of SAT
there (`DescriptiveComplexity.SatPairSide`). The two reductions are then those between SAT and
3SAT, with no pairing to do:

* **DP-hardness** (`DescriptiveComplexity.satUnsat_ordered_fo_reduction_threeSatUnsat`): the
  clause-splitting interpretation `DescriptiveComplexity.SatToThreeSat.satToThreeSat` is applied to
  both formulas at once;
* **membership in DP** (`DescriptiveComplexity.threeSatUnsat_fo_reduction_satUnsat`): the pair is
  copied, except that the first formula is replaced by empty clauses when one of the two formulas
  has a clause with four literals.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure SatOcc

/-! ### The two formulas of a pair -/

/-- The symbols of one formula of a pair, the first one for `true`. -/
def satPairSym : Bool → ∀ n : ℕ, Language.sat.Relations n → Language.satPair.Relations n
  | true => satPairL
  | false => satPairR

/-- One formula of a pair, the first one for `true`, as an instance of SAT on the same universe. -/
def SatPairSide (_ : Bool) (A : Type) : Type := A

section Side

variable (b : Bool) (A : Type)

instance [Language.satPair.Structure A] : Language.sat.Structure (SatPairSide b A) where
  funMap f := isEmptyElim f
  RelMap R x := RelMap (M := A) (satPairSym b _ R) x

instance [LinearOrder A] : LinearOrder (SatPairSide b A) := inferInstanceAs (LinearOrder A)

instance [Finite A] : Finite (SatPairSide b A) := inferInstanceAs (Finite A)

instance [Nonempty A] : Nonempty (SatPairSide b A) := inferInstanceAs (Nonempty A)

end Side

/-- An isomorphism of pairs is an isomorphism of each of their formulas. -/
def satPairSideEquiv {A B : Type} [Language.satPair.Structure A] [Language.satPair.Structure B]
    (b : Bool) (e : A ≃[Language.satPair] B) :
    SatPairSide b A ≃[Language.sat] SatPairSide b B where
  toEquiv := e.toEquiv
  map_fun' f := isEmptyElim f
  map_rel' R x := e.map_rel' (satPairSym b _ R) x

/-- Being a yes-instance of 3SAT-3UNSAT is isomorphism-invariant. -/
theorem threeSatUnsat_iso {A B : Type} [Language.satPair.Structure A]
    [Language.satPair.Structure B] (e : A ≃[Language.satPair] B) :
    ((∀ b, WidthAtMostThree (SatPairSide b A)) ∧ Satisfiable (SatPairSide true A) ∧
        ¬Satisfiable (SatPairSide false A)) ↔
      (∀ b, WidthAtMostThree (SatPairSide b B)) ∧ Satisfiable (SatPairSide true B) ∧
        ¬Satisfiable (SatPairSide false B) :=
  and_congr (forall_congr' fun b => widthAtMostThree_iso (satPairSideEquiv b e))
    (and_congr (satisfiable_iso (satPairSideEquiv true e))
      (not_congr (satisfiable_iso (satPairSideEquiv false e))))

/-- **3SAT-3UNSAT**: every clause of the two formulas of the pair has at most three literal
occurrences, the first formula is satisfiable, and the second one is not. -/
def ThreeSATUNSAT : DecisionProblem Language.satPair where
  Holds A _ := (∀ b, WidthAtMostThree (SatPairSide b A)) ∧ Satisfiable (SatPairSide true A) ∧
    ¬Satisfiable (SatPairSide false A)
  iso_invariant e := threeSatUnsat_iso e

/-! ### Hardness: splitting the clauses of both formulas -/

/-- Reading one formula of a pair, as a map of ordered vocabularies. -/
def satPairSideHom (b : Bool) : satOrd →ᴸ Language.satPair.sum Language.order where
  onFunction := fun {_} f => isEmptyElim f
  onRelation := fun {n} R => Sum.map (satPairSym b n) id R

theorem realize_satPairSideHom {b : Bool} {A α : Type} [Language.satPair.Structure A]
    [LinearOrder A] (φ : satOrd.Formula α) (v : α → A) :
    ((satPairSideHom b).onFormula φ).Realize v ↔ φ.Realize (M := SatPairSide b A) v := by
  let _ : satOrd.Structure A := inferInstanceAs (satOrd.Structure (SatPairSide b A))
  have : (satPairSideHom b).IsExpansionOn A :=
    ⟨fun f => isEmptyElim f, fun R x => by cases R <;> rfl⟩
  exact LHom.realize_onFormula (M := A) (satPairSideHom b) φ

/-- The clauses of both formulas of a pair, split into clauses with at most three literals. -/
noncomputable def satPairSplit :
    FOInterpretation (Language.satPair.sum Language.order) Language.satPair
      SatToThreeSat.SplitTag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .isClause₁ => fun t => (satPairSideHom true).onFormula
        (SatToThreeSat.satToThreeSat.relFormula satIsClause t)
    | _, .posIn₁ => fun t => (satPairSideHom true).onFormula
        (SatToThreeSat.satToThreeSat.relFormula satPosIn t)
    | _, .negIn₁ => fun t => (satPairSideHom true).onFormula
        (SatToThreeSat.satToThreeSat.relFormula satNegIn t)
    | _, .isClause₂ => fun t => (satPairSideHom false).onFormula
        (SatToThreeSat.satToThreeSat.relFormula satIsClause t)
    | _, .posIn₂ => fun t => (satPairSideHom false).onFormula
        (SatToThreeSat.satToThreeSat.relFormula satPosIn t)
    | _, .negIn₂ => fun t => (satPairSideHom false).onFormula
        (SatToThreeSat.satToThreeSat.relFormula satNegIn t)

section Split

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A]

private theorem relMap_satPairSplit (b : Bool) {n : ℕ} (R : Language.sat.Relations n)
    (x : Fin n → SatToThreeSat.SplitTag × (Fin 2 → A)) :
    RelMap (M := SatPairSide b (satPairSplit.Map A)) R x ↔
      RelMap (M := SatToThreeSat.satToThreeSat.Map (SatPairSide b A)) R x := by
  cases b <;> cases R <;> exact realize_satPairSideHom _ _

variable (A) in
/-- One formula of the split pair, on the raw universe. -/
private noncomputable abbrev sideOfSplit (b : Bool) :
    Language.sat.Structure (SatToThreeSat.SplitTag × (Fin 2 → A)) :=
  (inferInstance : Language.sat.Structure (SatPairSide b (satPairSplit.Map A)))

variable (A) in
/-- One formula of the pair, split on its own, on the raw universe. -/
private noncomputable abbrev splitOfSide (b : Bool) :
    Language.sat.Structure (SatToThreeSat.SplitTag × (Fin 2 → A)) :=
  (inferInstance : Language.sat.Structure (SatToThreeSat.satToThreeSat.Map (SatPairSide b A)))

private theorem sideOfSplit_eq (b : Bool) : sideOfSplit A b = splitOfSide A b := by
  refine Structure.ext (funext fun n => funext fun f => isEmptyElim f) ?_
  exact funext fun n => funext fun R => funext fun x => propext (relMap_satPairSplit b R x)

/-- Splitting bounds the width of both formulas, and preserves their satisfiability. -/
theorem satPairSplit_side [Finite A] (b : Bool) :
    WidthAtMostThree (SatPairSide b (satPairSplit.Map A)) ∧
      (Satisfiable (SatPairSide b (satPairSplit.Map A)) ↔ Satisfiable (SatPairSide b A)) := by
  have h1 : @WidthAtMostThree (SatToThreeSat.SplitTag × (Fin 2 → A)) (splitOfSide A b) :=
    SatToThreeSat.widthAtMostThree_map (A := SatPairSide b A)
  have h2 : Satisfiable (SatPairSide b A) ↔
      @Satisfiable (SatToThreeSat.SplitTag × (Fin 2 → A)) (splitOfSide A b) :=
    SatToThreeSat.satisfiable_iff_map (A := SatPairSide b A)
  rw [← sideOfSplit_eq] at h1 h2
  exact ⟨h1, h2.symm⟩

end Split

/-- **SAT-UNSAT reduces to 3SAT-3UNSAT** on ordered structures. -/
noncomputable def satUnsat_ordered_fo_reduction_threeSatUnsat :
    SATUNSAT ≤ᶠᵒ[≤] ThreeSATUNSAT where
  Tag := SatToThreeSat.SplitTag
  dim := 2
  toInterpretation := satPairSplit
  correct A _ _ _ _ := by
    have h : SATUNSAT A ↔ Satisfiable (SatPairSide true A) ∧ ¬Satisfiable (SatPairSide false A) :=
      Iff.rfl
    rw [h, ← (satPairSplit_side true).2, ← (satPairSplit_side false).2]
    exact (and_iff_right fun b => (satPairSplit_side b).1).symm

/-- **3SAT-3UNSAT is DP-hard.** -/
theorem threeSatUnsat_DP_hard : DP.Hard ThreeSATUNSAT :=
  DP.hard_of_orderedReduction satUnsat_ordered_fo_reduction_threeSatUnsat satUnsat_DP_hard

/-! ### Membership: checking the width bound -/

/-- Reading one formula of a pair, as a map of vocabularies. -/
def satPairSideLHom (b : Bool) : Language.sat →ᴸ Language.satPair where
  onFunction := fun {_} f => isEmptyElim f
  onRelation := fun {n} R => satPairSym b n R

/-- Some clause of one of the two formulas has at least four literal occurrences. -/
noncomputable def satPairWideF {α : Type} : Language.satPair.Formula α :=
  ((satPairSideLHom true).onFormula ThreeSatToSat.wideS ⊔
    (satPairSideLHom false).onFormula ThreeSatToSat.wideS).relabel Empty.elim

theorem realize_satPairWideF {A α : Type} [Language.satPair.Structure A] (v : α → A) :
    (satPairWideF (α := α)).Realize v ↔ ¬∀ b, WidthAtMostThree (SatPairSide b A) := by
  have h : ∀ (b : Bool) (w : Empty → A),
      ((satPairSideLHom b).onFormula ThreeSatToSat.wideS).Realize w ↔
        ¬WidthAtMostThree (SatPairSide b A) := fun b w => by
    let _ : Language.sat.Structure A := inferInstanceAs (Language.sat.Structure (SatPairSide b A))
    have : (satPairSideLHom b).IsExpansionOn A := ⟨fun f => isEmptyElim f, fun _ _ => rfl⟩
    refine (LHom.realize_onFormula (M := A) (satPairSideLHom b) ThreeSatToSat.wideS).trans ?_
    exact (ThreeSatToSat.realize_wideS A).trans (ThreeSatToSat.wide_iff_not_widthAtMostThree A)
  rw [satPairWideF, Formula.realize_relabel, Formula.realize_sup, h, h, Bool.forall_bool]
  tauto

/-- The pair itself, except that the first formula only has empty clauses when the width bound
fails. -/
noncomputable def satPairNarrow :
    FOInterpretation Language.satPair Language.satPair Unit 1 where
  relFormula {n} R :=
    match n, R with
    | _, .isClause₁ => fun _ => Relations.formula₁ spIsCl₁ (Term.var (0, 0)) ⊔ satPairWideF
    | _, .posIn₁ => fun _ =>
        Relations.formula₂ spPos₁ (Term.var (0, 0)) (Term.var (1, 0)) ⊓ ∼satPairWideF
    | _, .negIn₁ => fun _ =>
        Relations.formula₂ spNeg₁ (Term.var (0, 0)) (Term.var (1, 0)) ⊓ ∼satPairWideF
    | _, .isClause₂ => fun _ => Relations.formula₁ spIsCl₂ (Term.var (0, 0))
    | _, .posIn₂ => fun _ => Relations.formula₂ spPos₂ (Term.var (0, 0)) (Term.var (1, 0))
    | _, .negIn₂ => fun _ => Relations.formula₂ spNeg₂ (Term.var (0, 0)) (Term.var (1, 0))

/-- A bijection that preserves the three relations preserves satisfiability. -/
private theorem satisfiable_congr_equiv {M N : Type} [Language.sat.Structure M]
    [Language.sat.Structure N] (f : M ≃ N)
    (hcl : ∀ c, RelMap satIsClause ![c] ↔ RelMap satIsClause ![f c])
    (hpos : ∀ c x, RelMap satPosIn ![c, x] ↔ RelMap satPosIn ![f c, f x])
    (hneg : ∀ c x, RelMap satNegIn ![c, x] ↔ RelMap satNegIn ![f c, f x]) :
    Satisfiable M ↔ Satisfiable N := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨fun a => ν (f.symm a), fun c hc => ?_⟩
    obtain ⟨x, hx⟩ := hν (f.symm c) ((hcl _).mpr (by rwa [f.apply_symm_apply]))
    rw [hpos, hneg, f.apply_symm_apply] at hx
    refine ⟨f x, ?_⟩
    simp only [f.symm_apply_apply]
    exact hx
  · rintro ⟨ν, hν⟩
    refine ⟨fun a => ν (f a), fun c hc => ?_⟩
    obtain ⟨x, hx⟩ := hν (f c) ((hcl _).mp hc)
    refine ⟨f.symm x, ?_⟩
    simp only [hpos, hneg, f.apply_symm_apply]
    exact hx

section Narrow

variable {A : Type} [Language.satPair.Structure A]

/-- The points of the interpretation are the elements of the structure. -/
private def narrowEquiv (b : Bool) : SatPairSide b (satPairNarrow.Map A) ≃ SatPairSide b A where
  toFun p := p.2 0
  invFun a := ((), fun _ => a)
  left_inv p := Prod.ext_iff.mpr ⟨rfl, funext fun k => congrArg p.2 (Subsingleton.elim 0 k)⟩
  right_inv _ := rfl

private theorem satisfiable_narrow_false :
    Satisfiable (SatPairSide false (satPairNarrow.Map A)) ↔ Satisfiable (SatPairSide false A) :=
  satisfiable_congr_equiv (narrowEquiv false) (fun _ => Formula.realize_rel₁)
    (fun _ _ => Formula.realize_rel₂) (fun _ _ => Formula.realize_rel₂)

private theorem satisfiable_narrow_true [Nonempty A] :
    Satisfiable (SatPairSide true (satPairNarrow.Map A)) ↔
      (∀ b, WidthAtMostThree (SatPairSide b A)) ∧ Satisfiable (SatPairSide true A) := by
  have hcl : ∀ c : SatPairSide true (satPairNarrow.Map A), RelMap satIsClause ![c] ↔
      RelMap satIsClause ![narrowEquiv true c] ∨ ¬∀ b, WidthAtMostThree (SatPairSide b A) :=
    fun c => Formula.realize_sup.trans (or_congr Formula.realize_rel₁ (realize_satPairWideF _))
  have hpos : ∀ c x : SatPairSide true (satPairNarrow.Map A), RelMap satPosIn ![c, x] ↔
      RelMap satPosIn ![narrowEquiv true c, narrowEquiv true x] ∧
        ¬¬∀ b, WidthAtMostThree (SatPairSide b A) := fun c x =>
    Formula.realize_inf.trans (and_congr Formula.realize_rel₂
      (Formula.realize_not.trans (not_congr (realize_satPairWideF _))))
  have hneg : ∀ c x : SatPairSide true (satPairNarrow.Map A), RelMap satNegIn ![c, x] ↔
      RelMap satNegIn ![narrowEquiv true c, narrowEquiv true x] ∧
        ¬¬∀ b, WidthAtMostThree (SatPairSide b A) := fun c x =>
    Formula.realize_inf.trans (and_congr Formula.realize_rel₂
      (Formula.realize_not.trans (not_congr (realize_satPairWideF _))))
  by_cases hw : ∀ b, WidthAtMostThree (SatPairSide b A)
  · rw [and_iff_right hw]
    refine satisfiable_congr_equiv (narrowEquiv true) (fun c => (hcl c).trans ?_)
      (fun c x => (hpos c x).trans ?_) fun c x => (hneg c x).trans ?_
    · exact or_iff_left (not_not_intro hw)
    · exact and_iff_left (not_not_intro hw)
    · exact and_iff_left (not_not_intro hw)
  · refine iff_of_false ?_ fun h => hw h.1
    rintro ⟨ν, hν⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨x, hx⟩ := hν ((narrowEquiv true).symm a) ((hcl _).mpr (.inr hw))
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact ((hpos _ _).mp h).2 hw
    · exact ((hneg _ _).mp h).2 hw

end Narrow

/-- **3SAT-3UNSAT reduces to SAT-UNSAT**, without an order. -/
noncomputable def threeSatUnsat_fo_reduction_satUnsat : ThreeSATUNSAT ≤ᶠᵒ SATUNSAT where
  Tag := Unit
  dim := 1
  toInterpretation := satPairNarrow
  correct A _ _ _ := by
    have h : SATUNSAT (satPairNarrow.Map A) ↔
        Satisfiable (SatPairSide true (satPairNarrow.Map A)) ∧
          ¬Satisfiable (SatPairSide false (satPairNarrow.Map A)) := Iff.rfl
    rw [h, satisfiable_narrow_true, satisfiable_narrow_false]
    exact and_assoc.symm

/-- **3SAT-3UNSAT is in DP.** -/
theorem threeSatUnsat_mem_DP : ThreeSATUNSAT ∈ DP :=
  DP.mem_of_foReduction threeSatUnsat_fo_reduction_satUnsat satUnsat_mem_DP

/-- **3SAT-3UNSAT is DP-complete.** -/
theorem threeSatUnsat_DP_complete : DP.Complete ThreeSATUNSAT :=
  ⟨threeSatUnsat_mem_DP, threeSatUnsat_DP_hard⟩

end DescriptiveComplexity
