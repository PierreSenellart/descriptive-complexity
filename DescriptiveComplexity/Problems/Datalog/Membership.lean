/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Datalog.Defs
public import DescriptiveComplexity.FixedPointHorn

/-!
# The query of a Datalog program is in polynomial time

A Datalog program is a rule system of FO(LFP) whose guards are conjunctions of
atoms (`DescriptiveComplexity.DatalogProgram.toHorn`), and its query is the
output sentence `∃ x̄, goal(x̄)`: the least models agree
(`DescriptiveComplexity.DatalogProgram.derives_iff`), so the query is FO(LFP)
definable, and in `PTIME` by Immerman–Vardi
(`DescriptiveComplexity.datalogQuery_mem_PTIME`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

variable {L : Language.{0, 0}}

namespace DatalogProgram

/-- An extensional atom, as a formula. -/
noncomputable def edbF {k : ℕ} (a : EDBAtom L k) : L.Formula (Fin k) :=
  Relations.formula a.rel fun j => Term.var (a.args j)

/-- A conjunction of formulas. -/
noncomputable def conjF {α : Type} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ conjF l

theorem realize_conjF {α A : Type} [L.Structure A] (l : List (L.Formula α)) (v : α → A) :
    (conjF l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [conjF]
  | cons φ l ih => simp [conjF, Formula.realize_inf, ih]

/-- A Datalog rule, as a rule of FO(LFP): its extensional atoms become the
guard. -/
noncomputable def toHorn {B : SOBlock} {k : ℕ} (r : DatalogRule L B k) : HornClause L B k :=
  ⟨conjF (r.edb.map edbF), r.idb, some r.head⟩

theorem realize_guard {B : SOBlock} {k : ℕ} {A : Type} [L.Structure A] (r : DatalogRule L B k)
    (v : Fin k → A) :
    (toHorn r).guard.Realize v ↔ ∀ a ∈ r.edb, RelMap a.rel fun j => v (a.args j) := by
  simp only [toHorn, realize_conjF, List.forall_mem_map, edbF, Formula.realize_rel,
    Term.realize_var]

variable (P : DatalogProgram L) {A : Type} [L.Structure A]

/-- **The least model of a program is that of its rules in FO(LFP).** -/
theorem derives_iff (q : Σ i : P.B.ι, Fin (P.B.arity i) → A) :
    P.Derives q ↔ DescriptiveComplexity.Derives (P.rules.map toHorn) q := by
  constructor
  · intro h
    induction h with
    | @rule r hr v he _ ih =>
      exact .rule (c := toHorn r) (List.mem_map_of_mem hr) rfl ((realize_guard r v).mpr he) ih
  · intro h
    induction h with
    | @rule c hc a ha v hg _ ih =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      cases ha
      exact .rule hr v ((realize_guard r v).mp hg) ih

/-- The output sentence: some goal fact is derived. -/
noncomputable def outF : ((L.sum Language.order).sum P.B.lang).Sentence :=
  (Relations.formula (varOutSym L P.B P.goal) fun j => Term.var (Sum.inr j)).iExs
    (Fin (P.B.arity P.goal))

/-- **A Datalog program, as a definition in FO(LFP)**: its rules, their
guards read over the ordered vocabulary, and the output “some goal fact is
derived”. -/
noncomputable def toLFPDef : LFPDef L where
  B := P.B
  k := P.k
  rules := (P.rules.map toHorn).map (HornClause.onLang LHom.sumInl)
  out := P.outF

theorem toLFPDef_holds [LinearOrder A] : P.toLFPDef.Holds A ↔ P.Accepts A := by
  change @Sentence.Realize _ A (@sumStructure _ _ A _
    (P.B.structure (lfpAssign ((P.rules.map toHorn).map (HornClause.onLang LHom.sumInl)))))
      P.outF ↔ _
  rw [lfpAssign_onLang]
  simp only [outF, Sentence.Realize, Formula.realize_iExs, Formula.realize_rel,
    Term.realize_var, Sum.elim_inr]
  refine exists_congr fun x => ?_
  exact (P.derives_iff ⟨P.goal, x⟩).symm

end DatalogProgram

/-- The query of a Datalog program is FO(LFP) definable. -/
theorem datalogQuery_lfpDefinable [L.IsRelational] (P : DatalogProgram L) :
    LFPDefinable (DatalogQuery P) :=
  ⟨P.toLFPDef, fun _ _ _ _ _ => (P.toLFPDef_holds).symm⟩

/-- **The query of a fixed Datalog program is in polynomial time**, by
Immerman–Vardi (`DescriptiveComplexity.lfpDefinable_iff_mem_PTIME`). -/
theorem datalogQuery_mem_PTIME [L.IsRelational] (P : DatalogProgram L) :
    DatalogQuery P ∈ PTIME :=
  (lfpDefinable_iff_mem_PTIME _).mp (datalogQuery_lfpDefinable P)

end DescriptiveComplexity
