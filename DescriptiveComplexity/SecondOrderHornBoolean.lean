/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.FixedPointHorn
public import DescriptiveComplexity.Decoding
public import DescriptiveComplexity.SecondOrderMerge

/-!
# PTIME is closed under intersection and union

Two SO-Horn definitions run side by side: their blocks are merged
(`DescriptiveComplexity.SOBlock.cons`), their universally quantified variables
are juxtaposed, `k` of the first and `m` of the second, and every clause is read
on its own part of both (`DescriptiveComplexity.HornClause.liftLeft`,
`DescriptiveComplexity.HornClause.liftRight`). A Horn program being a
conjunction of clauses, the union of the two clause lists is the conjunction
of the two programs, so SO-Horn definability is closed under intersection
(`DescriptiveComplexity.SigmaSOHornDefinable.inf`). Union is then the dual,
through the closure under complement that FO(LFP) supplies
(`DescriptiveComplexity.SigmaSOHornDefinable.compl`): a Horn program cannot
state a disjunction itself.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Union of two decision problems -/

section Or

variable {L : Language.{0, 0}} [L.IsRelational]

/-- The disjunction of two decision problems: a structure is a yes-instance
when it is one of either. Written `P ⊔ Q`. -/
protected def DecisionProblem.or (P Q : DecisionProblem L) : DecisionProblem L where
  Holds := fun A inst =>
    @DecisionProblem.Holds L _ P A inst ∨ @DecisionProblem.Holds L _ Q A inst
  iso_invariant := fun e => or_congr (P.iso_invariant e) (Q.iso_invariant e)

instance : Max (DecisionProblem L) :=
  ⟨DecisionProblem.or⟩

@[simp]
theorem DecisionProblem.max_holds (P Q : DecisionProblem L) (A : Type) [L.Structure A] :
    (P ⊔ Q) A ↔ P A ∨ Q A :=
  Iff.rfl

end Or

/-! ### Lifting clauses to a merged block -/

section Lift

variable {L : Language.{0, 0}} {B M : SOBlock} {k m : ℕ}

/-- An atom of the first block, read in the merged block, on the first `k` of
the juxtaposed variables. -/
def SOAtom.liftLeft (a : SOAtom B k) : SOAtom (SOBlock.cons B M) (k + m) :=
  ⟨Sum.inl a.idx, fun j => Fin.castAdd m (a.args j)⟩

/-- An atom of the second block, read in the merged block, on the last `m` of
the juxtaposed variables. -/
def SOAtom.liftRight (a : SOAtom M m) : SOAtom (SOBlock.cons B M) (k + m) :=
  ⟨Sum.inr a.idx, fun j => Fin.natAdd k (a.args j)⟩

/-- A clause of the first program, read in the merged block. -/
def HornClause.liftLeft (c : HornClause L B k) : HornClause L (SOBlock.cons B M) (k + m) :=
  ⟨c.guard.relabel (Fin.castAdd m), c.body.map SOAtom.liftLeft, c.head.map SOAtom.liftLeft⟩

/-- A clause of the second program, read in the merged block. -/
def HornClause.liftRight (c : HornClause L M m) : HornClause L (SOBlock.cons B M) (k + m) :=
  ⟨c.guard.relabel (Fin.natAdd k), c.body.map SOAtom.liftRight, c.head.map SOAtom.liftRight⟩

variable {A : Type} [L.Structure A] (ρ : B.Assignment A) (μ : M.Assignment A)

theorem HornClause.liftLeft_holds (c : HornClause L B k) (v : Fin (k + m) → A) :
    (c.liftLeft (M := M)).Holds (consAssign ρ μ) v ↔
      c.Holds ρ fun j => v (Fin.castAdd m j) := by
  have hhead : (c.liftLeft (M := M)).HeadHolds (consAssign ρ μ) v ↔
      c.HeadHolds ρ fun j => v (Fin.castAdd m j) := by
    obtain ⟨g, b, h⟩ := c
    cases h <;> exact Iff.rfl
  refine imp_congr (and_congr ?_ ?_) hhead
  · exact Formula.realize_relabel
  · simp only [HornClause.liftLeft, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact Iff.rfl

theorem HornClause.liftRight_holds (c : HornClause L M m) (v : Fin (k + m) → A) :
    (c.liftRight (B := B)).Holds (consAssign ρ μ) v ↔
      c.Holds μ fun j => v (Fin.natAdd k j) := by
  have hhead : (c.liftRight (B := B)).HeadHolds (consAssign ρ μ) v ↔
      c.HeadHolds μ fun j => v (Fin.natAdd k j) := by
    obtain ⟨g, b, h⟩ := c
    cases h <;> exact Iff.rfl
  refine imp_congr (and_congr ?_ ?_) hhead
  · exact Formula.realize_relabel
  · simp only [HornClause.liftRight, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact Iff.rfl

/-- **The merged program holds exactly when both programs hold**, on a
nonempty universe (a valuation of the variables of one program extends to the
juxtaposed variables). -/
theorem HornProgram.merge_holds [Nonempty A] (prog : HornProgram L B k)
    (prog' : HornProgram L M m) :
    HornProgram.Holds (prog.map (HornClause.liftLeft (M := M)) ++
        prog'.map (HornClause.liftRight (B := B))) (consAssign ρ μ) ↔
      prog.Holds ρ ∧ prog'.Holds μ := by
  constructor
  · intro h
    refine ⟨fun v c hc => ?_, fun v c hc => ?_⟩
    · have := (c.liftLeft_holds ρ μ (Fin.append v fun _ => Classical.arbitrary A)).mp
        (h _ _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
      simpa only [Fin.append_left] using this
    · have := (c.liftRight_holds ρ μ (Fin.append (fun _ => Classical.arbitrary A) v)).mp
        (h _ _ (List.mem_append_right _ (List.mem_map_of_mem hc)))
      simpa only [Fin.append_right] using this
  · rintro ⟨h, h'⟩ v c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (c₀.liftLeft_holds ρ μ v).mpr (h _ c₀ hc₀)
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (c₀.liftRight_holds ρ μ v).mpr (h' _ c₀ hc₀)

end Lift

/-! ### Closure -/

section Closure

variable {L : Language.{0, 0}} [L.IsRelational]

/-- **SO-Horn definability is closed under intersection.** -/
theorem SigmaSOHornDefinable.inf {P Q : DecisionProblem L} (hP : SigmaSOHornDefinable P)
    (hQ : SigmaSOHornDefinable Q) : SigmaSOHornDefinable (P ⊓ Q) := by
  obtain ⟨B, k, prog, hprog⟩ := hP
  obtain ⟨M, m, prog', hprog'⟩ := hQ
  refine ⟨SOBlock.cons B M, k + m,
    prog.map (HornClause.liftLeft (M := M)) ++ prog'.map (HornClause.liftRight (B := B)), ?_⟩
  intro A _ _ _ _
  rw [DecisionProblem.min_holds, hprog A, hprog' A]
  constructor
  · rintro ⟨⟨ρ, hρ⟩, ⟨μ, hμ⟩⟩
    exact ⟨consAssign ρ μ, (HornProgram.merge_holds ρ μ prog prog').mpr ⟨hρ, hμ⟩⟩
  · rintro ⟨ν, hν⟩
    rw [← consAssign_split ν] at hν
    have := (HornProgram.merge_holds _ _ prog prog').mp hν
    exact ⟨⟨_, this.1⟩, ⟨_, this.2⟩⟩

/-- **SO-Horn definability is closed under union**, dually. -/
theorem SigmaSOHornDefinable.sup {P Q : DecisionProblem L} (hP : SigmaSOHornDefinable P)
    (hQ : SigmaSOHornDefinable Q) : SigmaSOHornDefinable (P ⊔ Q) := by
  refine (sigmaSOHornDefinable_congr fun A _ _ => ?_).mp (hP.compl.inf hQ.compl).compl
  change ¬ (¬ P A ∧ ¬ Q A) ↔ P A ∨ Q A
  tauto

/-- **PTIME is closed under intersection.** -/
theorem inf_mem_PTIME {P Q : DecisionProblem L} (hP : P ∈ PTIME) (hQ : Q ∈ PTIME) :
    P ⊓ Q ∈ PTIME :=
  SigmaSOHornDefinable.inf hP hQ

/-- **PTIME is closed under union.** -/
theorem sup_mem_PTIME {P Q : DecisionProblem L} (hP : P ∈ PTIME) (hQ : Q ∈ PTIME) :
    P ⊔ Q ∈ PTIME :=
  SigmaSOHornDefinable.sup hP hQ

end Closure

end DescriptiveComplexity
