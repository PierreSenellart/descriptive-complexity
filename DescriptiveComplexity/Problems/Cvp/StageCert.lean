/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Cvp.Defs
public import DescriptiveComplexity.StageComparison

/-!
# The evaluation of a circuit, as the stages of one operator

The values of the gates of a circuit (`DescriptiveComplexity.GateVal`) are the
least fixed point of one monotone operator on sets of pairs of a value and a
gate, `DescriptiveComplexity.Cvp.gateStep`: one round of the gate rules. This
is `DescriptiveComplexity.Cvp.gateVal_iff_mem_lfpSet`, which lets the stage
comparison of that operator (`DescriptiveComplexity.StageComparison`) stand as
a certificate of the evaluation.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace Cvp

variable {A : Type} [Language.circuit.Structure A]

/-- **One round of the gate rules**: the value `b` is derived at the gate `g`
from the values in `S`. -/
def GateStepAt (S : Set (Bool × A)) : Bool → A → Prop
  | true, g =>
      RelMap circIsTrue ![g] ∨
      (RelMap circIsAnd ![g] ∧ ∃ l r, RelMap circLeft ![g, l] ∧ RelMap circRight ![g, r] ∧
        (true, l) ∈ S ∧ (true, r) ∈ S) ∨
      (RelMap circIsOr ![g] ∧ ∃ l, RelMap circLeft ![g, l] ∧ (true, l) ∈ S) ∨
      (RelMap circIsOr ![g] ∧ ∃ r, RelMap circRight ![g, r] ∧ (true, r) ∈ S) ∨
      (RelMap circIsNot ![g] ∧ ∃ i, RelMap circLeft ![g, i] ∧ (false, i) ∈ S)
  | false, g =>
      RelMap circIsFalse ![g] ∨
      (RelMap circIsAnd ![g] ∧ ∃ l, RelMap circLeft ![g, l] ∧ (false, l) ∈ S) ∨
      (RelMap circIsAnd ![g] ∧ ∃ r, RelMap circRight ![g, r] ∧ (false, r) ∈ S) ∨
      (RelMap circIsOr ![g] ∧ ∃ l r, RelMap circLeft ![g, l] ∧ RelMap circRight ![g, r] ∧
        (false, l) ∈ S ∧ (false, r) ∈ S) ∨
      (RelMap circIsNot ![g] ∧ ∃ i, RelMap circLeft ![g, i] ∧ (true, i) ∈ S)

/-- The operator of the gate rules, on sets of derived values. -/
def gateStep (S : Set (Bool × A)) : Set (Bool × A) :=
  {p | GateStepAt S p.1 p.2}

theorem gateStepAt_mono {S S' : Set (Bool × A)} (h : S ⊆ S') {b : Bool} {g : A}
    (hg : GateStepAt S b g) : GateStepAt S' b g := by
  cases b with
  | true =>
    rcases hg with h1 | ⟨h1, l, r, hl, hr, vl, vr⟩ | ⟨h1, l, hl, vl⟩ | ⟨h1, r, hr, vr⟩ |
      ⟨h1, i, hi, vi⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, l, r, hl, hr, h vl, h vr⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, l, hl, h vl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, r, hr, h vr⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, i, hi, h vi⟩)))
  | false =>
    rcases hg with h1 | ⟨h1, l, hl, vl⟩ | ⟨h1, r, hr, vr⟩ | ⟨h1, l, r, hl, hr, vl, vr⟩ |
      ⟨h1, i, hi, vi⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, l, hl, h vl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, r, hr, h vr⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, l, r, hl, hr, h vl, h vr⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, i, hi, h vi⟩)))

theorem gateStep_mono : Monotone (gateStep (A := A)) :=
  fun _ _ h _ hp => gateStepAt_mono h hp

open StageComparison

private theorem gateVal_of_mem_stg (n : ℕ) :
    ∀ {b : Bool} {g : A}, (b, g) ∈ stg (gateStep (A := A)) n → GateVal b g := by
  induction n with
  | zero => exact fun h => absurd h (Set.notMem_empty _)
  | succ n ih =>
    intro b g h
    rw [stg_succ] at h
    have h' : GateStepAt (stg (gateStep (A := A)) n) b g := h
    cases b with
    | true =>
      rcases h' with h1 | ⟨h1, l, r, hl, hr, vl, vr⟩ | ⟨h1, l, hl, vl⟩ | ⟨h1, r, hr, vr⟩ |
        ⟨h1, i, hi, vi⟩
      · exact .constTrue h1
      · exact .andTrue h1 hl hr (ih vl) (ih vr)
      · exact .orTrueLeft h1 hl (ih vl)
      · exact .orTrueRight h1 hr (ih vr)
      · exact .notTrue h1 hi (ih vi)
    | false =>
      rcases h' with h1 | ⟨h1, l, hl, vl⟩ | ⟨h1, r, hr, vr⟩ | ⟨h1, l, r, hl, hr, vl, vr⟩ |
        ⟨h1, i, hi, vi⟩
      · exact .constFalse h1
      · exact .andFalseLeft h1 hl (ih vl)
      · exact .andFalseRight h1 hr (ih vr)
      · exact .orFalse h1 hl hr (ih vl) (ih vr)
      · exact .notFalse h1 hi (ih vi)

private theorem mem_lfpSet_of_step {b : Bool} {g : A} {n : ℕ}
    (h : GateStepAt (stg (gateStep (A := A)) n) b g) : (b, g) ∈ lfpSet (gateStep (A := A)) :=
  ⟨n + 1, by rw [stg_succ]; exact h⟩

/-- **A gate derives a value exactly when the operator of the gate rules does,
in some number of rounds.** -/
theorem gateVal_iff_mem_lfpSet {b : Bool} {g : A} :
    GateVal b g ↔ (b, g) ∈ lfpSet (gateStep (A := A)) := by
  constructor
  · intro h
    have up : ∀ {m n : ℕ}, m ≤ n → stg (gateStep (A := A)) m ⊆ stg (gateStep (A := A)) n :=
      fun h => stg_mono gateStep_mono h
    induction h with
    | constTrue h1 => exact mem_lfpSet_of_step (n := 0) (Or.inl h1)
    | constFalse h1 => exact mem_lfpSet_of_step (n := 0) (Or.inl h1)
    | andTrue h1 hl hr _ _ il ir =>
      obtain ⟨m, hm⟩ := il
      obtain ⟨n, hn⟩ := ir
      exact mem_lfpSet_of_step (n := max m n) (Or.inr (Or.inl ⟨h1, _, _, hl, hr,
        up (le_max_left m n) hm, up (le_max_right m n) hn⟩))
    | andFalseLeft h1 hl _ il =>
      obtain ⟨m, hm⟩ := il
      exact mem_lfpSet_of_step (n := m) (Or.inr (Or.inl ⟨h1, _, hl, hm⟩))
    | andFalseRight h1 hr _ ir =>
      obtain ⟨m, hm⟩ := ir
      exact mem_lfpSet_of_step (n := m) (Or.inr (Or.inr (Or.inl ⟨h1, _, hr, hm⟩)))
    | orTrueLeft h1 hl _ il =>
      obtain ⟨m, hm⟩ := il
      exact mem_lfpSet_of_step (n := m) (Or.inr (Or.inr (Or.inl ⟨h1, _, hl, hm⟩)))
    | orTrueRight h1 hr _ ir =>
      obtain ⟨m, hm⟩ := ir
      exact mem_lfpSet_of_step (n := m) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, _, hr, hm⟩))))
    | orFalse h1 hl hr _ _ il ir =>
      obtain ⟨m, hm⟩ := il
      obtain ⟨n, hn⟩ := ir
      exact mem_lfpSet_of_step (n := max m n) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, _, _, hl, hr,
        up (le_max_left m n) hm, up (le_max_right m n) hn⟩))))
    | notTrue h1 hi _ ii =>
      obtain ⟨m, hm⟩ := ii
      exact mem_lfpSet_of_step (n := m) (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, _, hi, hm⟩))))
    | notFalse h1 hi _ ii =>
      obtain ⟨m, hm⟩ := ii
      exact mem_lfpSet_of_step (n := m) (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, _, hi, hm⟩))))
  · rintro ⟨n, hn⟩
    exact gateVal_of_mem_stg n hn

end Cvp

end DescriptiveComplexity
