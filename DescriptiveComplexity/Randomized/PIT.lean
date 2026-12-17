/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.PIT.Count
public import DescriptiveComplexity.Randomized.PIT.Map
public import DescriptiveComplexity.Randomized.Inclusions

/-!
# Arithmetic circuit identity testing is in coRP

`DescriptiveComplexity.ACIT_mem_coRP`: whether every output of an arithmetic
circuit computes the zero polynomial is decided by a polynomial-time test
with one-sided error, going back to
[Ibarra and Moran 1983][ibarra1983probabilistic]: evaluate the circuit at a
random point, modulo random numbers, since the values themselves can have
exponentially many digits. A circuit computing zero is always accepted; one
that does not is rejected for at least half of the random choices.

The proof:

* `DescriptiveComplexity.Pit.two_mul_card_reject_le_fin` (in
  `DescriptiveComplexity.Randomized.PIT.Core`) is the test on a single
  polynomial: the Schwartz–Zippel lemma bounds the points where it vanishes,
  and a count of primes (`DescriptiveComplexity.Randomized.PIT.Moduli`) the
  moduli dividing a nonzero value;
* the values of the gates are their residues, computed stage by stage
  (`DescriptiveComplexity.Randomized.PIT.Residue`), and every residue digit by
  digit, by Horner's scheme for a product
  (`DescriptiveComplexity.Randomized.PIT.RowSem`);
* the verifier is an inflationary induction in two strata
  (`DescriptiveComplexity.Randomized.PIT.Verifier`,
  `DescriptiveComplexity.Randomized.PIT.Accept`), read in the vocabulary of
  the randomized class by a translation of its formulas
  (`DescriptiveComplexity.Randomized.PIT.Map`), hence in PTIME;
* the random relations are numbers, and the rejected choices are counted
  (`DescriptiveComplexity.Randomized.PIT.Count`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace Pit

/-- The vocabulary of the problems a randomized class reads: the ordered
circuit, expanded by the random relations. -/
abbrev QL : Language.{0, 0} :=
  (Language.arithCircuit.sum Language.order).sum pitB.lang

/-- **The vocabulary of the verifier, inside that of the randomized class**:
the same symbols, the order and the random relations in the other order. -/
def toQL : PM →ᴸ QL :=
  ((((LHom.sumInl : Language.arithCircuit.sum Language.order →ᴸ QL).comp LHom.sumInl).sumElim
      LHom.sumInr).sumElim
    ((LHom.sumInl : Language.arithCircuit.sum Language.order →ᴸ QL).comp LHom.sumInr))

instance (A : Type) [Language.arithCircuit.Structure A] [pitB.lang.Structure A]
    [LinearOrder A] : toQL.IsExpansionOn A where
  map_onFunction := fun {_} f => by
    rcases f with (f | f) | f <;> exact isEmptyElim f
  map_onRelation := fun {_} R _ => by
    rcases R with (R | R) | R <;> rfl

/-- **The verifier**, as a problem of the randomized class. -/
noncomputable def pitQ : DecisionProblem QL :=
  (pitDef.mapL toQL).toProblem

theorem pitQ_mem_PTIME : pitQ ∈ PTIME :=
  StepDef.toProblem_mem_PTIME _

variable {A : Type} [Language.arithCircuit.Structure A] [LinearOrder A]

theorem holds_pitQ [Finite A] [Nonempty A] (ρ : pitB.Assignment A) :
    @DecisionProblem.Holds _ _ pitQ A
        (@sumStructure (Language.arithCircuit.sum Language.order) pitB.lang A _
          (pitB.structure ρ)) ↔
      @Accepts A _ (pitB.structure ρ) _ _ := by
  let := pitB.structure ρ
  exact (StepDef.ifpHolds_mapL toQL pitDef).trans ifpHolds_pitDef

end Pit

open Pit

/-- **Arithmetic circuit identity testing is in coRP.** -/
theorem ACIT_mem_coRP : ACIT ∈ coRP := by
  rw [coRP, ComplexityClass.mem_compl, RP, mem_oneSided_iff]
  refine ⟨pitB, pitQ, pitQ_mem_PTIME, fun A _ _ _ _ => ?_⟩
  classical
  have hacc : acceptCount pitB pitQ A =
      Nat.card {ρ : pitB.Assignment A // @Accepts A _ (pitB.structure ρ) _ _} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun ρ => holds_pitQ ρ)
  have htot : Nat.card {ρ : pitB.Assignment A // @Accepts A _ (pitB.structure ρ) _ _} +
      Nat.card {ρ : pitB.Assignment A // ¬@Accepts A _ (pitB.structure ρ) _ _} =
        Nat.card (pitB.Assignment A) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  have hpos := card_assignment_pos pitB A
  rw [hacc]
  change _ ∧ (¬ComputesZero A ↔ _)
  by_cases hz : ComputesZero A
  · have h0 : Nat.card {ρ : pitB.Assignment A // @Accepts A _ (pitB.structure ρ) _ _} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun ρ => by
        let := pitB.structure ρ.val
        exact not_accepts hz ρ.property⟩)
    rw [h0]
    exact ⟨Or.inl rfl, iff_of_false (not_not.mpr hz) fun h => h rfl⟩
  · by_cases hn : 1 < Nat.card A
    · have hrej := two_mul_card_reject_le_assign hz hn
      refine ⟨Or.inr (by omega), iff_of_true hz (by omega)⟩
    · have hall : Nat.card {ρ : pitB.Assignment A // ¬@Accepts A _ (pitB.structure ρ) _ _} = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun ρ => by
          let := pitB.structure ρ.val
          exact ρ.property (accepts_of_card_le_one hz hn)⟩)
      refine ⟨Or.inr (by omega), iff_of_true hz (by omega)⟩

end DescriptiveComplexity
