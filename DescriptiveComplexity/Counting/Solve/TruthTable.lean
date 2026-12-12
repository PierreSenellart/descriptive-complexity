/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.Answer
public import DescriptiveComplexity.Counting.TruthTableOneCall

/-!
# Solving a linear system after a round of queries

A truth-table reduction may end with a linear system: when the answers to a
round of queries are the entries of a nonsingular system whose solution holds
the count sought, the count is a weighted sum of the solution, and the
solver (`DescriptiveComplexity.Solve.exists_solver`) computes it in the
post-processing (`DescriptiveComplexity.TruthTableStep.nonempty_of_solve`).
This is interpolation: the queries evaluate a polynomial at points chosen by
the reduction, and its coefficients are the solution of a Vandermonde system.

`DescriptiveComplexity.TruthTableStep.nonempty_of_tower` is the step this
rests on, for a post-processing that is a term over a tower of inductions.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure Digits Solve GaussJordan

variable {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L'}

/-- **A round of queries whose post-processing is a term over a tower**: the
count of the source is the value of a closed arithmetic term over the
vocabulary expanded with the answers and with the relations of an
inflationary induction, read at its limit. -/
theorem TruthTableStep.nonempty_of_tower {ι : Type} [Finite ι] {k c m : ℕ} {Tag : ι → Type}
    [∀ i, Finite (Tag i)] {dim : ι → ℕ}
    (query : ∀ i,
      RelFOInterpretation ((L.sum Language.order).sum (paramLang k)) L' (Tag i) (dim i))
    (dom_nonempty : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (i : ι) (p : Fin k → A),
      letI := paramStructure p
      ∃ (t : Tag i) (w : Fin (dim i) → A), ((query i).domFormula t).Realize w)
    (e₀ : StepDef (ansVocab L ι c k m)) (t : ATerm ((ansVocab L ι c k m).sum e₀.B.lang) Empty)
    (correct : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      letI := ansStructure c m fun i => oracleAnswer D (query i) A
      C A = @ATerm.eval _ A (ctxStr e₀ A) Empty t default) :
    Nonempty (TruthTableStep C D) := by
  obtain ⟨d, hd⟩ := ATerm.exists_qlfpDef_of_tower e₀ t
  refine ⟨{ ι := ι, k := k, c := c, m := m, Tag := Tag, dim := dim, query := query
            dom_nonempty := dom_nonempty, post := d, correct := fun A _ _ _ _ => ?_ }⟩
  let := ansStructure c m fun i => oracleAnswer D (query i) A
  exact (correct A).trans (hd A).symm

/-- The tower everything starts from: no relation at all. -/
noncomputable abbrev emptyStep (K : Language.{0, 0}) : StepDef (K.sum Language.order) :=
  baseStep (⟨⟨Empty, fun x => x.elim⟩, 0, [], .const 0⟩ : QLFPDef K)

/-- **A round of queries followed by a linear system**: the answers define,
by arithmetic terms, a system `a · X = y` indexed by `s`-tuples, and the count
of the source is the weighted sum `∑ w_I X_I` of its solution. At the
structures with at least two elements, the system must be nonsingular with a
determinant of at most `d` binary digits, the count must have at most `t`,
and an interval `(a, a²]` given by terms, with `16 ≤ a` and
`2a + 2(t + d) < a²`, must fit within the numbers coded by `ℓ`-tuples; at a
one-element structure, the count is the value of the term `t₁`. -/
theorem TruthTableStep.nonempty_of_solve {ι : Type} [Finite ι] {k c m : ℕ} {Tag : ι → Type}
    [∀ i, Finite (Tag i)] {dim : ι → ℕ}
    (query : ∀ i,
      RelFOInterpretation ((L.sum Language.order).sum (paramLang k)) L' (Tag i) (dim i))
    (dom_nonempty : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (i : ι) (p : Fin k → A),
      letI := paramStructure p
      ∃ (t : Tag i) (w : Fin (dim i) → A), ((query i).domFormula t).Realize w)
    {s ℓ : ℕ} (aT : ATerm (ansVocab L ι c k m) (Fin s ⊕ Fin s))
    (yT wT : ATerm (ansVocab L ι c k m) (Fin s)) (loT hiT t₁ : ATerm (ansVocab L ι c k m) Empty)
    (one : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      Subsingleton A →
      letI := ansStructure c m fun i => oracleAnswer D (query i) A
      C A = t₁.value A)
    (solve : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      ¬Subsingleton A →
      letI := ansStructure c m fun i => oracleAnswer D (query i) A
      ∃ (a t d : ℕ) (X : Fin (size (s := s) A) → ℕ),
        loT.value A = a ∧ hiT.value A = a ^ 2 ∧ 16 ≤ a ∧ a ^ 2 < Nat.card A ^ ℓ ∧
        2 * a + 2 * (t + d) < a ^ 2 ∧ detZ (natMat (sysOf aT yT) A) ≠ 0 ∧
        (detZ (natMat (sysOf aT yT) A)).natAbs ≤ 2 ^ d ∧
        (∀ I, yT.eval I = (natMat (sysOf aT yT) A).mulVec X (ixOf A s (toLex I))) ∧
        C A = ∑ᶠ I : Fin s → A, wT.eval I * X (ixOf A s (toLex I)) ∧ C A < 2 ^ t) :
    Nonempty (TruthTableStep C D) := by
  obtain ⟨e, x, Rl, jM, jR, hjM, hjR⟩ :=
    exists_solver (ℓ := ℓ) (emptyStep (L.sum (ansLang ι c k m))) aT yT
  refine TruthTableStep.nonempty_of_tower query dom_nonempty e
    (.add (.mul (.ind oneElF) (t₁.onLHom LHom.sumInl))
      (.mul (.ind (∼oneElF)) (solveT Rl jM jR loT hiT wT))) fun A _ _ _ _ => ?_
  let := ansStructure c m fun i => oracleAnswer D (query i) A
  let := e.B.structure (e.inflLimit A)
  simp only [ATerm.eval, ATerm.eval_onLHom]
  have h1 : (oneElF : ((ansVocab L ι c k m).sum e.B.lang).Formula Empty).Realize
      (default : Empty → A) ↔ Subsingleton A := realize_oneElF _
  have h2 : Formula.Realize (∼(oneElF : ((ansVocab L ι c k m).sum e.B.lang).Formula Empty))
      (default : Empty → A) ↔ ¬Subsingleton A := Formula.realize_not.trans (not_congr h1)
  by_cases hs : Subsingleton A
  · rw [ite_eq_left (h1.mpr hs), ite_eq_right (fun h => h2.mp h hs), one_mul, zero_mul, add_zero]
    exact one A hs
  · obtain ⟨a, t, d, X, hlo, hhi, ha, hcodes, ht, hD, hd, hy, hC, hx⟩ := solve A hs
    rw [ite_eq_right (fun h => hs (h1.mp h)), ite_eq_left (h2.mpr hs), one_mul, zero_mul, zero_add]
    exact (eval_solveT (Rl := Rl) A hjM hjR loT hiT wT hs X hlo hhi ha hcodes ht hD hd hy hC
      hx).symm

end DescriptiveComplexity
