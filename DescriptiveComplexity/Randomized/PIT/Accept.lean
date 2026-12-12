/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.PIT.Verifier
import Mathlib.SetTheory.Cardinal.NatCard
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.ProdSem
import all DescriptiveComplexity.Counting.Digits.ProdSweep
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.OrderWalk

/-!
# What the verifier accepts

The verifier (`DescriptiveComplexity.Pit.pitDef`) stratifies the gates with a
value below the residue sweep, and its output is
`DescriptiveComplexity.Pit.accS`: the circuit is well formed and, when it has
two gates or more, some output has a value whose residue modulo some modulus
is not zero; an output on a circuit of one gate has a value exactly when it
is an input. `DescriptiveComplexity.Pit.ifpHolds_pitDef` reads this off the
rows of the sweep (`DescriptiveComplexity.Pit.inflLimit_resSweep`), which are
those of `DescriptiveComplexity.Pit.rowPhi` on a well-formed circuit of at
least two gates.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

namespace Pit

/-! ### Sizes -/

section Card

variable {A : Type} [Finite A]

omit [Finite A] in
theorem card_lex_fin (k : ℕ) : Nat.card (Lex (Fin k → A)) = Nat.card A ^ k := by
  rw [Nat.card_congr (toLex (α := Fin k → A)).symm, Nat.card_fun, Nat.card_fin]

variable [LinearOrder A] {ℓ : ℕ}

/-- A number below the bound has a digit `1` exactly when it is not zero. -/
theorem exists_tupBits_iff {N : ℕ} (hN : N < 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    (∃ p : Fin ℓ → A, tupBits N p) ↔ N ≠ 0 := by
  constructor
  · rintro ⟨p, hp⟩ rfl
    exact bitsOf_zero _ hp
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    have hic : i < Nat.card (Lex (Fin ℓ → A)) := by
      by_contra hc
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num)
        (not_lt.mp hc)))
      rw [this] at hi
      exact Bool.false_ne_true hi
    obtain ⟨x, hx⟩ := exists_orank_eq hic
    refine ⟨ofLex x, ?_⟩
    change N.testBit (orank x) = true
    rw [hx]
    exact hi

end Card

/-! ### The sentences -/

/-- **Well-formedness**, as a sentence. -/
noncomputable def wfS : PM.Sentence :=
  Formula.iAlls (Fin 1) (∼(cF acIsVar ![Sum.inr 0] ⊓ cF acIsOne ![Sum.inr 0])) ⊓
    (Formula.iAlls (Fin 1) (leafF (Sum.inr 0) ⟹ ∼(opF (Sum.inr 0))) ⊓
    (Formula.iAlls (Fin 1) (∼(cF acIsAdd ![Sum.inr 0] ⊓ cF acIsSub ![Sum.inr 0])) ⊓
    (Formula.iAlls (Fin 1) (∼(cF acIsAdd ![Sum.inr 0] ⊓ cF acIsMul ![Sum.inr 0])) ⊓
    (Formula.iAlls (Fin 1) (∼(cF acIsSub ![Sum.inr 0] ⊓ cF acIsMul ![Sum.inr 0])) ⊓
    (Formula.iAlls (Fin 3) (cF acLeft ![Sum.inr 0, Sum.inr 1] ⟹
      (cF acLeft ![Sum.inr 0, Sum.inr 2] ⟹ Term.equal (Term.var (Sum.inr 1))
        (Term.var (Sum.inr 2)))) ⊓
    Formula.iAlls (Fin 3) (cF acRight ![Sum.inr 0, Sum.inr 1] ⟹
      (cF acRight ![Sum.inr 0, Sum.inr 2] ⟹ Term.equal (Term.var (Sum.inr 1))
        (Term.var (Sum.inr 2)))))))))

/-- “There are two elements.” -/
noncomputable def twoS : PM.Sentence :=
  Formula.iExs (Fin 2) (∼(Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))

/-- “Some output is an input.” -/
noncomputable def leafS : PM.Sentence :=
  Formula.iExs (Fin 1) (cF acOut ![Sum.inr 0] ⊓ leafF (Sum.inr 0))

/-- The variables of the acceptance condition: an output and the greatest
stage, a modulus, a digit position of the index and one of the row. -/
abbrev AccV : Type :=
  Fin 2 ⊕ (Fin 8 ⊕ (Fin 6 ⊕ Fin 6))

/-- An atom of the gates with a value. -/
noncomputable def hAt {γ : Type} (t : γ) : NS.Formula γ :=
  Relations.formula (Sum.inl (Sum.inr ⟨(), rfl⟩) : NS.Relations 1) ![Term.var t]

/-- **Acceptance**, on two elements or more: an output has a value, and the
last row of its residue at the greatest stage, for some modulus, has a digit
`1`. -/
noncomputable def accRowS : NS.Sentence :=
  Formula.iExs AccV
    ((ιS.onFormula (cF acOut ![Sum.inr (Sum.inl 0)] ⊓
          (maxF (Sum.inr (Sum.inl 1)) ⊓ minTupF fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) ⊓
        hAt (Sum.inr (Sum.inl 0))) ⊓
      rowAt (fun k => Sum.inr (Sum.inr (Sum.inl k)))
        (Fin.append ![Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0)]
          fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))

/-- **The output of the verifier.** -/
noncomputable def accS : NS.Sentence :=
  ιS.onFormula wfS ⊓
    ((ιS.onFormula twoS ⟹ accRowS) ⊓ (∼(ιS.onFormula twoS) ⟹ ιS.onFormula leafS))

/-- **The residue sweep.** -/
@[reducible] noncomputable def resSweep : StepDef (PM.sum hvDef.B.lang) :=
  { sweep (prodBotF hvDef 2 6) (prodCovF hvDef 2 6) rowTheta with out := accS }

/-- **The verifier**: the gates with a value, then the residue sweep. -/
noncomputable def pitDef : StepDef PM :=
  hvDef.stratify resSweep

/-! ### Semantics -/

section Sem

variable {A : Type} [Language.arithCircuit.Structure A] [pitB.lang.Structure A]
  [LinearOrder A]

theorem realize_wfS : Formula.Realize wfS (default : Empty → A) ↔ WellFormed A := by
  simp only [wfS, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not,
    Formula.realize_imp, realize_cF, realize_leafF, realize_opF, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, comp_vec1, comp_vec2]
  refine and_congr ⟨fun h g => ?_, fun h i => ?_⟩ (and_congr ⟨fun h g => ?_, fun h i => ?_⟩
    (and_congr ⟨fun h g => ?_, fun h i => ?_⟩ (and_congr ⟨fun h g => ?_, fun h i => ?_⟩
    (and_congr ⟨fun h g => ?_, fun h i => ?_⟩
    (and_congr ⟨fun h g l l' => ?_, fun h i => ?_⟩ ⟨fun h g l l' => ?_, fun h i => ?_⟩)))))
  all_goals first
    | exact h ![g]
    | exact h (i 0)
    | exact h ![g, l, l']
    | exact h (i 0) (i 1) (i 2)

theorem realize_twoS [Finite A] :
    Formula.Realize twoS (default : Empty → A) ↔ 1 < Nat.card A := by
  rw [twoS, Formula.realize_iExs]
  simp only [Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  rw [Finite.one_lt_card_iff_nontrivial, nontrivial_iff]
  exact ⟨fun ⟨x, h⟩ => ⟨x 0, x 1, h⟩, fun ⟨a, b, h⟩ => ⟨![a, b], h⟩⟩

theorem realize_leafS :
    Formula.Realize leafS (default : Empty → A) ↔ ∃ g : A, RelMap acOut ![g] ∧ IsLeaf g := by
  rw [leafS, Formula.realize_iExs]
  simp only [Formula.realize_inf, realize_cF, realize_leafF, comp_vec1, Sum.elim_inr]
  exact ⟨fun ⟨x, h⟩ => ⟨x 0, h⟩, fun ⟨g, h⟩ => ⟨![g], h⟩⟩

variable (ρs : sB.Assignment A)

theorem realize_accRowS :
    @Formula.Realize _ A (sStr ρs) _ accRowS (default : Empty → A) ↔
      ∃ (g dm : A) (w : Fin 8 → A) (j p : Fin 6 → A), RelMap acOut ![g] ∧
        (∀ a : A, a ≤ dm) ∧ (∀ c : Lex (Fin 6 → A), toLex j ≤ c) ∧ hvDef.inflLimit A () ![g] ∧
        ρs true (j3 w (Fin.append ![dm, g] j) p) := by
  let := sStr ρs
  have := isExpansionOn_ιS ρs
  have hreal : ∀ x : AccV → A,
      Formula.Realize ((ιS.onFormula (cF acOut ![Sum.inr (Sum.inl 0)] ⊓
          (maxF (Sum.inr (Sum.inl 1)) ⊓
            minTupF fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) ⊓
          hAt (Sum.inr (Sum.inl 0))) ⊓
        rowAt (fun k => Sum.inr (Sum.inr (Sum.inl k)))
          (Fin.append ![Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0)]
            fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
          fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))
        (Sum.elim (default : Empty → A) x) ↔
      RelMap acOut ![x (Sum.inl 0)] ∧ (∀ a : A, a ≤ x (Sum.inl 1)) ∧
        (∀ c : Lex (Fin 6 → A), toLex (fun k => x (Sum.inr (Sum.inr (Sum.inl k)))) ≤ c) ∧
        hvDef.inflLimit A () ![x (Sum.inl 0)] ∧
        ρs true (j3 (fun k => x (Sum.inr (Sum.inl k)))
          (Fin.append ![x (Sum.inl 1), x (Sum.inl 0)]
            fun k => x (Sum.inr (Sum.inr (Sum.inl k))))
          fun k => x (Sum.inr (Sum.inr (Sum.inr k)))) := by
    intro x
    have hrow := @Digits.realize_rowAt (PM.sum hvDef.B.lang) 8 (2 + 6) 6 (Empty ⊕ AccV) A
      (ctxStr hvDef A) ρs (fun k => Sum.inr (Sum.inr (Sum.inl k)))
      (Fin.append ![Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0)]
        fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
      (fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))) (Sum.elim default x)
    rw [Formula.realize_inf, Formula.realize_inf, LHom.realize_onFormula, Formula.realize_inf,
      Formula.realize_inf, realize_cF, comp_vec1, realize_maxF, realize_minTupF, ← tup_isBot_iff,
      hrow, and_assoc, and_assoc, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
    · refine Formula.realize_rel.trans ?_
      exact iff_of_eq (congrArg _ (funext fun k => by fin_cases k; rfl))
    · refine iff_of_eq (congrArg (fun y => ρs true (j3 _ y _)) ?_)
      refine (Digits.comp_append _ _ _).trans ?_
      congr 1
      funext k
      fin_cases k <;> rfl
  rw [accRowS, Formula.realize_iExs]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, _, _, _, _, (hreal x).mp hx⟩
  · rintro ⟨g, dm, w, j, p, h⟩
    exact ⟨Sum.elim ![g, dm] (Sum.elim w (Sum.elim j p)), (hreal _).mpr h⟩

end Sem

/-! ### The rows of the sweep -/

section Limit

variable {A : Type} [Language.arithCircuit.Structure A] [pitB.lang.Structure A]
  [LinearOrder A] [Finite A] [Nonempty A]

omit [Language.arithCircuit.Structure A] [Nonempty A] in
/-- The bounds the rows need, on two elements or more. -/
private theorem bounds (h2 : 2 ≤ Nat.card A) :
    (∀ w : Fin 8 → A, 3 * (uOf w + 1) ≤ 2 ^ Nat.card (Lex (Fin 6 → A))) ∧
      ∀ g : A, xOf g < 2 ^ Nat.card (Lex (Fin 6 → A)) := by
  set n := Nat.card A with hn
  have h56 : n ^ 5 + 2 ≤ n ^ 6 := by
    have h5 : 2 ≤ n ^ 5 := le_trans h2 (Nat.le_self_pow (by norm_num) n)
    calc n ^ 5 + 2 ≤ 2 * n ^ 5 := by omega
      _ ≤ n * n ^ 5 := Nat.mul_le_mul_right _ h2
      _ = n ^ 6 := by ring
  have hP : 4 * 2 ^ (n ^ 5) ≤ 2 ^ (n ^ 6) := by
    rw [show 4 * 2 ^ (n ^ 5) = 2 ^ (n ^ 5 + 2) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) h56
  rw [card_lex_fin]
  refine ⟨fun w => ?_, fun g => ?_⟩
  · have hu : uOf w + 1 ≤ 2 ^ (n ^ 5) := by
      have := uOf_lt w
      rw [card_lex_fin] at this
      exact this
    calc 3 * (uOf w + 1) ≤ 3 * 2 ^ (n ^ 5) := Nat.mul_le_mul_left 3 hu
      _ ≤ 4 * 2 ^ (n ^ 5) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ (n ^ 6) := hP
  · have := xOf_lt g
    rw [card_lex_fin] at this
    exact lt_of_lt_of_le this (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hP)

/-- **The rows of the residue sweep**, on a well-formed circuit of two gates
or more. -/
theorem inflLimit_resSweep (hwf : WellFormed A) (h2 : 2 ≤ Nat.card A) (w : Fin 8 → A)
    (i : Fin (2 + 6) → A) (p : Fin 6 → A) :
    @StepDef.inflLimit _ resSweep A (ctxStr hvDef A) true (j3 w i p) ↔
      tupBits (rowVal xOf (uOf w + 1) i) p := by
  obtain ⟨h3, hx⟩ := bounds h2
  have key := @inflLimit_sweep (PM.sum hvDef.B.lang) 8 (2 + 6) 6 A (ctxStr hvDef A)
    (Lex (Fin 2 → A) ×ₗ (Lex (Fin 6 → A))ᵒᵈ) _ _ prodIx
    (prodBotF hvDef 2 6) (prodCovF hvDef 2 6) rowTheta realize_prodBotF realize_prodCovF
    (fun w c R p => rowPhi xOf (uOf w + 1) (prodIx.symm c) (fun i₀ => R (prodIx i₀)) p)
    (fun w c => tupBits (rowVal xOf (uOf w + 1) (prodIx.symm c)))
    (by
      intro w c R hR
      refine rowPhi_eq hwf (Nat.succ_pos _) (h3 w) hx _ _ fun i₀ h => ?_
      rw [Equiv.apply_symm_apply] at h
      rw [hR (prodIx i₀) h, Equiv.symm_apply_apply])
    (fun ρ w i p => by
      simp only [Equiv.symm_apply_apply]
      exact realize_rowTheta ρ w i p)
    w i p
  rw [Equiv.symm_apply_apply] at key
  exact key

end Limit

/-! ### What the verifier accepts -/

section Accepts

variable (A : Type) [Language.arithCircuit.Structure A] [pitB.lang.Structure A] [LinearOrder A]
  [Finite A]

/-- **The acceptance condition**: a well-formed circuit, with, on two gates or
more, an output with a value whose residue modulo some modulus is not zero,
and on one gate an output that is an input. -/
def Accepts : Prop :=
  WellFormed A ∧
    (1 < Nat.card A → ∃ g : A, RelMap acOut ![g] ∧ HasVal (Nat.card A - 1) g ∧
      ∃ w : Fin 8 → A, resAt xOf (uOf w + 1) (Nat.card A - 1) g ≠ 0) ∧
    (¬1 < Nat.card A → ∃ g : A, RelMap acOut ![g] ∧ IsLeaf g)

variable {A} [Nonempty A]

/-- **The verifier decides the acceptance condition.** -/
theorem ifpHolds_pitDef : pitDef.IFPHolds A ↔ Accepts A := by
  rw [pitDef, StepDef.ifpHolds_stratify]
  change @Formula.Realize _ A (sStr (@StepDef.inflLimit _ resSweep A (ctxStr hvDef A))) _ accS
    default ↔ _
  set ρs := @StepDef.inflLimit _ resSweep A (ctxStr hvDef A) with hρs
  let := sStr ρs
  have := isExpansionOn_ιS ρs
  rw [accS, Formula.realize_inf, Formula.realize_inf, Formula.realize_imp, Formula.realize_imp,
    Formula.realize_not, LHom.realize_onFormula, LHom.realize_onFormula,
    LHom.realize_onFormula, realize_wfS, realize_twoS, realize_leafS, realize_accRowS, Accepts]
  refine ⟨fun ⟨hwf, h1, h2⟩ => ⟨hwf, fun hn => ?_, h2⟩,
    fun ⟨hwf, h1, h2⟩ => ⟨hwf, fun hn => ?_, h2⟩⟩
  all_goals
    have hrow : ∀ (g dm : A) (w : Fin 8 → A) (j : Fin 6 → A), (∀ a : A, a ≤ dm) →
        (∀ c : Lex (Fin 6 → A), toLex j ≤ c) →
        ((∃ p, ρs true (j3 w (Fin.append ![dm, g] j) p)) ↔
          resAt xOf (uOf w + 1) (Nat.card A - 1) g ≠ 0) := by
      intro g dm w j hdm hj
      obtain ⟨h3, -⟩ := bounds (A := A) hn
      have hv : rowVal xOf (uOf w + 1) (Fin.append ![dm, g] j) =
          resAt xOf (uOf w + 1) (Nat.card A - 1) g := by
        rw [rowVal, stg, gat, ut_append, jt_append]
        change hornerRes xOf (uOf w + 1) (orank dm) g (orank (toLex j)) = _
        rw [orank_isTop hdm, orank_eq_zero hj, hornerRes_zero]
      simp only [hρs, inflLimit_resSweep hwf hn]
      rw [hv, exists_tupBits_iff]
      exact lt_of_lt_of_le (resAt_lt (Nat.succ_pos _) _ _)
        (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (h3 w))
    have hhv : ∀ g : A, hvDef.inflLimit A () ![g] ↔ HasVal (Nat.card A - 1) g :=
      fun g => hvDef_inflLimit ![g]
  · obtain ⟨g, dm, w, j, p, hout, hdm, hj, hv, hr⟩ := h1 hn
    exact ⟨g, hout, (hhv g).mp hv, w, (hrow g dm w j hdm hj).mp ⟨p, hr⟩⟩
  · obtain ⟨g, hout, hv, w, hw⟩ := h1 hn
    obtain ⟨dm, hdm⟩ := Finite.exists_max (id : A → A)
    obtain ⟨j, hj⟩ := Finite.exists_min (id : Lex (Fin 6 → A) → Lex (Fin 6 → A))
    obtain ⟨p, hp⟩ := (hrow g dm w (ofLex j) hdm hj).mpr hw
    exact ⟨g, dm, w, ofLex j, p, hout, hdm, hj, (hhv g).mpr hv, hp⟩

end Accepts

end Pit

end DescriptiveComplexity
