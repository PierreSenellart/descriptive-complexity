/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.RhsSweep
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.OrderWalk

/-!
# Reading the sweeps of the solver

Once the two sweeps are in the tower, two formulas of the tower finish the
work:

* `DescriptiveComplexity.Solve.goodP`, “every pivot is found at the prime”,
  which holds exactly when the matrix is invertible modulo the prime
  (`DescriptiveComplexity.Solve.goodP_iff`);
* `DescriptiveComplexity.Solve.solP`, the right-hand side of the last stage,
  which is the solution modulo the prime when every pivot was found
  (`DescriptiveComplexity.Solve.solP_iff`).

They are said by formulas over the tower
(`DescriptiveComplexity.Solve.defines_goodP`,
`DescriptiveComplexity.Solve.defines_solP`), through
`DescriptiveComplexity.Defines` over the instances
(`DescriptiveComplexity.Solve.TwEnv`).
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Solve

open FirstOrder Language Structure Digits GaussJordan

variable {K : Language.{0, 0}}

/-- **An instance**, over which the formulas of a tower are read. -/
structure TwEnv (e : StepDef (K.sum Language.order)) : Type 1 where
  /-- The universe. -/
  A : Type
  [str : K.Structure A]
  [ord : LinearOrder A]
  [fin : Finite A]
  [ne : Nonempty A]

attribute [instance] TwEnv.str TwEnv.ord TwEnv.fin TwEnv.ne

namespace TwEnv

variable {e : StepDef (K.sum Language.order)} {α : Type}

/-- The structure a formula of the tower is read in. -/
@[instance_reducible]
noncomputable def strOf (x : TwEnv e) : ((K.sum Language.order).sum e.B.lang).Structure x.A :=
  ctxStr e x.A

theorem defines_relAt {r : ℕ} (j : e.B.lang.Relations r) (xs : Fin r → α) :
    Defines TwEnv.A (strOf (e := e)) fun x v => relAt e j x.A (v ∘ xs) :=
  ⟨ctxAt j xs, fun _ _ => Iff.rfl⟩

theorem defines_base (φ : (K.sum Language.order).Formula α) :
    Defines TwEnv.A (strOf (e := e)) fun _ v => φ.Realize v := by
  refine ⟨LHom.sumInl.onFormula φ, fun x v => ?_⟩
  let := e.B.structure (e.inflLimit x.A)
  exact LHom.realize_onFormula _ φ

theorem defines_lexLe {n : ℕ} (xs ys : Fin n → α) :
    Defines TwEnv.A (strOf (e := e)) fun x (v : α → x.A) => toLex (v ∘ xs) ≤ toLex (v ∘ ys) :=
  (defines_base (lexSelLeF xs ys)).congr fun _ _ => (realize_lexSelLeF xs ys).symm

theorem defines_bot {n : ℕ} (xs : Fin n → α) :
    Defines TwEnv.A (strOf (e := e)) fun x (v : α → x.A) =>
      ∀ c : Lex (Fin n → x.A), toLex (v ∘ xs) ≤ c :=
  (defines_base (minTupF xs)).congr fun _ _ => tup_isBot_iff.trans (realize_minTupF xs).symm

theorem defines_top {n : ℕ} (xs : Fin n → α) :
    Defines TwEnv.A (strOf (e := e)) fun x (v : α → x.A) =>
      ∀ c : Lex (Fin n → x.A), c ≤ toLex (v ∘ xs) :=
  (defines_base (maxTupF xs)).congr fun _ _ => tup_isTop_iff.trans (realize_maxTupF xs).symm

theorem defines_covBy {n : ℕ} (xs ys : Fin n → α) :
    Defines TwEnv.A (strOf (e := e)) fun x (v : α → x.A) => toLex (v ∘ xs) ⋖ toLex (v ∘ ys) :=
  (defines_base (succTupF xs ys)).congr fun _ _ =>
    tupSucc_iff_covBy.symm.trans (realize_succTupF xs ys).symm

end TwEnv

variable {s ℓ : ℕ} {S : Sys K s} {e : StepDef (K.sum Language.order)} (Rl : Rels S e ℓ)
  (jM : e.B.lang.Relations (ℓ + s + (s + s + ℓ))) (jR : e.B.lang.Relations (ℓ + s + (s + ℓ)))

section Preds

variable (A : Type) [K.Structure A] [LinearOrder A]

/-- **Every pivot is found at the prime `P`**: at every stage `K`, some row
from `K` on has a nonzero entry in column `K`. -/
def goodP (P : Fin ℓ → A) : Prop :=
  ∀ K : Fin s → A, ∃ I : Fin s → A, toLex K ≤ toLex I ∧
    ∃ U : Fin ℓ → A, prevM Rl A (mRows jM A P) P K I K U ∧ ¬∀ c : Lex (Fin ℓ → A), toLex U ≤ c

/-- **The right-hand side of the last stage**, at the prime `P`. -/
def solP (P : Fin ℓ → A) (J : Fin s → A) (V : Fin ℓ → A) : Prop :=
  ∃ K : Fin s → A, (∀ c : Lex (Fin s → A), c ≤ toLex K) ∧
    relAt e jR A (Fin.append (Fin.append P K) (Fin.append J V))

end Preds

/-- The matrix before a stage is said by one formula, its rows read in the
tower. -/
private theorem defines_prevM {α : Type} (ps : Fin ℓ → α) (ks is js : Fin s → α)
    (us : Fin ℓ → α) :
    Defines TwEnv.A (TwEnv.strOf (e := e)) fun x v =>
      prevM Rl x.A (mRows jM x.A (v ∘ ps)) (v ∘ ps) (v ∘ ks) (v ∘ is) (v ∘ js) (v ∘ us) := by
  refine ((TwEnv.defines_bot ks).and
    ((TwEnv.defines_relAt Rl.resA
      (Fin.append (Fin.append (Fin.append ps is) js) us)).congr fun x v => ?_)).or
    (Defines.exT (((TwEnv.defines_covBy Sum.inr (Sum.inl ∘ ks)).and
      ((TwEnv.defines_relAt jM (Fin.append (Fin.append (Sum.inl ∘ ps) Sum.inr)
        (Fin.append (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ js)) (Sum.inl ∘ us)))).congr
        fun x v => ?_))))
  · simp only [comp_append]
  · simp only [mRows, comp_append]
    rfl

theorem defines_goodP {α : Type} (ps : Fin ℓ → α) :
    Defines TwEnv.A (TwEnv.strOf (e := e)) fun x v => goodP Rl jM x.A (v ∘ ps) := by
  unfold goodP
  exact Defines.allT (Defines.exT ((TwEnv.defines_lexLe _ _).and (Defines.exT
    ((defines_prevM Rl jM (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ ps) (Sum.inl ∘ Sum.inl ∘ Sum.inr)
      (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl ∘ Sum.inr) Sum.inr).and
        (TwEnv.defines_bot Sum.inr).not))))

theorem defines_solP {α : Type} (ps : Fin ℓ → α) (js : Fin s → α) (vs : Fin ℓ → α) :
    Defines TwEnv.A (TwEnv.strOf (e := e)) fun x v => solP jR x.A (v ∘ ps) (v ∘ js) (v ∘ vs) := by
  unfold solP
  refine Defines.exT ((TwEnv.defines_top Sum.inr).and ((TwEnv.defines_relAt jR
    (Fin.append (Fin.append (Sum.inl ∘ ps) Sum.inr)
      (Fin.append (Sum.inl ∘ js) (Sum.inl ∘ vs)))).congr fun x v => ?_))
  simp only [comp_append]
  rfl

/-! ### What the two formulas say -/

section Sem

variable {Rl jM jR} {A : Type} [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- A pivot exists exactly when some entry on or below the diagonal of its
column is nonzero. -/
theorem pivot_isSome_iff {F : Type} [Field F] {N : ℕ} (M : Matrix (Fin N) (Fin N) F)
    (k : Fin N) : (pivot M k).isSome ↔ ∃ i, k ≤ i ∧ M i k ≠ 0 := by
  rw [Option.isSome_iff_ne_none, Ne, pivot_eq_none_iff]
  push Not
  rfl

/-- The rows the matrix sweep computes, at a prime. -/
theorem mRows_eq (hjM : e.Computes jM (rowM S)) (P : Fin ℓ → A) :
    mRows jM A P = fun K₀ q => (fun K' (q : Fin (s + s + ℓ) → A) =>
      GraphM S A P (orank K' + 1) (sl1 (sl1 q)) (sl2 (sl1 q)) (sl2 q)) (toLex K₀) q := by
  funext K₀ q
  refine propext ((hjM A _).trans ?_)
  simp only [rowM, sl1_append, sl2_append]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩

omit [Nonempty A] in
/-- A nonzero residue, as a tuple: some tuple below the prime codes it and is
not the least one. -/
private theorem exists_code_ne_zero {P : Fin ℓ → A} (hP : PrS A P) (x : ZMod (rk P)) :
    (∃ U : Fin ℓ → A, (rk U < rk P ∧ (rk U : ZMod (rk P)) = x) ∧
      ¬∀ c : Lex (Fin ℓ → A), toLex U ≤ c) ↔ x ≠ 0 := by
  have : Fact (rk P).Prime := ⟨hP.2⟩
  constructor
  · rintro ⟨U, ⟨hU, rfl⟩, hb⟩
    exact (not_bot_iff hU).mp hb
  · intro hx
    obtain ⟨U, hU⟩ := exists_rk_eq (A := A) (n := ℓ)
      (lt_trans (ZMod.val_lt x) (rk_lt P))
    have hv : rk U < rk P ∧ (rk U : ZMod (rk P)) = x := (valid_z_iff hP).mpr hU
    exact ⟨U, hv, (not_bot_iff hv.1).mpr (hv.2 ▸ hx)⟩

/-- **The first formula says that every pivot is found**, i.e., that the
elimination modulo the prime goes through. -/
theorem goodP_iff (hjM : e.Computes jM (rowM S)) {P : Fin ℓ → A} (hP : PrS A P) :
    goodP Rl jM A P ↔ (@run (ZMod (rk P)) (@ZMod.instField _ ⟨hP.2⟩) _
      (aMat S A (rk P)) (yVec S A (rk P)) (size (s := s) A)).isSome := by
  let : Fact (rk P).Prime := ⟨hP.2⟩
  have hstep : ∀ K : Fin s → A, (∃ I : Fin s → A, toLex K ≤ toLex I ∧
      ∃ U : Fin ℓ → A, prevM Rl A (mRows jM A P) P K I K U ∧
        ¬∀ c : Lex (Fin ℓ → A), toLex U ≤ c) ↔
      ∃ I : Fin s → A, toLex K ≤ toLex I ∧ (stage S A (rk P) (orank (toLex K))).M
        (ixOf A s (toLex I)) (ixOf A s (toLex K)) ≠ 0 := by
    intro K
    refine exists_congr fun I => and_congr_right fun _ => ?_
    rw [mRows_eq hjM]
    exact (exists_congr fun U => and_congr_left fun _ => prevM_iff Rl A hP (toLex K)
      (fun K' (q : Fin (s + s + ℓ) → A) =>
        GraphM S A P (orank K' + 1) (sl1 (sl1 q)) (sl2 (sl1 q)) (sl2 q))
      (fun _ _ => rfl) I K U).trans (exists_code_ne_zero hP _)
  have key : goodP Rl jM A P ↔ ∀ j (h : j < size (s := s) A), j < size (s := s) A →
      (pivot (stage S A (rk P) j).M ⟨j, h⟩).isSome := by
    rw [goodP]
    simp only [hstep, pivot_isSome_iff]
    constructor
    · intro h j hj _
      obtain ⟨I, hKI, hI⟩ := h (ofLex ((ixOf A s).symm ⟨j, hj⟩))
      refine ⟨ixOf A s (toLex I), ?_, ?_⟩
      · have := (ixOf A s).monotone hKI
        simpa using this
      · have e1 : ixOf A s (toLex (ofLex ((ixOf A s).symm ⟨j, hj⟩))) = ⟨j, hj⟩ :=
          OrderIso.apply_symm_apply _ _
        have e2 : orank (toLex (ofLex ((ixOf A s).symm ⟨j, hj⟩))) = j := congrArg Fin.val e1
        rw [e2, e1] at hI
        exact hI
    · intro h K
      obtain ⟨i, hi, hne⟩ := h (ixOf A s (toLex K)) (ixOf A s (toLex K)).isLt
        (ixOf A s (toLex K)).isLt
      refine ⟨ofLex ((ixOf A s).symm i), ?_, ?_⟩
      · exact (ixOf A s).le_symm_apply.mpr hi
      · rw [show toLex (ofLex ((ixOf A s).symm i)) = (ixOf A s).symm i from rfl,
          OrderIso.apply_symm_apply]
        exact hne
  rw [run_eq, key]
  split_ifs with h
  · exact iff_of_true h rfl
  · exact iff_of_false h (by simp)

/-- **The second formula reads the right-hand side of the last stage.** -/
theorem solP_iff (hjR : e.Computes jR (rowR S)) {P : Fin ℓ → A} (hP : PrS A P)
    (J : Fin s → A) (V : Fin ℓ → A) :
    solP jR A P J V ↔ rk V < rk P ∧ (rk V : ZMod (rk P)) =
      (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ (size (s := s) A)).r (ixOf A s (toLex J)) := by
  have hrow : ∀ K : Fin s → A, (∀ c : Lex (Fin s → A), c ≤ toLex K) →
      (relAt e jR A (Fin.append (Fin.append P K) (Fin.append J V)) ↔
        rk V < rk P ∧ (rk V : ZMod (rk P)) =
          (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ (size (s := s) A)).r (ixOf A s (toLex J))) := by
    intro K hK
    refine (hjR A _).trans ?_
    simp only [rowR, sl1_append, sl2_append]
    have hN : orank (toLex K) + 1 = size (s := s) A := by
      have h1 := orank_isTop hK
      have h2 : 0 < Nat.card (Lex (Fin s → A)) := Nat.card_pos
      unfold size
      omega
    rw [hN, ← graphR_iff S hP]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩
  obtain ⟨K, hK⟩ := Finite.exists_max (id : Lex (Fin s → A) → Lex (Fin s → A))
  constructor
  · rintro ⟨K', hK', h⟩
    exact (hrow K' hK').mp h
  · intro h
    exact ⟨ofLex K, hK, (hrow (ofLex K) hK).mpr h⟩

end Sem

end Solve

end DescriptiveComplexity
