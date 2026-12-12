/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.MatrixSweep
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.SumSweep
import all DescriptiveComplexity.OrderWalk

/-!
# The right-hand sides of the stages, as a sweep

The second induction of the solver: over a tower that also computes the
matrix sweep (`DescriptiveComplexity.Solve.exists_ext_matrix`), a sweep along
the `s`-tuples whose row at `K` and at a prime is the graph of the right-hand
side of the stage after column `K`
(`DescriptiveComplexity.Solve.exists_ext_rhs`). The pivots and multipliers are
read in the matrix sweep, now a relation of the tower; the column the stage
transforms is the row before, or the residues of the right-hand side at the
first tuple.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Solve

open FirstOrder Language Structure Digits GaussJordan

variable {K : Language.{0, 0}} {s ℓ : ℕ} {S : Sys K s} {e : StepDef (K.sum Language.order)}

/-- The relations of the tower, in an extension of it. -/
def Rels.ext (Rl : Rels S e ℓ) {e' : StepDef (K.sum Language.order)} (x : e.Ext e') :
    Rels S e' ℓ where
  pr := x.sym Rl.pr
  resA := x.sym Rl.resA
  resY := x.sym Rl.resY
  add := x.sym Rl.add
  mul := x.sym Rl.mul
  inv := x.sym Rl.inv
  pr_c := Rl.pr_c.ext x
  resA_c := Rl.resA_c.ext x
  resY_c := Rl.resY_c.ext x
  add_c := Rl.add_c.ext x
  mul_c := Rl.mul_c.ext x
  inv_c := Rl.inv_c.ext x

variable (Rl : Rels S e ℓ) (jM : e.B.lang.Relations (ℓ + s + (s + s + ℓ)))

section Step

variable (A : Type) [K.Structure A] [LinearOrder A]

/-- **The right-hand side of the stage before column `K`**, at the prime
`P`: the residues of the right-hand side at the first tuple, and otherwise the
row `R` of the tuple `K` covers. -/
def prevY (R : (Fin s → A) → (Fin (s + ℓ) → A) → Prop) (P : Fin ℓ → A) (K I : Fin s → A)
    (U : Fin ℓ → A) : Prop :=
  ((∀ c : Lex (Fin s → A), toLex K ≤ c) ∧ relAt e Rl.resY A (Fin.append (Fin.append P I) U)) ∨
    ∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex K ∧ R K₀ (Fin.append I U)

/-- The rows of the matrix sweep, at a prime. -/
def mRows (P : Fin ℓ → A) : (Fin s → A) → (Fin (s + s + ℓ) → A) → Prop :=
  fun K₀ q => relAt e jM A (Fin.append (Fin.append P K₀) q)

/-- **The row of the sweep at `K`**, at the prime `P`: the entry `I` of the
right-hand side after column `K`. -/
def thetaR (R : (Fin s → A) → (Fin (s + ℓ) → A) → Prop) (P : Fin ℓ → A) (K I : Fin s → A)
    (V : Fin ℓ → A) : Prop :=
  relAt e Rl.pr A P ∧
    NewP (fun I' J' U => prevM Rl A (mRows jM A P) P K (ofLex I') (ofLex J') U)
      (fun I' U => prevY Rl A R P K (ofLex I') U)
      (fun U => ¬∀ c : Lex (Fin ℓ → A), toLex U ≤ c)
      (fun X Y => relAt e Rl.inv A (Fin.append (Fin.append P X) Y))
      (fun X Y Z => relAt e Rl.mul A (Fin.append (Fin.append (Fin.append P X) Y) Z))
      (fun X Y Z => relAt e Rl.add A (Fin.append (Fin.append (Fin.append P X) Y) Z))
      (toLex K) (toLex I) V

end Step

/-- The vocabulary of the step of the right-hand side sweep. -/
abbrev rBlock (s ℓ : ℕ) : SOBlock := sweepBlock ℓ s (s + ℓ)

/-- The parameters of the shape of the right-hand side sweep. The context is
the prime and the stage. -/
noncomputable def shapeR : ShapeDefs SwEnv.A (SwEnv.strOf (e := e) (B := rBlock s ℓ))
    (Fin ℓ ⊕ Fin s) s ℓ where
  prev x c I J U := prevM Rl x.A (mRows jM x.A (c ∘ Sum.inl)) (c ∘ Sum.inl) (c ∘ Sum.inr) I J U
  col x c I U := prevY Rl x.A (fun K₀ q => x.ρ true (j3 (c ∘ Sum.inl) K₀ q)) (c ∘ Sum.inl)
    (c ∘ Sum.inr) I U
  nz _ _ U := ¬∀ c, toLex U ≤ c
  inv x c X Y := relAt e Rl.inv x.A (Fin.append (Fin.append (c ∘ Sum.inl) X) Y)
  mul x c X Y Z := relAt e Rl.mul x.A (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) X) Y) Z)
  add x c X Y Z := relAt e Rl.add x.A (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) X) Y) Z)
  prev_def c is js us := by
    refine ((SwEnv.defines_bot (c ∘ Sum.inr)).and
      ((SwEnv.defines_relAt Rl.resA
        (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) is) js) us)).congr fun x v => ?_)).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c ∘ Sum.inr)).and
        ((SwEnv.defines_relAt jM (Fin.append (Fin.append (Sum.inl ∘ c ∘ Sum.inl) Sum.inr)
          (Fin.append (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ js)) (Sum.inl ∘ us)))).congr
          fun x v => ?_))))
    · simp only [comp_append]
      rfl
    · simp only [mRows, comp_append]
      rfl
  col_def c is us := by
    refine ((SwEnv.defines_bot (c ∘ Sum.inr)).and
      ((SwEnv.defines_relAt Rl.resY
        (Fin.append (Fin.append (c ∘ Sum.inl) is) us)).congr fun x v => ?_)).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c ∘ Sum.inr)).and
        ((SwEnv.defines_row (Sum.inl ∘ c ∘ Sum.inl) Sum.inr
          (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ us))).congr fun x v => ?_))))
    · simp only [comp_append]
      rfl
    · simp only [comp_append]
      rfl
  nz_def _ us := (SwEnv.defines_bot us).not
  inv_def c xs ys := (SwEnv.defines_relAt Rl.inv
    (Fin.append (Fin.append (c ∘ Sum.inl) xs) ys)).congr fun x v => by
      simp only [comp_append]
      rfl
  mul_def c xs ys zs := (SwEnv.defines_relAt Rl.mul
    (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) xs) ys) zs)).congr fun x v => by
      simp only [comp_append]
      rfl
  add_def c xs ys zs := (SwEnv.defines_relAt Rl.add
    (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) xs) ys) zs)).congr fun x v => by
      simp only [comp_append]
      rfl
  le_def xs ys := SwEnv.defines_lexLe xs ys

/-! ### The formula of the step -/

section Theta

/-- The variables of the step: the prime, the stage, and the position. -/
abbrev TVr (s ℓ : ℕ) : Type := (Fin ℓ ⊕ Fin s) ⊕ Fin (s + ℓ)

/-- The prime. -/
def selPr : Fin ℓ → TVr s ℓ := fun k => Sum.inl (Sum.inl k)

/-- The stage. -/
def selKr : Fin s → TVr s ℓ := fun k => Sum.inl (Sum.inr k)

/-- The row. -/
def selIr : Fin s → TVr s ℓ := fun k => Sum.inr (Fin.castAdd ℓ k)

/-- The value. -/
def selVr : Fin ℓ → TVr s ℓ := fun k => Sum.inr (Fin.natAdd s k)

theorem defines_thetaR :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := rBlock s ℓ)) fun x v =>
      thetaR Rl jM x.A (fun K₀ q => x.ρ true (j3 (v ∘ selPr) K₀ q)) (v ∘ selPr) (v ∘ selKr)
        (v ∘ selIr) (v ∘ selVr) :=
  (SwEnv.defines_relAt Rl.pr selPr).and
    ((shapeR Rl jM).defines_newP (Sum.elim selPr selKr) selKr selIr selVr)

/-- The formula of the step of the right-hand side sweep. -/
noncomputable def thetaRF :
    (((K.sum Language.order).sum e.B.lang).sum (rBlock s ℓ).lang).Formula (TVr s ℓ) :=
  (defines_thetaR Rl jM).choose

end Theta

/-! ### The sweep -/

variable (S) in
/-- **The rows of the right-hand side sweep**: at the prime `P`, the stage `K`
and the position `(I, V)`, the entry `I` of the right-hand side after column
`K` is the residue `V`. -/
def rowR : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin (ℓ + s + (s + ℓ)) → A) → Prop :=
  fun A _ _ x => ∃ _ : Finite A, GraphR S A (sl1 (sl1 x)) (orank (toLex (sl2 (sl1 x))) + 1)
    (sl1 (sl2 x)) (sl2 (sl2 x))

section Sweep

variable (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The right-hand side before column `K`, read on the rows when they are
right below `K`. -/
theorem prevY_iff {P : Fin ℓ → A} (hP : PrS A P) (K : Lex (Fin s → A))
    (R : Lex (Fin s → A) → (Fin (s + ℓ) → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p => GraphR S A P (orank K' + 1) (sl1 p) (sl2 p))
    (I : Fin s → A) (U : Fin ℓ → A) :
    prevY Rl A (fun K₀ q => R (toLex K₀) q) P (ofLex K) I U ↔ rk U < rk P ∧
      (rk U : ZMod (rk P)) = (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ (orank K)).r
        (ixOf A s (toLex I)) := by
  unfold prevY
  by_cases hb : ∀ c : Lex (Fin s → A), K ≤ c
  · have h0 : orank K = 0 := orank_eq_zero hb
    have hno : ¬∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex (ofLex K) ∧
        R (toLex K₀) (Fin.append I U) :=
      fun ⟨K₀, hc, _⟩ => absurd (hb (toLex K₀)) (not_le.mpr hc.lt)
    rw [or_iff_left hno, and_iff_right (show ∀ c, toLex (ofLex K) ≤ c from hb), Rl.resY_iff, h0]
    exact resYS_iff S hP I U
  · obtain ⟨K₀, hK₀⟩ := exists_covBy_of_not_min hb
    have hfirst : ¬((∀ c : Lex (Fin s → A), toLex (ofLex K) ≤ c) ∧
        relAt e Rl.resY A (Fin.append (Fin.append P I) U)) := fun h => hb h.1
    rw [or_iff_right hfirst]
    have hrow : ∀ K₁ : Fin s → A, toLex K₁ ⋖ K →
        (R (toLex K₁) (Fin.append I U) ↔ rk U < rk P ∧
          (rk U : ZMod (rk P)) = (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ (orank K)).r
            (ixOf A s (toLex I))) := by
      intro K₁ hc
      rw [hR _ hc.lt, orank_covBy hc]
      simp only [sl1_append, sl2_append]
      exact graphR_iff S hP _ I U
    constructor
    · rintro ⟨K₁, hc, h⟩
      exact (hrow K₁ hc).mp h
    · intro h
      exact ⟨ofLex K₀, hK₀, (hrow (ofLex K₀) hK₀).mpr h⟩

variable {jM} in
/-- **The step computes the next stage**, when the rows below are right. -/
private theorem thetaR_eq (hjM : e.Computes jM (rowM S)) (P : Fin ℓ → A) (K : Lex (Fin s → A))
    (R : Lex (Fin s → A) → (Fin (s + ℓ) → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p => GraphR S A P (orank K' + 1) (sl1 p) (sl2 p)) :
    (fun p => thetaR Rl jM A (fun K₀ q => R (toLex K₀) q) P (ofLex K) (sl1 p) (sl2 p)) =
      fun p => GraphR S A P (orank K + 1) (sl1 p) (sl2 p) := by
  funext p
  refine propext ?_
  unfold thetaR
  rw [Rl.pr_iff]
  by_cases hP : PrS A P
  · rw [and_iff_right hP, graphR_iff S hP]
    let : Fact (rk P).Prime := ⟨hP.2⟩
    have hn : orank K < size (s := s) A := orank_lt_card' K
    have hM : ∀ K', K' < K → (fun q => mRows jM A P (ofLex K') q) = fun q =>
        GraphM S A P (orank K' + 1) (sl1 (sl1 q)) (sl2 (sl1 q)) (sl2 q) := by
      intro K' _
      funext q
      refine propext ((hjM A _).trans ?_)
      simp only [rowM, sl1_append, sl2_append]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩
    have hG := graphs_of (s := s) hP (M := (stage S A (rk P) (orank K)).M)
      (c := (stage S A (rk P) (orank K)).r)
      (Prev := fun I' J' U => prevM Rl A (mRows jM A P) P (ofLex K) (ofLex I') (ofLex J') U)
      (Col := fun I' U => prevY Rl A (fun K₀ q => R (toLex K₀) q) P (ofLex K) (ofLex I') U)
      (fun I' J' U => prevM_iff Rl A hP K (fun K' q => mRows jM A P (ofLex K') q) hM
        (ofLex I') (ofLex J') U)
      (fun I' U => prevY_iff Rl A hP K R hR (ofLex I') U)
      (fun X Y => Rl.inv_iff A P X Y) (fun X Y Z => Rl.mul_iff A P X Y Z)
      (fun X Y Z => Rl.add_iff A P X Y Z)
    rw [hG.newP_iff]
    have hix : ixOf A s K = ⟨orank K, hn⟩ := Fin.ext rfl
    simp only [stage]
    rw [runT_succ_r _ _ hn, ← hix]
    rfl
  · exact iff_of_false (fun h => hP h.1) fun ⟨h, _⟩ => hP h

end Sweep

/-- **The right-hand side sweep**: an extension of a tower that computes the
matrix sweep computes, at every prime, stage and position, whether the entry
of the right-hand side after the stage is the residue at the position. -/
theorem exists_ext_rhs (Rl : Rels S e ℓ) {jM : e.B.lang.Relations (ℓ + s + (s + s + ℓ))}
    (hjM : e.Computes jM (rowM S)) :
    ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e')
      (j : e'.B.lang.Relations (ℓ + s + (s + ℓ))), e'.Computes j (rowR S) := by
  refine exists_ext_of_sweep e (lexBotF e s) (lexCovF e s) (thetaRF Rl jM) (rowR S)
    fun A _ _ _ _ w i p => ?_
  have key := @inflLimit_sweep _ ℓ s (s + ℓ) A (ctxStr e A) (Lex (Fin s → A)) _ _ toLex
    (lexBotF e s) (lexCovF e s) (thetaRF Rl jM) realize_lexBotF realize_lexCovF
    (fun w K R p => thetaR Rl jM A (fun K₀ q => R (toLex K₀) q) w (ofLex K) (sl1 p) (sl2 p))
    (fun w K p => GraphR S A w (orank K + 1) (sl1 p) (sl2 p))
    (fun w K R hR => thetaR_eq Rl A hjM w K R hR)
    (fun ρ w i p => (defines_thetaR Rl jM).choose_spec ⟨A, ρ⟩ (Sum.elim (Sum.elim w i) p))
    w i p
  refine key.trans ?_
  simp only [rowR, j3, sl1_append, sl2_append]
  exact ⟨fun h => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => h⟩

end Solve

end DescriptiveComplexity
