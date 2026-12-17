/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.Stages
public import DescriptiveComplexity.Counting.Solve.Shape
public import DescriptiveComplexity.Counting.Solve.Env
public import DescriptiveComplexity.Counting.Digits.SumSweep
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.SumSweep
import all DescriptiveComplexity.OrderWalk

/-!
# The matrices of the stages, as a sweep

The first induction of the solver: over a tower that computes the residues of
the system and the arithmetic modulo the primes coded by `ℓ`-tuples
(`DescriptiveComplexity.Solve.Rels`), a sweep along the `s`-tuples `K`, in
lexicographic order, whose row at `K` and at a prime is the graph of the
matrix of the stage after column `K`
(`DescriptiveComplexity.Solve.exists_ext_matrix`). The row of `K` reads the
row before it, or the residues of the matrix at the first tuple, through
`DescriptiveComplexity.Solve.prevM`; its formula is the shape of a stage
(`DescriptiveComplexity.GaussJordan.NewP`), and
`DescriptiveComplexity.GaussJordan.Graphs.newP_iff` is what it computes.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Solve

open FirstOrder Language Structure Digits GaussJordan

variable {A : Type}

/-! ### Tuples in blocks -/

/-- The first block of a tuple. -/
def sl1 {a b : ℕ} (x : Fin (a + b) → A) : Fin a → A := fun k => x (Fin.castAdd b k)

/-- The second block of a tuple. -/
def sl2 {a b : ℕ} (x : Fin (a + b) → A) : Fin b → A := fun k => x (Fin.natAdd a k)

@[simp]
theorem sl1_append {a b : ℕ} (u : Fin a → A) (w : Fin b → A) : sl1 (Fin.append u w) = u :=
  funext fun k => Fin.append_left u w k

@[simp]
theorem sl2_append {a b : ℕ} (u : Fin a → A) (w : Fin b → A) : sl2 (Fin.append u w) = w :=
  funext fun k => Fin.append_right u w k

theorem comp_append {α : Type} {a b : ℕ} (v : α → A) (u : Fin a → α) (w : Fin b → α) :
    v ∘ Fin.append u w = Fin.append (v ∘ u) (v ∘ w) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp

/-! ### The relations of the tower -/

variable {K : Language.{0, 0}} {s ℓ : ℕ}

/-- A relation variable of an induction, read at its limit. -/
def relAt (e : StepDef (K.sum Language.order)) {r : ℕ} (j : e.B.lang.Relations r) (A : Type)
    [K.Structure A] [LinearOrder A] (x : Fin r → A) : Prop :=
  e.inflLimit A j.val fun k => x (Fin.cast j.property k)

theorem SwEnv.defines_relAt {e : StepDef (K.sum Language.order)} {B : SOBlock} {α : Type}
    {r : ℕ} (j : e.B.lang.Relations r) (xs : Fin r → α) :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := B)) fun x v => relAt e j x.A (v ∘ xs) :=
  SwEnv.defines_rel j xs

/-- **What the sweeps of the solver read in the tower**: whether a tuple codes
a prime, the residues of the system, and the arithmetic modulo the prime. -/
structure Rels (S : Sys K s) (e : StepDef (K.sum Language.order)) (ℓ : ℕ) where
  /-- Primality. -/
  pr : e.B.lang.Relations ℓ
  /-- The residues of the matrix. -/
  resA : e.B.lang.Relations (ℓ + s + s + ℓ)
  /-- The residues of the right-hand side. -/
  resY : e.B.lang.Relations (ℓ + s + ℓ)
  /-- Sums. -/
  add : e.B.lang.Relations (ℓ + ℓ + ℓ + ℓ)
  /-- Products. -/
  mul : e.B.lang.Relations (ℓ + ℓ + ℓ + ℓ)
  /-- Inverses. -/
  inv : e.B.lang.Relations (ℓ + ℓ + ℓ)
  pr_c : e.Computes pr fun A _ _ P => PrS A P
  resA_c : e.Computes resA fun A _ _ x =>
    ResAS S A (sl1 (sl1 (sl1 x))) (sl2 (sl1 (sl1 x))) (sl2 (sl1 x)) (sl2 x)
  resY_c : e.Computes resY fun A _ _ x => ResYS S A (sl1 (sl1 x)) (sl2 (sl1 x)) (sl2 x)
  add_c : e.Computes add fun _ _ _ x =>
    AddS (sl1 (sl1 (sl1 x))) (sl2 (sl1 (sl1 x))) (sl2 (sl1 x)) (sl2 x)
  mul_c : e.Computes mul fun _ _ _ x =>
    MulS (sl1 (sl1 (sl1 x))) (sl2 (sl1 (sl1 x))) (sl2 (sl1 x)) (sl2 x)
  inv_c : e.Computes inv fun _ _ _ x => InvS (sl1 (sl1 x)) (sl2 (sl1 x)) (sl2 x)

variable {S : Sys K s} {e : StepDef (K.sum Language.order)} (Rl : Rels S e ℓ)

section Read

variable (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem Rels.pr_iff (P : Fin ℓ → A) : relAt e Rl.pr A P ↔ PrS A P := Rl.pr_c A P

theorem Rels.resA_iff (P : Fin ℓ → A) (I J : Fin s → A) (V : Fin ℓ → A) :
    relAt e Rl.resA A (Fin.append (Fin.append (Fin.append P I) J) V) ↔ ResAS S A P I J V := by
  refine (Rl.resA_c A _).trans ?_
  simp only [sl1_append, sl2_append]

theorem Rels.resY_iff (P : Fin ℓ → A) (I : Fin s → A) (V : Fin ℓ → A) :
    relAt e Rl.resY A (Fin.append (Fin.append P I) V) ↔ ResYS S A P I V := by
  refine (Rl.resY_c A _).trans ?_
  simp only [sl1_append, sl2_append]

theorem Rels.add_iff (P X Y Z : Fin ℓ → A) :
    relAt e Rl.add A (Fin.append (Fin.append (Fin.append P X) Y) Z) ↔ AddS P X Y Z := by
  refine (Rl.add_c A _).trans ?_
  simp only [sl1_append, sl2_append]

theorem Rels.mul_iff (P X Y Z : Fin ℓ → A) :
    relAt e Rl.mul A (Fin.append (Fin.append (Fin.append P X) Y) Z) ↔ MulS P X Y Z := by
  refine (Rl.mul_c A _).trans ?_
  simp only [sl1_append, sl2_append]

theorem Rels.inv_iff (P X Y : Fin ℓ → A) :
    relAt e Rl.inv A (Fin.append (Fin.append P X) Y) ↔ InvS P X Y := by
  refine (Rl.inv_c A _).trans ?_
  simp only [sl1_append, sl2_append]

end Read

/-! ### The step of the sweep -/

section Step

variable (A : Type) [K.Structure A] [LinearOrder A]

/-- **The matrix of the stage before column `K`**, at the prime `P`: the
residues of the matrix at the first tuple, and otherwise the row `R` of the
tuple `K` covers. -/
def prevM (R : (Fin s → A) → (Fin (s + s + ℓ) → A) → Prop) (P : Fin ℓ → A) (K I J : Fin s → A)
    (U : Fin ℓ → A) : Prop :=
  ((∀ c : Lex (Fin s → A), toLex K ≤ c) ∧
      relAt e Rl.resA A (Fin.append (Fin.append (Fin.append P I) J) U)) ∨
    ∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex K ∧ R K₀ (Fin.append (Fin.append I J) U)

/-- **The row of the sweep at `K`**, at the prime `P`: the entry `(I, J)` of
the matrix after column `K`. -/
def thetaM (R : (Fin s → A) → (Fin (s + s + ℓ) → A) → Prop) (P : Fin ℓ → A) (K I J : Fin s → A)
    (V : Fin ℓ → A) : Prop :=
  relAt e Rl.pr A P ∧
    NewP (fun I' J' U => prevM Rl A R P K (ofLex I') (ofLex J') U)
      (fun I' U => prevM Rl A R P K (ofLex I') J U)
      (fun U => ¬∀ c : Lex (Fin ℓ → A), toLex U ≤ c)
      (fun X Y => relAt e Rl.inv A (Fin.append (Fin.append P X) Y))
      (fun X Y Z => relAt e Rl.mul A (Fin.append (Fin.append (Fin.append P X) Y) Z))
      (fun X Y Z => relAt e Rl.add A (Fin.append (Fin.append (Fin.append P X) Y) Z))
      (toLex K) (toLex I) V

end Step

/-- The vocabulary of the step of the matrix sweep. -/
abbrev mBlock (s ℓ : ℕ) : SOBlock := sweepBlock ℓ s (s + s + ℓ)

/-- The parameters of the shape of the matrix sweep, over the instances with
an assignment of the rows. The context is the prime, the stage and the
column. -/
noncomputable def shapeM : ShapeDefs SwEnv.A (SwEnv.strOf (e := e) (B := mBlock s ℓ))
    (Fin ℓ ⊕ (Fin s ⊕ Fin s)) s ℓ where
  prev x c I J U := prevM Rl x.A (fun K₀ q => x.ρ true (j3 (c ∘ Sum.inl) K₀ q)) (c ∘ Sum.inl)
    (c ∘ Sum.inr ∘ Sum.inl) I J U
  col x c I U := prevM Rl x.A (fun K₀ q => x.ρ true (j3 (c ∘ Sum.inl) K₀ q)) (c ∘ Sum.inl)
    (c ∘ Sum.inr ∘ Sum.inl) I (c ∘ Sum.inr ∘ Sum.inr) U
  nz _ _ U := ¬∀ c, toLex U ≤ c
  inv x c X Y := relAt e Rl.inv x.A (Fin.append (Fin.append (c ∘ Sum.inl) X) Y)
  mul x c X Y Z := relAt e Rl.mul x.A (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) X) Y) Z)
  add x c X Y Z := relAt e Rl.add x.A (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) X) Y) Z)
  prev_def c is js us := by
    refine ((SwEnv.defines_bot (c ∘ Sum.inr ∘ Sum.inl)).and
      ((SwEnv.defines_relAt Rl.resA
        (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) is) js) us)).congr fun x v => ?_)).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c ∘ Sum.inr ∘ Sum.inl)).and
        ((SwEnv.defines_row (Sum.inl ∘ c ∘ Sum.inl) Sum.inr
          (Fin.append (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ js)) (Sum.inl ∘ us))).congr
          fun x v => ?_))))
    · simp only [comp_append]
      rfl
    · simp only [comp_append]
      rfl
  col_def c is us := by
    refine ((SwEnv.defines_bot (c ∘ Sum.inr ∘ Sum.inl)).and
      ((SwEnv.defines_relAt Rl.resA
        (Fin.append (Fin.append (Fin.append (c ∘ Sum.inl) is) (c ∘ Sum.inr ∘ Sum.inr)) us)).congr
          fun x v => ?_)).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c ∘ Sum.inr ∘ Sum.inl)).and
        ((SwEnv.defines_row (Sum.inl ∘ c ∘ Sum.inl) Sum.inr
          (Fin.append (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ c ∘ Sum.inr ∘ Sum.inr))
            (Sum.inl ∘ us))).congr fun x v => ?_))))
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
abbrev TV (s ℓ : ℕ) : Type := (Fin ℓ ⊕ Fin s) ⊕ Fin (s + s + ℓ)

/-- The prime. -/
def selP : Fin ℓ → TV s ℓ := fun k => Sum.inl (Sum.inl k)

/-- The stage. -/
def selK : Fin s → TV s ℓ := fun k => Sum.inl (Sum.inr k)

/-- The row. -/
def selI : Fin s → TV s ℓ := fun k => Sum.inr (Fin.castAdd ℓ (Fin.castAdd s k))

/-- The column. -/
def selJ : Fin s → TV s ℓ := fun k => Sum.inr (Fin.castAdd ℓ (Fin.natAdd s k))

/-- The value. -/
def selV : Fin ℓ → TV s ℓ := fun k => Sum.inr (Fin.natAdd (s + s) k)

theorem defines_thetaM :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := mBlock s ℓ)) fun x v =>
      thetaM Rl x.A (fun K₀ q => x.ρ true (j3 (v ∘ selP) K₀ q)) (v ∘ selP) (v ∘ selK)
        (v ∘ selI) (v ∘ selJ) (v ∘ selV) :=
  (SwEnv.defines_relAt Rl.pr selP).and
    ((shapeM Rl).defines_newP (Sum.elim selP (Sum.elim selK selJ)) selK selI selV)

/-- The formula of the step of the matrix sweep. -/
noncomputable def thetaMF :
    (((K.sum Language.order).sum e.B.lang).sum (mBlock s ℓ).lang).Formula (TV s ℓ) :=
  (defines_thetaM Rl).choose

end Theta

/-! ### The sweep -/

variable (S) in
/-- **The rows of the matrix sweep**: at the prime `P`, the stage `K` and the
position `(I, J, V)`, the entry `(I, J)` of the matrix after column `K` is
the residue `V`. -/
def rowM : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin (ℓ + s + (s + s + ℓ)) → A) → Prop :=
  fun A _ _ x => ∃ _ : Finite A, GraphM S A (sl1 (sl1 x)) (orank (toLex (sl2 (sl1 x))) + 1)
    (sl1 (sl1 (sl2 x))) (sl2 (sl1 (sl2 x))) (sl2 (sl2 x))

section Sweep

variable (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The matrix before column `K`, read on the rows when they are right below
`K`. -/
theorem prevM_iff {P : Fin ℓ → A} (hP : PrS A P) (K : Lex (Fin s → A))
    (R : Lex (Fin s → A) → (Fin (s + s + ℓ) → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p =>
      GraphM S A P (orank K' + 1) (sl1 (sl1 p)) (sl2 (sl1 p)) (sl2 p))
    (I J : Fin s → A) (U : Fin ℓ → A) :
    prevM Rl A (fun K₀ q => R (toLex K₀) q) P (ofLex K) I J U ↔ rk U < rk P ∧
      (rk U : ZMod (rk P)) = (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ (orank K)).M
        (ixOf A s (toLex I)) (ixOf A s (toLex J)) := by
  unfold prevM
  by_cases hb : ∀ c : Lex (Fin s → A), K ≤ c
  · have h0 : orank K = 0 := orank_eq_zero hb
    have hno : ¬∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex (ofLex K) ∧
        R (toLex K₀) (Fin.append (Fin.append I J) U) :=
      fun ⟨K₀, hc, _⟩ => absurd (hb (toLex K₀)) (not_le.mpr hc.lt)
    rw [or_iff_left hno, and_iff_right (show ∀ c, toLex (ofLex K) ≤ c from hb), Rl.resA_iff, h0]
    exact resAS_iff S hP I J U
  · obtain ⟨K₀, hK₀⟩ := exists_covBy_of_not_min hb
    have hfirst : ¬((∀ c : Lex (Fin s → A), toLex (ofLex K) ≤ c) ∧
        relAt e Rl.resA A (Fin.append (Fin.append (Fin.append P I) J) U)) := fun h => hb h.1
    rw [or_iff_right hfirst]
    have hrow : ∀ K₁ : Fin s → A, toLex K₁ ⋖ K →
        (R (toLex K₁) (Fin.append (Fin.append I J) U) ↔ rk U < rk P ∧
          (rk U : ZMod (rk P)) = (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ (orank K)).M
            (ixOf A s (toLex I)) (ixOf A s (toLex J))) := by
      intro K₁ hc
      rw [hR _ hc.lt, orank_covBy hc]
      simp only [sl1_append, sl2_append]
      exact graphM_iff S hP _ I J U
    constructor
    · rintro ⟨K₁, hc, h⟩
      exact (hrow K₁ hc).mp h
    · intro h
      exact ⟨ofLex K₀, hK₀, (hrow (ofLex K₀) hK₀).mpr h⟩

/-- **The step computes the next stage**, when the rows below are right. -/
private theorem thetaM_eq (P : Fin ℓ → A) (K : Lex (Fin s → A))
    (R : Lex (Fin s → A) → (Fin (s + s + ℓ) → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p =>
      GraphM S A P (orank K' + 1) (sl1 (sl1 p)) (sl2 (sl1 p)) (sl2 p)) :
    (fun p => thetaM Rl A (fun K₀ q => R (toLex K₀) q) P (ofLex K) (sl1 (sl1 p)) (sl2 (sl1 p))
      (sl2 p)) = fun p => GraphM S A P (orank K + 1) (sl1 (sl1 p)) (sl2 (sl1 p)) (sl2 p) := by
  funext p
  refine propext ?_
  unfold thetaM
  rw [Rl.pr_iff]
  by_cases hP : PrS A P
  · rw [and_iff_right hP, graphM_iff S hP]
    let : Fact (rk P).Prime := ⟨hP.2⟩
    have hn : orank K < size (s := s) A := orank_lt_card' K
    have hG := graphs_of (s := s) hP (M := (stage S A (rk P) (orank K)).M)
      (c := fun t => (stage S A (rk P) (orank K)).M t (ixOf A s (toLex (sl2 (sl1 p)))))
      (Prev := fun I' J' U => prevM Rl A (fun K₀ q => R (toLex K₀) q) P (ofLex K) (ofLex I')
        (ofLex J') U)
      (Col := fun I' U => prevM Rl A (fun K₀ q => R (toLex K₀) q) P (ofLex K) (ofLex I')
        (sl2 (sl1 p)) U)
      (fun I' J' U => prevM_iff Rl A hP K R hR (ofLex I') (ofLex J') U)
      (fun I' U => prevM_iff Rl A hP K R hR (ofLex I') (sl2 (sl1 p)) U)
      (fun X Y => Rl.inv_iff A P X Y) (fun X Y Z => Rl.mul_iff A P X Y Z)
      (fun X Y Z => Rl.add_iff A P X Y Z)
    rw [hG.newP_iff]
    have hix : ixOf A s K = ⟨orank K, hn⟩ := Fin.ext rfl
    simp only [stage]
    rw [runT_succ_M _ _ hn, ← hix]
    rfl
  · exact iff_of_false (fun h => hP h.1) fun ⟨h, _⟩ => hP h

end Sweep

/-- **The matrix sweep**: an extension of the tower computes, at every prime,
stage and position, whether the entry of the matrix after the stage is the
residue at the position. -/
theorem exists_ext_matrix (Rl : Rels S e ℓ) :
    ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e')
      (j : e'.B.lang.Relations (ℓ + s + (s + s + ℓ))), e'.Computes j (rowM S) := by
  refine exists_ext_of_sweep e (lexBotF e s) (lexCovF e s) (thetaMF Rl) (rowM S)
    fun A _ _ _ _ w i p => ?_
  have key := @inflLimit_sweep _ ℓ s (s + s + ℓ) A (ctxStr e A) (Lex (Fin s → A)) _ _ toLex
    (lexBotF e s) (lexCovF e s) (thetaMF Rl) realize_lexBotF realize_lexCovF
    (fun w K R p => thetaM Rl A (fun K₀ q => R (toLex K₀) q) w (ofLex K) (sl1 (sl1 p))
      (sl2 (sl1 p)) (sl2 p))
    (fun w K p => GraphM S A w (orank K + 1) (sl1 (sl1 p)) (sl2 (sl1 p)) (sl2 p))
    (fun w K R hR => thetaM_eq Rl A w K R hR)
    (fun ρ w i p => (defines_thetaM Rl).choose_spec ⟨A, ρ⟩ (Sum.elim (Sum.elim w i) p))
    w i p
  refine key.trans ?_
  simp only [rowM, j3, sl1_append, sl2_append]
  exact ⟨fun h => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => h⟩

end Solve

end DescriptiveComplexity
