/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.Echelon
public import DescriptiveComplexity.Counting.Solve.Read
public import DescriptiveComplexity.FixedPointInflationary
import DescriptiveComplexity.FixedPointReduction
import all DescriptiveComplexity.Counting.Digits.Tower
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.SumSweep
import all DescriptiveComplexity.OrderWalk

/-!
# Linear systems over the two-element field, by two sweeps

A system over the two-element field whose rows and columns are the `s`-tuples
of an ordered structure, its entries and right-hand side given by formulas
(`DescriptiveComplexity.Echelon.Sys2`), is decided by FO(≤, IFP)
(`DescriptiveComplexity.Echelon.Sys2.exists_stepDef`): the elimination of
`DescriptiveComplexity.Echelon` runs as two sweeps along the column tuples in
lexicographic order, one for the matrices of the stages and one, reading it,
for the right-hand sides, and a sentence reads the last stage.

Over the two-element field an entry is a bit, so a stage is a relation: the
row of a sweep at column `K` is the set of nonzero entries after `K`, and the
step is the predicate `DescriptiveComplexity.Echelon.NewB` – an entry changes
exactly when its row is not the pivot, is nonzero in column `K`, and the pivot
row is nonzero at the entry's column. No arithmetic is read from the tower, unlike
the solver modulo primes of `DescriptiveComplexity.Solve`.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Echelon

open FirstOrder Language Structure Digits Solve

/-! ### A stage over the two-element field, as bits -/

section Bits

variable {R C : Type} [LinearOrder R] [LinearOrder C]

/-- Row `i` leads at column `k`, for the matrix of nonzero entries `P`. -/
def LeadB (P : R → C → Prop) (i : R) (k : C) : Prop :=
  P i k ∧ ∀ j, j < k → ¬P i j

/-- Row `p` is the pivot of column `k`, for the matrix of nonzero entries
`P`. -/
def PivB (P : R → C → Prop) (k : C) (p : R) : Prop :=
  LeadB P p k ∧ ∀ i, i < p → ¬LeadB P i k

/-- The pivot row is added to row `i`, at an entry where the pivot row is
`Q`. -/
def AddB (P : R → C → Prop) (Q : R → Prop) (k : C) (i : R) : Prop :=
  ∃ p, PivB P k p ∧ p ≠ i ∧ P i k ∧ Q p

/-- **The step of column `k` on a column `Q` of nonzero entries**: an entry
changes exactly when the pivot row is added to its row there. -/
def NewB (P : R → C → Prop) (Q : R → Prop) (k : C) (i : R) : Prop :=
  (Q i ∧ ¬AddB P Q k i) ∨ (¬Q i ∧ AddB P Q k i)

variable {S : St (ZMod 2) R C} {P : R → C → Prop}

omit [LinearOrder R] in
theorem leadB_iff (hP : ∀ i j, P i j ↔ S.M i j ≠ 0) (i : R) (k : C) :
    LeadB P i k ↔ Lead S.M i k := by
  simp only [LeadB, Lead, hP, ne_eq, not_not]

theorem pivB_iff (hP : ∀ i j, P i j ↔ S.M i j ≠ 0) (k : C) (p : R) :
    PivB P k p ↔ IsPiv S.M k p := by
  simp only [PivB, IsPiv, leadB_iff hP]

omit [LinearOrder R] [LinearOrder C] in
private theorem zmod2_elim (a b c d : ZMod 2) (hd : d ≠ 0) :
    (a - b * d⁻¹ * c ≠ 0 ↔ (a ≠ 0 ∧ ¬(b ≠ 0 ∧ c ≠ 0)) ∨ (¬a ≠ 0 ∧ (b ≠ 0 ∧ c ≠ 0))) := by
  have h1 : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
  rw [h1 d hd, inv_one, mul_one]
  revert a b c
  decide

theorem newB_iff_elim (hP : ∀ i j, P i j ↔ S.M i j ≠ 0) {k : C} {p : R} (hp : IsPiv S.M k p)
    (v : R → ZMod 2) {Q : R → Prop} (hQ : ∀ i, Q i ↔ v i ≠ 0) (i : R) :
    NewB P Q k i ↔ elim S.M k p v i ≠ 0 := by
  have hadd : AddB P Q k i ↔ p ≠ i ∧ S.M i k ≠ 0 ∧ v p ≠ 0 := by
    constructor
    · rintro ⟨p', hp', hne, hik, hq⟩
      have he : p' = p := isPiv_unique ((pivB_iff hP k p').mp hp') hp
      subst he
      exact ⟨hne, (hP i k).mp hik, (hQ p').mp hq⟩
    · rintro ⟨hne, hik, hq⟩
      exact ⟨p, (pivB_iff hP k p).mpr hp, hne, (hP i k).mpr hik, (hQ p).mpr hq⟩
  unfold NewB
  rw [hadd, hQ i]
  by_cases hi : i = p
  · subst hi
    simp [elim]
  · have hpi : ¬p = i := Ne.symm hi
    simp only [elim, hi, ↓reduceIte]
    rw [zmod2_elim _ _ _ _ hp.1.1]
    simp only [ne_eq, hpi, not_false_eq_true, true_and]

theorem newB_iff_of_not (hP : ∀ i j, P i j ↔ S.M i j ≠ 0) {k : C} (hn : ¬∃ p, IsPiv S.M k p)
    (Q : R → Prop) (i : R) : NewB P Q k i ↔ Q i := by
  have h : ¬AddB P Q k i := fun ⟨p, hp, _⟩ => hn ⟨p, (pivB_iff hP k p).mp hp⟩
  simp [NewB, h]

/-- **The matrix after a step, as bits.** -/
theorem step_M_iff (hP : ∀ i j, P i j ↔ S.M i j ≠ 0) (k : C) (i : R) (j : C) :
    (step S k).M i j ≠ 0 ↔ NewB P (fun t => P t j) k i := by
  by_cases hex : ∃ p, IsPiv S.M k p
  · obtain ⟨p, hp⟩ := hex
    rw [step_of_isPiv hp]
    exact (newB_iff_elim hP hp _ (fun t => hP t j) i).symm
  · rw [step_of_not hex]
    exact ((newB_iff_of_not hP hex _ i).trans (hP i j)).symm

/-- **The right-hand side after a step, as bits.** -/
theorem step_r_iff (hP : ∀ i j, P i j ↔ S.M i j ≠ 0) {Q : R → Prop}
    (hQ : ∀ i, Q i ↔ S.r i ≠ 0) (k : C) (i : R) :
    (step S k).r i ≠ 0 ↔ NewB P Q k i := by
  by_cases hex : ∃ p, IsPiv S.M k p
  · obtain ⟨p, hp⟩ := hex
    rw [step_of_isPiv hp]
    exact (newB_iff_elim hP hp _ hQ i).symm
  · rw [step_of_not hex]
    exact ((newB_iff_of_not hP hex _ i).trans (hQ i)).symm

end Bits

/-! ### The step is said by one formula -/

section Defs

universe u

variable {M : Language.{0, 0}} {E : Type u} {car : E → Type} {str : ∀ e, M.Structure (car e)}
  [∀ e, LinearOrder (car e)] {γ : Type} {s : ℕ}

/-- The parameters of the step of a sweep over the two-element field, each said
by one formula at any variables: the nonzero entries of the matrix before the
step, those of the column it is applied to, and the lexicographic order. -/
structure BitDefs (car : E → Type) (str : ∀ e, M.Structure (car e))
    [∀ e, LinearOrder (car e)] (γ : Type) (s : ℕ) where
  /-- The nonzero entries of the matrix. -/
  prev : ∀ e, (γ → car e) → (Fin s → car e) → (Fin s → car e) → Prop
  /-- The nonzero entries of the column. -/
  vec : ∀ e, (γ → car e) → (Fin s → car e) → Prop
  prev_def : ∀ {α : Type} (c : γ → α) (is js : Fin s → α),
    Defines car str fun e v => prev e (v ∘ c) (v ∘ is) (v ∘ js)
  vec_def : ∀ {α : Type} (c : γ → α) (is : Fin s → α),
    Defines car str fun e v => vec e (v ∘ c) (v ∘ is)
  le_def : ∀ {α : Type} (xs ys : Fin s → α),
    Defines car str fun e (v : α → car e) => toLex (v ∘ xs) ≤ toLex (v ∘ ys)

namespace BitDefs

variable (D : BitDefs car str γ s)

/-- The matrix at a context, on indices. -/
abbrev P (e : E) (c : γ → car e) : Lex (Fin s → car e) → Lex (Fin s → car e) → Prop :=
  fun I J => D.prev e c (ofLex I) (ofLex J)

/-- The column at a context, on indices. -/
abbrev Q (e : E) (c : γ → car e) : Lex (Fin s → car e) → Prop :=
  fun I => D.vec e c (ofLex I)

omit [∀ e, LinearOrder (car e)] in
private theorem exI {α : Type} {Q : ∀ e, (α → car e) → Lex (Fin s → car e) → Prop}
    (h : Defines (α := α ⊕ Fin s) car str fun e v => Q e (v ∘ Sum.inl) (toLex (v ∘ Sum.inr))) :
    Defines car str fun e v => ∃ I : Lex (Fin s → car e), Q e v I :=
  (Defines.exT (β := Fin s) (Q := fun e v w => Q e v (toLex w)) h).congr fun _ _ =>
    ⟨fun ⟨I, hI⟩ => ⟨ofLex I, hI⟩, fun ⟨w, hw⟩ => ⟨toLex w, hw⟩⟩

omit [∀ e, LinearOrder (car e)] in
private theorem allI {α : Type} {Q : ∀ e, (α → car e) → Lex (Fin s → car e) → Prop}
    (h : Defines (α := α ⊕ Fin s) car str fun e v => Q e (v ∘ Sum.inl) (toLex (v ∘ Sum.inr))) :
    Defines car str fun e v => ∀ I : Lex (Fin s → car e), Q e v I :=
  (Defines.allT (β := Fin s) (Q := fun e v w => Q e v (toLex w)) h).congr fun _ _ =>
    ⟨fun h w => h (toLex w), fun h I => h (ofLex I)⟩

omit [∀ e, LinearOrder (car e)] in
private theorem eqI {α : Type} (xs ys : Fin s → α) :
    Defines car str fun e (v : α → car e) => toLex (v ∘ xs) = toLex (v ∘ ys) :=
  (Defines.eqT xs ys).congr fun _ _ => toLex_inj

include D in
private theorem ltI {α : Type} (xs ys : Fin s → α) :
    Defines car str fun e (v : α → car e) => toLex (v ∘ xs) < toLex (v ∘ ys) :=
  (D.le_def ys xs).not.congr fun _ _ => not_le.symm

theorem defines_leadB {α : Type} (c : γ → α) (is ks : Fin s → α) :
    Defines car str fun e (v : α → car e) =>
      LeadB (D.P e (v ∘ c)) (toLex (v ∘ is)) (toLex (v ∘ ks)) := by
  unfold LeadB
  exact (D.prev_def _ _ _).and (allI ((D.ltI _ _).imp (D.prev_def _ _ _).not))

theorem defines_pivB {α : Type} (c : γ → α) (ks ps : Fin s → α) :
    Defines car str fun e (v : α → car e) =>
      PivB (D.P e (v ∘ c)) (toLex (v ∘ ks)) (toLex (v ∘ ps)) := by
  unfold PivB
  exact (D.defines_leadB _ _ _).and (allI ((D.ltI _ _).imp (D.defines_leadB _ _ _).not))

theorem defines_addB {α : Type} (c : γ → α) (ks is : Fin s → α) :
    Defines car str fun e (v : α → car e) =>
      AddB (D.P e (v ∘ c)) (D.Q e (v ∘ c)) (toLex (v ∘ ks)) (toLex (v ∘ is)) := by
  unfold AddB
  exact exI ((D.defines_pivB _ _ _).and ((eqI _ _).not.and
    ((D.prev_def _ _ _).and (D.vec_def _ _))))

/-- **The step is said by one formula.** -/
theorem defines_newB {α : Type} (c : γ → α) (ks is : Fin s → α) :
    Defines car str fun e (v : α → car e) =>
      NewB (D.P e (v ∘ c)) (D.Q e (v ∘ c)) (toLex (v ∘ ks)) (toLex (v ∘ is)) := by
  unfold NewB
  exact ((D.vec_def _ _).and (D.defines_addB _ _ _).not).or
    ((D.vec_def _ _).not.and (D.defines_addB _ _ _))

end BitDefs

end Defs

/-! ### Systems given by formulas -/

/-- **A linear system over the two-element field on the `s`-tuples of ordered
structures**: the entry at row `I` and column `J` is one where `a` holds of
`(I, J)`, the right-hand side at row `I` is one where `y` holds of `I`. -/
structure Sys2 (K : Language.{0, 0}) (s : ℕ) where
  /-- The nonzero entries. -/
  a : (K.sum Language.order).Formula (Fin s ⊕ Fin s)
  /-- The nonzero entries of the right-hand side. -/
  y : (K.sum Language.order).Formula (Fin s)

namespace Sys2

variable {K : Language.{0, 0}} {s : ℕ} (S : Sys2 K s)

open Classical in
/-- The system at an ordered structure. -/
noncomputable def st (A : Type) [K.Structure A] [LinearOrder A] :
    St (ZMod 2) (Lex (Fin s → A)) (Lex (Fin s → A)) where
  M I J := if S.a.Realize (Sum.elim (ofLex I) (ofLex J)) then 1 else 0
  r I := if S.y.Realize (ofLex I) then 1 else 0

variable (A : Type) [K.Structure A] [LinearOrder A]

theorem st_M_ne (I J : Lex (Fin s → A)) :
    (S.st A).M I J ≠ 0 ↔ S.a.Realize (Sum.elim (ofLex I) (ofLex J)) := by
  simp only [st]
  split_ifs with h <;> simp [h]

theorem st_r_ne (I : Lex (Fin s → A)) : (S.st A).r I ≠ 0 ↔ S.y.Realize (ofLex I) := by
  simp only [st]
  split_ifs with h <;> simp [h]

/-! ### The matrix sweep -/

/-- **The rows of the matrix sweep**: at the stage `K` and the position
`(I, J)`, the entry `(I, J)` of the matrix after column `K` is nonzero. -/
def rowM : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin (0 + s + (s + s)) → A) → Prop :=
  fun A _ _ x => ∃ _ : Finite A, (stageN (S.st A) (orank (toLex (sl2 (sl1 x))) + 1)).M
    (toLex (sl1 (sl2 x))) (toLex (sl2 (sl2 x))) ≠ 0

/-- **The matrix before column `K`**, the rows `R` read: the matrix of the
system at the first tuple, and otherwise the row of the tuple `K` covers. -/
def prevM (R : (Fin s → A) → (Fin (s + s) → A) → Prop) (K I J : Fin s → A) : Prop :=
  ((∀ c : Lex (Fin s → A), toLex K ≤ c) ∧ S.a.Realize (Sum.elim I J)) ∨
    ∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex K ∧ R K₀ (Fin.append I J)

/-- **The row of the matrix sweep at `K`**: the entry `(I, J)` after column
`K`. -/
def thetaM (R : (Fin s → A) → (Fin (s + s) → A) → Prop) (K I J : Fin s → A) : Prop :=
  NewB (fun I' J' => S.prevM A R K (ofLex I') (ofLex J')) (fun I' => S.prevM A R K (ofLex I') J)
    (toLex K) (toLex I)

/-- The vocabulary of the step of the matrix sweep. -/
abbrev mBlock (s : ℕ) : SOBlock := sweepBlock 0 s (s + s)

variable {e : StepDef (K.sum Language.order)}

omit [K.Structure A] [LinearOrder A] in
private theorem elim0_eq {α : Type} (w : Fin 0 → A) (v : α → A) (ws : Fin 0 → α) :
    v ∘ ws = w :=
  Subsingleton.elim _ _

private theorem defines_sys_a {B : SOBlock} {α : Type} (is js : Fin s → α) :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := B)) fun _ v =>
      S.a.Realize (Sum.elim (v ∘ is) (v ∘ js)) :=
  ((SwEnv.defines_base (e := e) (B := B) S.a).relabel (Sum.elim is js)).congr fun _ v => by
    rw [Sum.comp_elim]

/-- The parameters of the step of the matrix sweep. The context is the stage
and the column of the entry. -/
noncomputable def bitsM : BitDefs SwEnv.A (SwEnv.strOf (e := e) (B := mBlock s))
    (Fin s ⊕ Fin s) s where
  prev x c I J := S.prevM x.A (fun K₀ q => x.ρ true (j3 Fin.elim0 K₀ q)) (c ∘ Sum.inl) I J
  vec x c I := S.prevM x.A (fun K₀ q => x.ρ true (j3 Fin.elim0 K₀ q)) (c ∘ Sum.inl) I
    (c ∘ Sum.inr)
  prev_def c is js := by
    refine ((SwEnv.defines_bot (c ∘ Sum.inl)).and (S.defines_sys_a is js)).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c ∘ Sum.inl)).and
        ((SwEnv.defines_row (Sum.inl ∘ (Fin.elim0 : Fin 0 → _)) Sum.inr
          (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ js))).congr fun x v => ?_))))
    rw [elim0_eq x.A Fin.elim0, Solve.comp_append]
    rfl
  vec_def c is := by
    refine ((SwEnv.defines_bot (c ∘ Sum.inl)).and (S.defines_sys_a is (c ∘ Sum.inr))).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c ∘ Sum.inl)).and
        ((SwEnv.defines_row (Sum.inl ∘ (Fin.elim0 : Fin 0 → _)) Sum.inr
          (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ c ∘ Sum.inr))).congr fun x v => ?_))))
    rw [elim0_eq x.A Fin.elim0, Solve.comp_append]
    rfl
  le_def xs ys := SwEnv.defines_lexLe xs ys

/-- The variables of the step of the matrix sweep: no parameter, the stage,
and the position. -/
abbrev TVM (s : ℕ) : Type := (Fin 0 ⊕ Fin s) ⊕ Fin (s + s)

/-- The stage. -/
def selK : Fin s → TVM s := fun k => Sum.inl (Sum.inr k)

/-- The row. -/
def selI : Fin s → TVM s := fun k => Sum.inr (Fin.castAdd s k)

/-- The column. -/
def selJ : Fin s → TVM s := fun k => Sum.inr (Fin.natAdd s k)

theorem defines_thetaM :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := mBlock s)) fun x v =>
      S.thetaM x.A (fun K₀ q => x.ρ true (j3 Fin.elim0 K₀ q)) (v ∘ selK) (v ∘ selI)
        (v ∘ selJ) :=
  (S.bitsM (e := e)).defines_newB (Sum.elim selK selJ) selK selI

/-- The formula of the step of the matrix sweep. -/
noncomputable def thetaMF :
    (((K.sum Language.order).sum e.B.lang).sum (mBlock s).lang).Formula (TVM s) :=
  (S.defines_thetaM (e := e)).choose

section Sweep

variable [Finite A]

/-- The matrix before `K`, read on the rows when they are right below `K`. -/
theorem prevM_iff (K : Lex (Fin s → A)) (R : Lex (Fin s → A) → (Fin (s + s) → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p =>
      (stageN (S.st A) (orank K' + 1)).M (toLex (sl1 p)) (toLex (sl2 p)) ≠ 0)
    (I J : Fin s → A) :
    S.prevM A (fun K₀ q => R (toLex K₀) q) (ofLex K) I J ↔
      (stageN (S.st A) (orank K)).M (toLex I) (toLex J) ≠ 0 := by
  unfold prevM
  by_cases hb : ∀ c : Lex (Fin s → A), K ≤ c
  · have h0 : orank K = 0 := orank_eq_zero hb
    have hno : ¬∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex (ofLex K) ∧
        R (toLex K₀) (Fin.append I J) :=
      fun ⟨K₀, hc, _⟩ => absurd (hb (toLex K₀)) (not_le.mpr hc.lt)
    rw [or_iff_left hno, and_iff_right (show ∀ c, toLex (ofLex K) ≤ c from hb), h0]
    exact (S.st_M_ne A _ _).symm
  · obtain ⟨K₀, hK₀⟩ := exists_covBy_of_not_min hb
    have hfirst : ¬((∀ c : Lex (Fin s → A), toLex (ofLex K) ≤ c) ∧
        S.a.Realize (Sum.elim I J)) := fun h => hb h.1
    rw [or_iff_right hfirst]
    have hrow : ∀ K₁ : Fin s → A, toLex K₁ ⋖ K → (R (toLex K₁) (Fin.append I J) ↔
        (stageN (S.st A) (orank K)).M (toLex I) (toLex J) ≠ 0) := by
      intro K₁ hc
      rw [hR _ hc.lt, orank_covBy hc]
      simp only [sl1_append, sl2_append]
    constructor
    · rintro ⟨K₁, hc, h⟩
      exact (hrow K₁ hc).mp h
    · intro h
      exact ⟨ofLex K₀, hK₀, (hrow (ofLex K₀) hK₀).mpr h⟩

private theorem thetaM_eq (K : Lex (Fin s → A)) (R : Lex (Fin s → A) → (Fin (s + s) → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p =>
      (stageN (S.st A) (orank K' + 1)).M (toLex (sl1 p)) (toLex (sl2 p)) ≠ 0) :
    (fun p => S.thetaM A (fun K₀ q => R (toLex K₀) q) (ofLex K) (sl1 p) (sl2 p)) =
      fun p => (stageN (S.st A) (orank K + 1)).M (toLex (sl1 p)) (toLex (sl2 p)) ≠ 0 := by
  funext p
  refine propext ?_
  rw [stageN_succ_orank, step_M_iff (fun I J => S.prevM_iff A K R hR (ofLex I) (ofLex J))]
  rfl

end Sweep

/-- **The matrix sweep**: an extension of the tower computes, at every stage
and position, whether the entry of the matrix after the stage is nonzero. -/
theorem exists_ext_matrix (e : StepDef (K.sum Language.order)) :
    ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e')
      (j : e'.B.lang.Relations (0 + s + (s + s))), e'.Computes j S.rowM := by
  refine exists_ext_of_sweep e (lexBotF e s) (lexCovF e s) (S.thetaMF (e := e)) S.rowM
    fun A _ _ _ _ w i p => ?_
  have hw : w = Fin.elim0 := Subsingleton.elim _ _
  subst hw
  have key := @inflLimit_sweep _ 0 s (s + s) A (ctxStr e A) (Lex (Fin s → A)) _ _ toLex
    (lexBotF e s) (lexCovF e s) (S.thetaMF (e := e)) realize_lexBotF realize_lexCovF
    (fun _ K R p => S.thetaM A (fun K₀ q => R (toLex K₀) q) (ofLex K) (sl1 p) (sl2 p))
    (fun _ K p => (stageN (S.st A) (orank K + 1)).M (toLex (sl1 p)) (toLex (sl2 p)) ≠ 0)
    (fun _ K R hR => S.thetaM_eq A K R hR)
    (fun ρ w i p => by
      have hw : w = Fin.elim0 := Subsingleton.elim _ _
      subst hw
      exact (S.defines_thetaM (e := e)).choose_spec ⟨A, ρ⟩ (Sum.elim (Sum.elim Fin.elim0 i) p))
    Fin.elim0 i p
  refine key.trans ?_
  simp only [rowM, j3, sl1_append, sl2_append]
  exact ⟨fun h => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => h⟩

/-! ### The right-hand side sweep -/

/-- **The rows of the right-hand side sweep**: at the stage `K` and the
position `I`, the entry `I` of the right-hand side after column `K` is
nonzero. -/
def rowR : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin (0 + s + s) → A) → Prop :=
  fun A _ _ x => ∃ _ : Finite A,
    (stageN (S.st A) (orank (toLex (sl2 (sl1 x))) + 1)).r (toLex (sl2 x)) ≠ 0

section Rhs

variable (jM : e.B.lang.Relations (0 + s + (s + s)))

/-- The rows of the matrix sweep, read in the tower. -/
def mRows : (Fin s → A) → (Fin (s + s) → A) → Prop :=
  fun K₀ q => relAt e jM A (Fin.append (Fin.append Fin.elim0 K₀) q)

/-- **The right-hand side before column `K`**, the rows `R` read: the
right-hand side of the system at the first tuple, and otherwise the row of the
tuple `K` covers. -/
def prevR (R : (Fin s → A) → (Fin s → A) → Prop) (K I : Fin s → A) : Prop :=
  ((∀ c : Lex (Fin s → A), toLex K ≤ c) ∧ S.y.Realize I) ∨
    ∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex K ∧ R K₀ I

/-- **The row of the right-hand side sweep at `K`**: the entry `I` after
column `K`. -/
def thetaR (R : (Fin s → A) → (Fin s → A) → Prop) (K I : Fin s → A) : Prop :=
  NewB (fun I' J' => S.prevM A (mRows A jM) K (ofLex I') (ofLex J'))
    (fun I' => S.prevR A R K (ofLex I')) (toLex K) (toLex I)

/-- The vocabulary of the step of the right-hand side sweep. -/
abbrev rBlock (s : ℕ) : SOBlock := sweepBlock 0 s s

private theorem defines_sys_y {B : SOBlock} {α : Type} (is : Fin s → α) :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := B)) fun _ v => S.y.Realize (v ∘ is) :=
  (SwEnv.defines_base (e := e) (B := B) S.y).relabel is

/-- The parameters of the step of the right-hand side sweep. The context is
the stage. -/
noncomputable def bitsR : BitDefs SwEnv.A (SwEnv.strOf (e := e) (B := rBlock s)) (Fin s) s where
  prev x c I J := S.prevM x.A (mRows x.A jM) c I J
  vec x c I := S.prevR x.A (fun K₀ q => x.ρ true (j3 Fin.elim0 K₀ q)) c I
  prev_def c is js := by
    refine ((SwEnv.defines_bot c).and (S.defines_sys_a is js)).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c)).and
        ((SwEnv.defines_relAt jM (Fin.append (Fin.append (Sum.inl ∘ (Fin.elim0 : Fin 0 → _))
          Sum.inr) (Fin.append (Sum.inl ∘ is) (Sum.inl ∘ js)))).congr fun x v => ?_))))
    rw [Solve.comp_append, Solve.comp_append, Solve.comp_append, elim0_eq x.A Fin.elim0]
    rfl
  vec_def c is := by
    refine ((SwEnv.defines_bot c).and (S.defines_sys_y is)).or
      (Defines.exT (((SwEnv.defines_covBy Sum.inr (Sum.inl ∘ c)).and
        ((SwEnv.defines_row (Sum.inl ∘ (Fin.elim0 : Fin 0 → _)) Sum.inr
          (Sum.inl ∘ is)).congr fun x v => ?_))))
    rw [elim0_eq x.A Fin.elim0]
    rfl
  le_def xs ys := SwEnv.defines_lexLe xs ys

/-- The variables of the step of the right-hand side sweep: no parameter, the
stage, and the position. -/
abbrev TVR (s : ℕ) : Type := (Fin 0 ⊕ Fin s) ⊕ Fin s

/-- The stage. -/
def selKr : Fin s → TVR s := fun k => Sum.inl (Sum.inr k)

/-- The row. -/
def selIr : Fin s → TVR s := fun k => Sum.inr k

theorem defines_thetaR :
    Defines SwEnv.A (SwEnv.strOf (e := e) (B := rBlock s)) fun x v =>
      S.thetaR x.A jM (fun K₀ q => x.ρ true (j3 Fin.elim0 K₀ q)) (v ∘ selKr) (v ∘ selIr) :=
  (S.bitsR jM).defines_newB selKr selKr selIr

/-- The formula of the step of the right-hand side sweep. -/
noncomputable def thetaRF :
    (((K.sum Language.order).sum e.B.lang).sum (rBlock s).lang).Formula (TVR s) :=
  (S.defines_thetaR jM).choose

section Sweep

variable [Finite A] [Nonempty A] {jM}

/-- The rows of the matrix sweep, read in the tower. -/
theorem mRows_iff (hjM : e.Computes jM S.rowM) (K₀ : Fin s → A) (q : Fin (s + s) → A) :
    mRows A jM K₀ q ↔
      (stageN (S.st A) (orank (toLex K₀) + 1)).M (toLex (sl1 q)) (toLex (sl2 q)) ≠ 0 := by
  refine (hjM A _).trans ?_
  simp only [rowM, sl1_append, sl2_append]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩

omit [Nonempty A] in
/-- The right-hand side before `K`, read on the rows when they are right below
`K`. -/
theorem prevR_iff (K : Lex (Fin s → A)) (R : Lex (Fin s → A) → (Fin s → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p => (stageN (S.st A) (orank K' + 1)).r (toLex p) ≠ 0)
    (I : Fin s → A) :
    S.prevR A (fun K₀ q => R (toLex K₀) q) (ofLex K) I ↔
      (stageN (S.st A) (orank K)).r (toLex I) ≠ 0 := by
  unfold prevR
  by_cases hb : ∀ c : Lex (Fin s → A), K ≤ c
  · have h0 : orank K = 0 := orank_eq_zero hb
    have hno : ¬∃ K₀ : Fin s → A, toLex K₀ ⋖ toLex (ofLex K) ∧ R (toLex K₀) I :=
      fun ⟨K₀, hc, _⟩ => absurd (hb (toLex K₀)) (not_le.mpr hc.lt)
    rw [or_iff_left hno, and_iff_right (show ∀ c, toLex (ofLex K) ≤ c from hb), h0]
    exact (S.st_r_ne A _).symm
  · obtain ⟨K₀, hK₀⟩ := exists_covBy_of_not_min hb
    have hfirst : ¬((∀ c : Lex (Fin s → A), toLex (ofLex K) ≤ c) ∧ S.y.Realize I) :=
      fun h => hb h.1
    rw [or_iff_right hfirst]
    have hrow : ∀ K₁ : Fin s → A, toLex K₁ ⋖ K →
        (R (toLex K₁) I ↔ (stageN (S.st A) (orank K)).r (toLex I) ≠ 0) := by
      intro K₁ hc
      rw [hR _ hc.lt, orank_covBy hc]
    constructor
    · rintro ⟨K₁, hc, h⟩
      exact (hrow K₁ hc).mp h
    · intro h
      exact ⟨ofLex K₀, hK₀, (hrow (ofLex K₀) hK₀).mpr h⟩

private theorem thetaR_eq (hjM : e.Computes jM S.rowM) (K : Lex (Fin s → A))
    (R : Lex (Fin s → A) → (Fin s → A) → Prop)
    (hR : ∀ K', K' < K → R K' = fun p => (stageN (S.st A) (orank K' + 1)).r (toLex p) ≠ 0) :
    (fun p => S.thetaR A jM (fun K₀ q => R (toLex K₀) q) (ofLex K) p) =
      fun p => (stageN (S.st A) (orank K + 1)).r (toLex p) ≠ 0 := by
  have hM : ∀ K', K' < K → (fun q => mRows A jM (ofLex K') q) = fun p =>
      (stageN (S.st A) (orank K' + 1)).M (toLex (sl1 p)) (toLex (sl2 p)) ≠ 0 :=
    fun K' _ => funext fun q => propext (S.mRows_iff A hjM (ofLex K') q)
  funext p
  refine propext ?_
  rw [stageN_succ_orank, step_r_iff (fun I J => S.prevM_iff A K
    (fun K' q => mRows A jM (ofLex K') q) hM (ofLex I) (ofLex J))
    (fun I => S.prevR_iff A K R hR (ofLex I))]
  rfl

end Sweep

/-- **The right-hand side sweep**: over a tower computing the matrix sweep,
an extension computes, at every stage and position, whether the entry of the
right-hand side after the stage is nonzero. -/
theorem exists_ext_rhs {jM} (hjM : e.Computes jM S.rowM) :
    ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e')
      (j : e'.B.lang.Relations (0 + s + s)), e'.Computes j S.rowR := by
  refine exists_ext_of_sweep e (lexBotF e s) (lexCovF e s) (S.thetaRF jM) S.rowR
    fun A _ _ _ _ w i p => ?_
  have hw : w = Fin.elim0 := Subsingleton.elim _ _
  subst hw
  have key := @inflLimit_sweep _ 0 s s A (ctxStr e A) (Lex (Fin s → A)) _ _ toLex
    (lexBotF e s) (lexCovF e s) (S.thetaRF jM) realize_lexBotF realize_lexCovF
    (fun _ K R p => S.thetaR A jM (fun K₀ q => R (toLex K₀) q) (ofLex K) p)
    (fun _ K p => (stageN (S.st A) (orank K + 1)).r (toLex p) ≠ 0)
    (fun _ K R hR => S.thetaR_eq A hjM K R hR)
    (fun ρ w i p => by
      have hw : w = Fin.elim0 := Subsingleton.elim _ _
      subst hw
      exact (S.defines_thetaR jM).choose_spec ⟨A, ρ⟩ (Sum.elim (Sum.elim Fin.elim0 i) p))
    Fin.elim0 i p
  refine key.trans ?_
  simp only [rowR, j3, sl1_append, sl2_append]
  exact ⟨fun h => ⟨inferInstance, h⟩, fun ⟨_, h⟩ => h⟩

end Rhs

/-! ### Reading the last stage -/

section Read

variable (jM : e.B.lang.Relations (0 + s + (s + s))) (jR : e.B.lang.Relations (0 + s + s))

/-- **Every row that is zero at the end has a zero right-hand side**, read in
the tower: the stage of the greatest tuple is the last one. -/
def consP : Prop :=
  ∀ I : Fin s → A, (∀ J : Fin s → A, ¬∃ K : Fin s → A, (∀ c : Lex (Fin s → A), c ≤ toLex K) ∧
      relAt e jM A (Fin.append (Fin.append Fin.elim0 K) (Fin.append I J))) →
    ¬∃ K : Fin s → A, (∀ c : Lex (Fin s → A), c ≤ toLex K) ∧
      relAt e jR A (Fin.append (Fin.append Fin.elim0 K) I)

theorem defines_consP :
    Defines Solve.TwEnv.A (Solve.TwEnv.strOf (e := e)) fun x (_ : Empty → x.A) =>
      consP x.A jM jR := by
  unfold consP
  refine Defines.allT ((Defines.allT (Defines.exT ((TwEnv.defines_top Sum.inr).and
    ((TwEnv.defines_relAt jM (Fin.append (Fin.append (Fin.elim0 : Fin 0 → _) Sum.inr)
      (Fin.append (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)))).congr
        fun x v => ?_))).not).imp (Defines.exT ((TwEnv.defines_top Sum.inr).and
    ((TwEnv.defines_relAt jR (Fin.append (Fin.append (Fin.elim0 : Fin 0 → _) Sum.inr)
      (Sum.inl ∘ Sum.inr))).congr fun x v => ?_))).not)
  · rw [Solve.comp_append, Solve.comp_append, Solve.comp_append, elim0_eq x.A Fin.elim0]
    rfl
  · rw [Solve.comp_append, Solve.comp_append, elim0_eq x.A Fin.elim0]
    rfl

variable [Finite A] [Nonempty A] {jM jR}

theorem consP_iff (hjM : e.Computes jM S.rowM) (hjR : e.Computes jR S.rowR) :
    consP A jM jR ↔ ∀ I, (∀ J, (last (S.st A)).M I J = 0) → (last (S.st A)).r I = 0 := by
  obtain ⟨T, hT⟩ := Finite.exists_max (id : Lex (Fin s → A) → Lex (Fin s → A))
  have htop : ∀ K : Fin s → A, (∀ c : Lex (Fin s → A), c ≤ toLex K) →
      orank (toLex K) + 1 = Nat.card (Lex (Fin s → A)) := by
    intro K hK
    rw [orank_isTop hK]
    have : 0 < Nat.card (Lex (Fin s → A)) := Nat.card_pos
    omega
  have hM : ∀ I J : Fin s → A, (∃ K : Fin s → A, (∀ c : Lex (Fin s → A), c ≤ toLex K) ∧
      relAt e jM A (Fin.append (Fin.append Fin.elim0 K) (Fin.append I J))) ↔
        (last (S.st A)).M (toLex I) (toLex J) ≠ 0 := by
    intro I J
    constructor
    · rintro ⟨K, hK, h⟩
      have h' := (S.mRows_iff A hjM K (Fin.append I J)).mp h
      rwa [htop K hK, sl1_append, sl2_append] at h'
    · intro h
      refine ⟨ofLex T, hT, (S.mRows_iff A hjM _ _).mpr ?_⟩
      rwa [htop (ofLex T) hT, sl1_append, sl2_append]
  have hR : ∀ I : Fin s → A, (∃ K : Fin s → A, (∀ c : Lex (Fin s → A), c ≤ toLex K) ∧
      relAt e jR A (Fin.append (Fin.append Fin.elim0 K) I)) ↔
        (last (S.st A)).r (toLex I) ≠ 0 := by
    have hrow : ∀ K I : Fin s → A, relAt e jR A (Fin.append (Fin.append Fin.elim0 K) I) ↔
        (stageN (S.st A) (orank (toLex K) + 1)).r (toLex I) ≠ 0 := by
      intro K I
      refine (hjR A _).trans ?_
      simp only [rowR, sl1_append, sl2_append]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩
    intro I
    constructor
    · rintro ⟨K, hK, h⟩
      rwa [hrow, htop K hK] at h
    · intro h
      refine ⟨ofLex T, hT, (hrow _ _).mpr ?_⟩
      rwa [htop (ofLex T) hT]
  unfold consP
  constructor
  · intro h I hz
    by_contra hne
    exact h (ofLex I) (fun J hJ => (hM (ofLex I) J).mp hJ (hz (toLex J))) ((hR (ofLex I)).mpr hne)
  · intro h I hz hr
    exact (hR I).mp hr (h (toLex I) fun J => by_contra fun hne => hz (ofLex J) ((hM I _).mpr hne))

end Read

/-- **A linear system over the two-element field is decided by FO(≤, IFP)**:
one induction whose output holds exactly when every row that is zero at the
end of the elimination has a zero right-hand side, which is when the system
has a solution (`DescriptiveComplexity.Echelon.solvable_iff`). -/
theorem exists_stepDef : ∃ d : StepDef (K.sum Language.order),
    ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      d.IFPHolds A ↔ ∀ I, (∀ J, (last (S.st A)).M I J = 0) → (last (S.st A)).r I = 0 := by
  obtain ⟨e₁, -, jM, hjM⟩ := S.exists_ext_matrix (StepDef.trivialDef _)
  obtain ⟨e₂, x₂, jR, hjR⟩ := S.exists_ext_rhs hjM
  have hjM' := hjM.ext x₂
  obtain ⟨φ, hφ⟩ := defines_consP (x₂.sym jM) jR
  refine ⟨⟨e₂.B, e₂.step, φ⟩, fun A _ _ _ _ => ?_⟩
  exact (hφ ⟨A⟩ default).trans (S.consP_iff A hjM' hjR)

end Sys2

end Echelon

end DescriptiveComplexity
