/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.MatrixSweep
public import DescriptiveComplexity.Counting.Digits.Stack
public import DescriptiveComplexity.Counting.Digits.Arith
public import DescriptiveComplexity.Counting.Digits.NumTerm
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.OrderWalk

/-!
# The residues and the arithmetic modulo the primes, in a tower

The relations the sweeps of the solver read
(`DescriptiveComplexity.Solve.Rels`) are tests on numbers: a tuple codes a
prime, an entry of the system has a given residue, a sum or a product modulo
the prime has a given value. Each is an arithmetic term with values `0` and
`1`, and the digit of such a term at the least position is a relation that can
be added to any tower (`DescriptiveComplexity.Solve.addable_of_aterm`), by
the closure of digits under arithmetic terms
(`DescriptiveComplexity.Digits.dig_aterm`).
`DescriptiveComplexity.Solve.exists_rels` builds all of them for a system
given by arithmetic terms (`DescriptiveComplexity.Solve.sysOf`).
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Solve

open FirstOrder Language Structure Digits

variable {K : Language.{0, 0}}

/-- **The test a term with values `0` and `1` makes can be added to any
tower**, on the structures with at least two elements. -/
theorem addable_of_aterm (e₀ : StepDef (K.sum Language.order)) {r w : ℕ}
    (t : ATerm ((K.sum Language.order).sum e₀.B.lang) (Fin r)) (hw : t.width ≤ w)
    (R : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin r → A) → Prop)
    (h01 : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (x : Fin r → A), @ATerm.eval _ A (ctxStr e₀ A) _ t x ≤ 1)
    (hR : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (x : Fin r → A), R A x ↔ ¬Subsingleton A ∧ @ATerm.eval _ A (ctxStr e₀ A) _ t x = 1) :
    Addable e₀ R := by
  intro e hx
  obtain ⟨e₁, y₁, j, hj⟩ := dig_aterm (e₀ := e₀) (ℓ := w) t id hw e hx
  suffices hψ : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (x : Fin r → A), (@Formula.Realize _ A (ctxStr e₁ A) _
        (Formula.iExs (Fin w) (LHom.sumInl.onFormula (minTupF Sum.inr) ⊓
          ctxAt j (Fin.append (fun k => Sum.inl k) Sum.inr))) x) ↔ R A x by
    obtain ⟨e₂, y₂, j₂, hj₂⟩ := exists_ext_of_formula e₁ _ R hψ
    exact ⟨e₂, y₁.trans y₂, j₂, hj₂⟩
  intro A _ _ _ _ x
  let := e₁.B.structure (e₁.inflLimit A)
  rw [Formula.realize_iExs, hR]
  have hbit : ∀ p : Fin w → A, (∀ c : Lex (Fin w → A), toLex p ≤ c) →
      (tupBits (guard (atermFam e₀ t id) A x) p ↔
        ¬Subsingleton A ∧ @ATerm.eval _ A (ctxStr e₀ A) _ t x = 1) := by
    intro p hp
    rw [tupBits, bitsOf, orank_eq_zero hp]
    simp only [Digits.guard, atermFam, id]
    by_cases hs : Subsingleton A
    · simp [hs]
    · simp only [hs, ↓reduceIte, not_false_eq_true, true_and]
      have := h01 A x
      interval_cases h : @ATerm.eval _ A (ctxStr e₀ A) _ t x <;> simp
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h1, h2⟩ := Formula.realize_inf.mp hp
    have hmin := (LHom.realize_onFormula _ _).mp h1
    rw [realize_minTupF] at hmin
    have hmin' : ∀ c : Lex (Fin w → A), toLex p ≤ c := tup_isBot_iff.mpr hmin
    refine (hbit p hmin').mp ?_
    have := (realize_ctxAt hj A _ (Sum.elim x p)).mp h2
    simpa [digRel, Fin.append_left, Fin.append_right] using this
  · intro h
    obtain ⟨p, hp⟩ := Finite.exists_min (id : Lex (Fin w → A) → Lex (Fin w → A))
    have hp' : ∀ c : Lex (Fin w → A), toLex (ofLex p) ≤ c := hp
    refine ⟨ofLex p, Formula.realize_inf.mpr ⟨(LHom.realize_onFormula _ _).mpr ?_, ?_⟩⟩
    · rw [realize_minTupF]
      exact tup_isBot_iff.mp hp'
    · refine (realize_ctxAt hj A _ (Sum.elim x (ofLex p))).mpr ?_
      have := (hbit (ofLex p) hp').mpr h
      simp only [digRel, Fin.append_left, Fin.append_right]
      exact this

/-! ### The tests -/

section Terms

variable {s ℓ : ℕ}

/-- **A system given by arithmetic terms**: an entry is the value of a term in
two `s`-tuples, an entry of the right-hand side the value of a term in one. -/
noncomputable def sysOf (aT : ATerm (K.sum Language.order) (Fin s ⊕ Fin s))
    (yT : ATerm (K.sum Language.order) (Fin s)) : Sys K s where
  a _ _ _ I J := aT.eval (Sum.elim I J)
  y _ _ _ I := yT.eval I

/-- The first of four blocks. -/
def q4a {a b c d : ℕ} : Fin a → Fin (a + b + c + d) :=
  fun k => Fin.castAdd d (Fin.castAdd c (Fin.castAdd b k))

/-- The second of four blocks. -/
def q4b {a b c d : ℕ} : Fin b → Fin (a + b + c + d) :=
  fun k => Fin.castAdd d (Fin.castAdd c (Fin.natAdd a k))

/-- The third of four blocks. -/
def q4c {a b c d : ℕ} : Fin c → Fin (a + b + c + d) :=
  fun k => Fin.castAdd d (Fin.natAdd (a + b) k)

/-- The fourth of four blocks. -/
def q4d {a b c d : ℕ} : Fin d → Fin (a + b + c + d) :=
  fun k => Fin.natAdd (a + b + c) k

/-- The first of three blocks. -/
def q3a {a b c : ℕ} : Fin a → Fin (a + b + c) := fun k => Fin.castAdd c (Fin.castAdd b k)

/-- The second of three blocks. -/
def q3b {a b c : ℕ} : Fin b → Fin (a + b + c) := fun k => Fin.castAdd c (Fin.natAdd a k)

/-- The third of three blocks. -/
def q3c {a b c : ℕ} : Fin c → Fin (a + b + c) := fun k => Fin.natAdd (a + b) k

variable (e₀ : StepDef (K.sum Language.order))

/-- The ordered vocabulary, in the vocabulary of the tower. -/
abbrev ιT : K.sum Language.order →ᴸ (K.sum Language.order).sum e₀.B.lang := LHom.sumInl

/-- “The tuple codes a prime.” -/
noncomputable def prT : ATerm ((K.sum Language.order).sum e₀.B.lang) (Fin ℓ) :=
  ATerm.primeT (ιT e₀) 1 0 id

/-- “The last tuple codes the residue of the entry at the middle ones modulo
the first.” -/
noncomputable def resAT (aT : ATerm (K.sum Language.order) (Fin s ⊕ Fin s)) :
    ATerm ((K.sum Language.order).sum e₀.B.lang) (Fin (ℓ + s + s + ℓ)) :=
  ATerm.eqT (ATerm.rankT (ιT e₀) ℓ q4d)
    (.mod ((aT.onLHom (ιT e₀)).relabel (Sum.elim q4b q4c)) (ATerm.rankT (ιT e₀) ℓ q4a))

/-- “The last tuple codes the residue of the entry of the right-hand side at
the middle one modulo the first.” -/
noncomputable def resYT (yT : ATerm (K.sum Language.order) (Fin s)) :
    ATerm ((K.sum Language.order).sum e₀.B.lang) (Fin (ℓ + s + ℓ)) :=
  ATerm.eqT (ATerm.rankT (ιT e₀) ℓ q3c)
    (.mod ((yT.onLHom (ιT e₀)).relabel q3b) (ATerm.rankT (ιT e₀) ℓ q3a))

/-- A sum modulo the prime. -/
noncomputable def addT : ATerm ((K.sum Language.order).sum e₀.B.lang) (Fin (ℓ + ℓ + ℓ + ℓ)) :=
  .mul (ATerm.ltT (ATerm.rankT (ιT e₀) ℓ q4b) (ATerm.rankT (ιT e₀) ℓ q4a))
    (ATerm.eqT (ATerm.rankT (ιT e₀) ℓ q4d)
      (.mod (.add (ATerm.rankT (ιT e₀) ℓ q4b) (ATerm.rankT (ιT e₀) ℓ q4c))
        (ATerm.rankT (ιT e₀) ℓ q4a)))

/-- A product modulo the prime. -/
noncomputable def mulT : ATerm ((K.sum Language.order).sum e₀.B.lang) (Fin (ℓ + ℓ + ℓ + ℓ)) :=
  ATerm.eqT (ATerm.rankT (ιT e₀) ℓ q4d)
    (.mod (.mul (ATerm.rankT (ιT e₀) ℓ q4b) (ATerm.rankT (ιT e₀) ℓ q4c))
      (ATerm.rankT (ιT e₀) ℓ q4a))

/-- An inverse modulo the prime. -/
noncomputable def invT : ATerm ((K.sum Language.order).sum e₀.B.lang) (Fin (ℓ + ℓ + ℓ)) :=
  .mul (ATerm.ltT (ATerm.rankT (ιT e₀) ℓ q3c) (ATerm.rankT (ιT e₀) ℓ q3a))
    (ATerm.eqT (.mod (.mul (ATerm.rankT (ιT e₀) ℓ q3b) (ATerm.rankT (ιT e₀) ℓ q3c))
      (ATerm.rankT (ιT e₀) ℓ q3a)) (.const 1))

section Eval

variable {e₀} (A : Type) [K.Structure A] [LinearOrder A] [Finite A]

private theorem rankT_eval {γ : Type} (f : Fin ℓ → γ) (v : γ → A) :
    @ATerm.eval _ A (ctxStr e₀ A) _ (ATerm.rankT (ιT e₀) ℓ f) v = rk (v ∘ f) := by
  let := e₀.B.structure (e₀.inflLimit A)
  exact ATerm.eval_rankT (ιT e₀) f v

theorem eval_prT (x : Fin ℓ → A) :
    @ATerm.eval _ A (ctxStr e₀ A) _ (prT (ℓ := ℓ) e₀) x = if (rk x).Prime then 1 else 0 := by
  let := e₀.B.structure (e₀.inflLimit A)
  refine (ATerm.eval_primeT (ιT e₀) (c₀ := 1) 0 id x).trans ?_
  have h : ATerm.codeVal 1 ((0 : Fin 1), x ∘ id) = rk x := by simp [ATerm.codeVal, rk]
  rw [h]

theorem eval_resAT (aT : ATerm (K.sum Language.order) (Fin s ⊕ Fin s))
    (x : Fin (ℓ + s + s + ℓ) → A) :
    @ATerm.eval _ A (ctxStr e₀ A) _ (resAT e₀ aT) x =
      if rk (x ∘ q4d) = aT.eval (Sum.elim (x ∘ q4b) (x ∘ q4c)) % rk (x ∘ q4a) then 1 else 0 := by
  let := e₀.B.structure (e₀.inflLimit A)
  simp only [resAT, ATerm.eval_eqT, ATerm.eval, rankT_eval, ATerm.eval_relabel,
    ATerm.eval_onLHom, Sum.comp_elim]

theorem eval_resYT (yT : ATerm (K.sum Language.order) (Fin s)) (x : Fin (ℓ + s + ℓ) → A) :
    @ATerm.eval _ A (ctxStr e₀ A) _ (resYT e₀ yT) x =
      if rk (x ∘ q3c) = yT.eval (x ∘ q3b) % rk (x ∘ q3a) then 1 else 0 := by
  let := e₀.B.structure (e₀.inflLimit A)
  simp only [resYT, ATerm.eval_eqT, ATerm.eval, rankT_eval, ATerm.eval_relabel,
    ATerm.eval_onLHom]

theorem eval_addT (x : Fin (ℓ + ℓ + ℓ + ℓ) → A) :
    @ATerm.eval _ A (ctxStr e₀ A) _ (addT e₀) x =
      if rk (x ∘ q4b) < rk (x ∘ q4a) ∧
        rk (x ∘ q4d) = (rk (x ∘ q4b) + rk (x ∘ q4c)) % rk (x ∘ q4a) then 1 else 0 := by
  let := e₀.B.structure (e₀.inflLimit A)
  simp only [addT, ATerm.eval_eqT, ATerm.eval_ltT, ATerm.eval, rankT_eval]
  split_ifs <;> simp_all

theorem eval_mulT (x : Fin (ℓ + ℓ + ℓ + ℓ) → A) :
    @ATerm.eval _ A (ctxStr e₀ A) _ (mulT e₀) x =
      if rk (x ∘ q4d) = rk (x ∘ q4b) * rk (x ∘ q4c) % rk (x ∘ q4a) then 1 else 0 := by
  let := e₀.B.structure (e₀.inflLimit A)
  simp only [mulT, ATerm.eval_eqT, ATerm.eval, rankT_eval]

theorem eval_invT (x : Fin (ℓ + ℓ + ℓ) → A) :
    @ATerm.eval _ A (ctxStr e₀ A) _ (invT e₀) x =
      if rk (x ∘ q3c) < rk (x ∘ q3a) ∧ rk (x ∘ q3b) * rk (x ∘ q3c) % rk (x ∘ q3a) = 1
        then 1 else 0 := by
  let := e₀.B.structure (e₀.inflLimit A)
  simp only [invT, ATerm.eval_eqT, ATerm.eval_ltT, ATerm.eval, rankT_eval]
  split_ifs <;> simp_all

end Eval

/-- A test with values `0` and `1`, as a proposition. -/
private theorem and_ite_iff (q p : Prop) [Decidable p] :
    (q ∧ p) ↔ (q ∧ (if p then 1 else 0) = 1) := by
  split_ifs with h <;> simp [h]

private theorem ite_le_one (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by
  split_ifs <;> simp

/-- **The relations the sweeps read, in a tower**: for a system given by
arithmetic terms, an extension of any tower computes primality, the residues
of the system and the arithmetic modulo the primes coded by `ℓ`-tuples. -/
theorem exists_rels (aT : ATerm (K.sum Language.order) (Fin s ⊕ Fin s))
    (yT : ATerm (K.sum Language.order) (Fin s)) :
    ∃ (e : StepDef (K.sum Language.order)) (_ : e₀.Ext e), Nonempty (Rels (sysOf aT yT) e ℓ) := by
  let w := max (max ((prT (ℓ := ℓ) e₀).width) ((resAT (ℓ := ℓ) e₀ aT).width))
    (max (max ((resYT (ℓ := ℓ) e₀ yT).width) ((addT (ℓ := ℓ) e₀).width))
      (max ((mulT (ℓ := ℓ) e₀).width) ((invT (ℓ := ℓ) e₀).width)))
  have hPr : Addable e₀ fun A _ _ (P : Fin ℓ → A) => PrS A P :=
    addable_of_aterm e₀ (w := w) (prT e₀) (by simp only [w]; omega) _
      (fun A _ _ _ _ x => by rw [eval_prT]; exact ite_le_one _)
      fun A _ _ _ _ x => by rw [eval_prT]; exact and_ite_iff _ _
  have hA : Addable e₀ fun A _ _ (x : Fin (ℓ + s + s + ℓ) → A) =>
      ResAS (sysOf aT yT) A (sl1 (sl1 (sl1 x))) (sl2 (sl1 (sl1 x))) (sl2 (sl1 x)) (sl2 x) :=
    addable_of_aterm e₀ (w := w) (resAT e₀ aT) (by simp only [w]; omega) _
      (fun A _ _ _ _ x => by rw [eval_resAT]; exact ite_le_one _)
      fun A _ _ _ _ x => by rw [eval_resAT]; exact and_ite_iff _ _
  have hY : Addable e₀ fun A _ _ (x : Fin (ℓ + s + ℓ) → A) =>
      ResYS (sysOf aT yT) A (sl1 (sl1 x)) (sl2 (sl1 x)) (sl2 x) :=
    addable_of_aterm e₀ (w := w) (resYT e₀ yT) (by simp only [w]; omega) _
      (fun A _ _ _ _ x => by rw [eval_resYT]; exact ite_le_one _)
      fun A _ _ _ _ x => by rw [eval_resYT]; exact and_ite_iff _ _
  have hAdd : Addable e₀ fun A _ _ (x : Fin (ℓ + ℓ + ℓ + ℓ) → A) =>
      AddS (sl1 (sl1 (sl1 x))) (sl2 (sl1 (sl1 x))) (sl2 (sl1 x)) (sl2 x) :=
    addable_of_aterm e₀ (w := w) (addT e₀) (by simp only [w]; omega) _
      (fun A _ _ _ _ x => by rw [eval_addT]; exact ite_le_one _)
      fun A _ _ _ _ x => by
        rw [eval_addT, ← and_ite_iff]
        exact Iff.rfl
  have hMul : Addable e₀ fun A _ _ (x : Fin (ℓ + ℓ + ℓ + ℓ) → A) =>
      MulS (sl1 (sl1 (sl1 x))) (sl2 (sl1 (sl1 x))) (sl2 (sl1 x)) (sl2 x) :=
    addable_of_aterm e₀ (w := w) (mulT e₀) (by simp only [w]; omega) _
      (fun A _ _ _ _ x => by rw [eval_mulT]; exact ite_le_one _)
      fun A _ _ _ _ x => by rw [eval_mulT]; exact and_ite_iff _ _
  have hInv : Addable e₀ fun A _ _ (x : Fin (ℓ + ℓ + ℓ) → A) =>
      InvS (sl1 (sl1 x)) (sl2 (sl1 x)) (sl2 x) :=
    addable_of_aterm e₀ (w := w) (invT e₀) (by simp only [w]; omega) _
      (fun A _ _ _ _ x => by rw [eval_invT]; exact ite_le_one _)
      fun A _ _ _ _ x => by
        rw [eval_invT, ← and_ite_iff]
        exact Iff.rfl
  obtain ⟨e₁, x₁, j₁, h₁⟩ := hPr e₀ (StepDef.Ext.refl e₀)
  obtain ⟨e₂, x₂, j₂, h₂⟩ := hA e₁ x₁
  obtain ⟨e₃, x₃, j₃, h₃⟩ := hY e₂ (x₁.trans x₂)
  obtain ⟨e₄, x₄, j₄, h₄⟩ := hAdd e₃ ((x₁.trans x₂).trans x₃)
  obtain ⟨e₅, x₅, j₅, h₅⟩ := hMul e₄ (((x₁.trans x₂).trans x₃).trans x₄)
  obtain ⟨e₆, x₆, j₆, h₆⟩ := hInv e₅ ((((x₁.trans x₂).trans x₃).trans x₄).trans x₅)
  refine ⟨e₆, ((((x₁.trans x₂).trans x₃).trans x₄).trans x₅).trans x₆, ⟨?_⟩⟩
  exact
    { pr := ((((x₂.trans x₃).trans x₄).trans x₅).trans x₆).sym j₁
      resA := (((x₃.trans x₄).trans x₅).trans x₆).sym j₂
      resY := ((x₄.trans x₅).trans x₆).sym j₃
      add := (x₅.trans x₆).sym j₄
      mul := x₆.sym j₅
      inv := j₆
      pr_c := h₁.ext _
      resA_c := h₂.ext _
      resY_c := h₃.ext _
      add_c := h₄.ext _
      mul_c := h₅.ext _
      inv_c := h₆ }

end Terms

end Solve

end DescriptiveComplexity
