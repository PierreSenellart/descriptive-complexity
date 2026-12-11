/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Digits.Term
public import DescriptiveComplexity.Counting.Digits.Sub
public import DescriptiveComplexity.Counting.Digits.Div
public import DescriptiveComplexity.Counting.Digits.Bounds
import Mathlib.SetTheory.Cardinal.NatCard
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.Counting.Digits.Term
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.SecondOrderBlockHom

/-!
# Arithmetic terms: quantitative terms with difference, quotient and remainder

A term of quantitative first-order logic (`DescriptiveComplexity.QTerm`) is
built from formulas and constants by sums and products, binary and over the
tuples of the structure. An **arithmetic term**
(`DescriptiveComplexity.ATerm`) has three more operations, the truncated
difference, the quotient and the remainder of natural numbers. They are not
operations of the logic of [Arenas, Muñoz, Riveros 2020][arenas2020descriptive],
whose terms are monotone, but they are computable in polynomial time, and this
file proves the part of that statement the tower of inductions is about:

`DescriptiveComplexity.Digits.dig_aterm`: the binary digits of the value of an
arithmetic term over the ordered vocabulary can be added to any tower, on the
structures with at least two elements.

Unlike sums and products, the three new operations cannot be computed modulo
`2 ^ (n ^ ℓ)`, so the statement fixes `ℓ` large enough for every number
subtracted or divided in the term to have its digits among the `ℓ`-tuples
(`DescriptiveComplexity.ATerm.width`). That is possible on the structures with
at least two elements only, a one-element structure having a single tuple of
each length; there the family is zero, and the value is to be read otherwise.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-- Terms of quantitative first-order logic extended with the truncated
difference, the quotient and the remainder. -/
inductive ATerm (L : Language.{0, 0}) : Type → Type 1
  /-- A formula: `1` when it holds, `0` when it does not. -/
  | ind {α : Type} (φ : L.Formula α) : ATerm L α
  /-- A constant. -/
  | const {α : Type} (s : ℕ) : ATerm L α
  /-- A sum. -/
  | add {α : Type} (s t : ATerm L α) : ATerm L α
  /-- A product. -/
  | mul {α : Type} (s t : ATerm L α) : ATerm L α
  /-- A truncated difference. -/
  | sub {α : Type} (s t : ATerm L α) : ATerm L α
  /-- A quotient. -/
  | div {α : Type} (s t : ATerm L α) : ATerm L α
  /-- A remainder. -/
  | mod {α : Type} (s t : ATerm L α) : ATerm L α
  /-- The sum over the `n`-tuples of elements of the structure. -/
  | sum {α : Type} (n : ℕ) (t : ATerm L (α ⊕ Fin n)) : ATerm L α
  /-- The product over the `n`-tuples of elements of the structure. -/
  | prod {α : Type} (n : ℕ) (t : ATerm L (α ⊕ Fin n)) : ATerm L α

namespace ATerm

variable {L : Language.{0, 0}}

open Classical in
/-- The value of a term in a structure, under a valuation. -/
noncomputable def eval {A : Type} [L.Structure A] : ∀ {α : Type}, ATerm L α → (α → A) → ℕ
  | _, ind φ, v => if φ.Realize v then 1 else 0
  | _, const s, _ => s
  | _, add s t, v => s.eval v + t.eval v
  | _, mul s t, v => s.eval v * t.eval v
  | _, sub s t, v => s.eval v - t.eval v
  | _, div s t, v => s.eval v / t.eval v
  | _, mod s t, v => s.eval v % t.eval v
  | _, sum _ t, v => ∑ᶠ w : Fin _ → A, t.eval (Sum.elim v w)
  | _, prod _ t, v => ∏ᶠ w : Fin _ → A, t.eval (Sum.elim v w)

/-- The value of a closed term. -/
noncomputable def value (t : ATerm L Empty) (A : Type) [L.Structure A] : ℕ :=
  t.eval (A := A) default

/-- A term of quantitative first-order logic, as an arithmetic term. -/
def ofQTerm : ∀ {α : Type}, QTerm L α → ATerm L α
  | _, .ind φ => ind φ
  | _, .const s => const s
  | _, .add s t => add (ofQTerm s) (ofQTerm t)
  | _, .mul s t => mul (ofQTerm s) (ofQTerm t)
  | _, .sum n t => sum n (ofQTerm t)
  | _, .prod n t => prod n (ofQTerm t)

theorem eval_ofQTerm {A : Type} [L.Structure A] {α : Type} (t : QTerm L α) (v : α → A) :
    (ofQTerm t).eval v = t.eval v := by
  induction t with
  | ind φ => rfl
  | const s => rfl
  | add s t hs ht => simp only [ofQTerm, eval, QTerm.eval, hs, ht]
  | mul s t hs ht => simp only [ofQTerm, eval, QTerm.eval, hs, ht]
  | sum n t ht => simp only [ofQTerm, eval, QTerm.eval, ht]
  | prod n t ht => simp only [ofQTerm, eval, QTerm.eval, ht]

/-- Renaming the free variables of a term. -/
def relabel : ∀ {α : Type}, ATerm L α → ∀ {β : Type}, (α → β) → ATerm L β
  | _, ind φ, _, f => ind (φ.relabel f)
  | _, const s, _, _ => const s
  | _, add s t, _, f => add (s.relabel f) (t.relabel f)
  | _, mul s t, _, f => mul (s.relabel f) (t.relabel f)
  | _, sub s t, _, f => sub (s.relabel f) (t.relabel f)
  | _, div s t, _, f => div (s.relabel f) (t.relabel f)
  | _, mod s t, _, f => mod (s.relabel f) (t.relabel f)
  | _, sum n t, _, f => sum n (t.relabel (Sum.map f id))
  | _, prod n t, _, f => prod n (t.relabel (Sum.map f id))

theorem eval_relabel {A : Type} [L.Structure A] {α : Type} (t : ATerm L α) :
    ∀ {β : Type} (f : α → β) (v : β → A), (t.relabel f).eval v = t.eval (v ∘ f) := by
  induction t with
  | ind φ =>
    intro β f v
    by_cases h : φ.Realize (v ∘ f) <;> simp [relabel, eval, Formula.realize_relabel, h]
  | const s => intro β f v; rfl
  | add s t hs ht => intro β f v; simp only [relabel, eval, hs, ht]
  | mul s t hs ht => intro β f v; simp only [relabel, eval, hs, ht]
  | sub s t hs ht => intro β f v; simp only [relabel, eval, hs, ht]
  | div s t hs ht => intro β f v; simp only [relabel, eval, hs, ht]
  | mod s t hs ht => intro β f v; simp only [relabel, eval, hs, ht]
  | sum n t ht =>
    intro β f v
    simp only [relabel, eval, ht, Sum.elim_comp_map, Function.comp_id]
  | prod n t ht =>
    intro β f v
    simp only [relabel, eval, ht, Sum.elim_comp_map, Function.comp_id]

/-- A term, its formulas read in a larger vocabulary. -/
def onLHom {L' : Language.{0, 0}} (Φ : L →ᴸ L') : ∀ {α : Type}, ATerm L α → ATerm L' α
  | _, ind φ => ind (Φ.onFormula φ)
  | _, const s => const s
  | _, add s t => add (s.onLHom Φ) (t.onLHom Φ)
  | _, mul s t => mul (s.onLHom Φ) (t.onLHom Φ)
  | _, sub s t => sub (s.onLHom Φ) (t.onLHom Φ)
  | _, div s t => div (s.onLHom Φ) (t.onLHom Φ)
  | _, mod s t => mod (s.onLHom Φ) (t.onLHom Φ)
  | _, sum n t => sum n (t.onLHom Φ)
  | _, prod n t => prod n (t.onLHom Φ)

theorem eval_onLHom {L' : Language.{0, 0}} (Φ : L →ᴸ L') {A : Type} [L.Structure A]
    [L'.Structure A] [Φ.IsExpansionOn A] {α : Type} (t : ATerm L α) (v : α → A) :
    (t.onLHom Φ).eval v = t.eval v := by
  induction t with
  | ind φ => by_cases h : φ.Realize v <;> simp [onLHom, eval, LHom.realize_onFormula, h]
  | const s => rfl
  | add s t hs ht => simp only [onLHom, eval, hs, ht]
  | mul s t hs ht => simp only [onLHom, eval, hs, ht]
  | sub s t hs ht => simp only [onLHom, eval, hs, ht]
  | div s t hs ht => simp only [onLHom, eval, hs, ht]
  | mod s t hs ht => simp only [onLHom, eval, hs, ht]
  | sum n t ht => simp only [onLHom, eval, ht]
  | prod n t ht => simp only [onLHom, eval, ht]

/-! ### The size of the value -/

/-- A term of quantitative first-order logic above an arithmetic term: a
difference, a quotient and a remainder are replaced by their first operand. -/
def upper : ∀ {α : Type}, ATerm L α → QTerm L α
  | _, ind φ => .ind φ
  | _, const s => .const s
  | _, add s t => .add (upper s) (upper t)
  | _, mul s t => .mul (upper s) (upper t)
  | _, sub s _ => upper s
  | _, div s _ => upper s
  | _, mod s _ => upper s
  | _, sum n t => .sum n (upper t)
  | _, prod n t => .prod n (upper t)

theorem eval_le_upper {A : Type} [L.Structure A] [Finite A] {α : Type} (t : ATerm L α)
    (v : α → A) : t.eval v ≤ (upper t).eval v := by
  induction t with
  | ind φ => exact le_rfl
  | const s => exact le_rfl
  | add s t hs ht => exact Nat.add_le_add (hs v) (ht v)
  | mul s t hs ht => exact Nat.mul_le_mul (hs v) (ht v)
  | sub s t hs _ => exact (Nat.sub_le _ _).trans (hs v)
  | div s t hs _ => exact (Nat.div_le_self _ _).trans (hs v)
  | mod s t hs _ => exact (Nat.mod_le _ _).trans (hs v)
  | sum n t ht =>
    let := Fintype.ofFinite (Fin n → A)
    simp only [eval, upper, QTerm.eval, finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun w _ => ht _
  | prod n t ht =>
    let := Fintype.ofFinite (Fin n → A)
    simp only [eval, upper, QTerm.eval, finprod_eq_prod_of_fintype]
    exact Finset.prod_le_prod fun w _ => ht _

/-- A number of digits sufficient for the value of a term: the value is below
`2 ^ (n ^ t.bound)` on the structures with `n ≥ 2` elements. -/
noncomputable def bound {α : Type} (t : ATerm L α) : ℕ :=
  Classical.choose (upper t).exists_bound

theorem eval_lt_bound {α : Type} (t : ATerm L α) (A : Type) [L.Structure A] [Finite A]
    (hn : 2 ≤ Nat.card A) (v : α → A) : t.eval v < 2 ^ (Nat.card A ^ t.bound) :=
  lt_of_le_of_lt (eval_le_upper t v) (Classical.choose_spec (upper t).exists_bound A hn v)

/-- A number of digits sufficient for every number subtracted, divided or
reduced in a term. -/
noncomputable def width : ∀ {α : Type}, ATerm L α → ℕ
  | _, ind _ => 0
  | _, const _ => 0
  | _, add s t => max (width s) (width t)
  | _, mul s t => max (width s) (width t)
  | _, sub s t => max (max s.bound t.bound) (max (width s) (width t))
  | _, div s t => max (max s.bound t.bound) (max (width s) (width t))
  | _, mod s t => max (max s.bound t.bound) (max (width s) (width t))
  | _, sum _ t => width t
  | _, prod _ t => width t

end ATerm

namespace Digits

variable {K : Language.{0, 0}}

/-! ### One-element structures set apart -/

/-- “The structure has at most one element.” -/
noncomputable def oneElF {N : Language.{0, 0}} {γ : Type} : N.Formula γ :=
  Formula.iAlls (Fin 2) (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))

theorem realize_oneElF {N : Language.{0, 0}} {γ : Type} {A : Type} [N.Structure A]
    (v : γ → A) : (oneElF : N.Formula γ).Realize v ↔ Subsingleton A := by
  rw [oneElF, Formula.realize_iAlls]
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have := h ![a, b]
    rwa [Formula.realize_equal] at this
  · intro h i
    rw [Formula.realize_equal]
    exact Subsingleton.elim _ _

open Classical in
/-- A family of numbers, set to zero on the structures with at most one
element. -/
noncomputable def guard {a : ℕ} (F : Fam K a) : Fam K a :=
  fun A _ _ w => if Subsingleton A then 0 else F A w

variable {e₀ : StepDef (K.sum Language.order)} {ℓ : ℕ}

/-- **Closure under setting the one-element structures apart.** -/
theorem Dig.guard {a : ℕ} {F : Fam K a} (hF : Dig e₀ ℓ F) : Dig e₀ ℓ (guard F) := by
  intro e x
  obtain ⟨e₁, y₁, jF, hjF⟩ := hF e x
  obtain ⟨e₂, y₂, j, hj⟩ := exists_ext_of_num e₁ (∼oneElF ⊓ numAt jF id) (Digits.guard F)
    (fun A _ _ _ _ w p => by
      have h1 := realize_numAt hjF A id w p
      let := e₁.B.structure (e₁.inflLimit A)
      refine Formula.realize_inf.trans ?_
      rw [Formula.realize_not, realize_oneElF, h1]
      classical
      simp only [Digits.guard, id]
      by_cases hs : Subsingleton A
      · rw [ite_eq_left hs]
        exact iff_of_false (fun h => h.1 hs) (bitsOf_zero _)
      · rw [ite_eq_right hs]
        exact and_iff_right hs)
  exact ⟨e₂, y₁.trans y₂, j, hj⟩

/-- A guarded family is below `2 ^ |P|` as soon as the family is on the
structures with at least two elements. -/
theorem guard_lt {a : ℕ} {F : Fam K a} {b : ℕ}
    (h : ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A], 2 ≤ Nat.card A →
      ∀ w : Fin a → A, F A w < 2 ^ (Nat.card A ^ b)) (hb : b ≤ ℓ)
    (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (w : Fin a → A) :
    guard F A w < 2 ^ Nat.card (Lex (Fin ℓ → A)) := by
  classical
  simp only [guard]
  by_cases hs : Subsingleton A
  · rw [ite_eq_left hs]
    exact Nat.pos_of_ne_zero (by positivity)
  · rw [ite_eq_right hs]
    have hn : 2 ≤ Nat.card A := by
      exact Finite.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hs)
    have hcard : Nat.card (Lex (Fin ℓ → A)) = Nat.card A ^ ℓ := by
      rw [show Nat.card (Lex (Fin ℓ → A)) = Nat.card (Fin ℓ → A) from rfl, Nat.card_fun,
        Nat.card_fin]
    rw [hcard]
    exact lt_of_lt_of_le (h A hn w) (QTerm.exp_mono hn hb)

/-! ### The digits of an arithmetic term -/

variable (e₀) in
/-- The value of an arithmetic term over a tower, as a family of numbers: its
free variables are read off the parameters through `f`. -/
noncomputable def atermFam {α : Type} (t : ATerm ((K.sum Language.order).sum e₀.B.lang) α)
    {a : ℕ} (f : α → Fin a) : Fam K a :=
  fun A _ _ w => @ATerm.eval _ A (ctxStr e₀ A) α t fun y => w (f y)

private theorem atermFam_lt {α : Type} (t : ATerm ((K.sum Language.order).sum e₀.B.lang) α)
    {a : ℕ} (f : α → Fin a) (hb : t.bound ≤ ℓ) (A : Type) [K.Structure A] [LinearOrder A]
    [Finite A] [Nonempty A] (w : Fin a → A) :
    guard (atermFam e₀ t f) A w < 2 ^ Nat.card (Lex (Fin ℓ → A)) :=
  guard_lt (fun A _ _ _ hn _ => @ATerm.eval_lt_bound _ _ t A (ctxStr e₀ A) _ hn _) hb A w

/-- **The digits of the value of an arithmetic term can be added to any
tower**, on the structures with at least two elements, as soon as the
`ℓ`-tuples are enough positions for the numbers it subtracts and divides. -/
theorem dig_aterm {α : Type} (t : ATerm ((K.sum Language.order).sum e₀.B.lang) α) :
    ∀ {a : ℕ} (f : α → Fin a), t.width ≤ ℓ → Dig e₀ ℓ (guard (atermFam e₀ t f)) := by
  classical
  induction t with
  | ind φ =>
    intro a f _
    refine Dig.guard fun e x => ?_
    refine exists_ext_of_num e
      (Formula.relabel (fun y => Sum.inl (f y))
          ((LHom.sumMap (LHom.id (K.sum Language.order))
            (SOBlock.homLHom x.emb x.arity_emb)).onFormula φ) ⊓
        LHom.sumInl.onFormula (minTupF Sum.inr)) _ (fun A _ _ _ _ w p => ?_)
    have hφ := SOBlock.realize_homFormula (L := K.sum Language.order) x.emb x.arity_emb
      (e.inflLimit A) φ (fun y => w (f y))
    rw [x.limit A] at hφ
    let := e.B.structure (e.inflLimit A)
    refine Formula.realize_inf.trans (Iff.trans (and_congr (Formula.realize_relabel.trans hφ)
      ((LHom.realize_onFormula
        (LHom.sumInl : K.sum Language.order →ᴸ (K.sum Language.order).sum e.B.lang) _).trans
        ((realize_minTupF (L := K) (v := Sum.elim w p) Sum.inr).trans
          ((tup_isBot_iff (t := p)).symm.trans (tupBits_one p).symm)))) ?_)
    exact (bitsOf_ite _ 1 (toLex p)).symm
  | const s =>
    intro a f _
    exact Dig.guard (Dig.const s)
  | add s t hs ht =>
    intro a f hw
    refine Dig.congr (fun A _ _ w => ?_)
      (Dig.add (hs f ((le_max_left _ _).trans hw)) (ht f ((le_max_right _ _).trans hw)))
    simp only [guard, atermFam, ATerm.eval]
    split_ifs <;> rfl
  | mul s t hs ht =>
    intro a f hw
    refine Dig.congr (fun A _ _ w => ?_)
      (Dig.mul (hs f ((le_max_left _ _).trans hw)) (ht f ((le_max_right _ _).trans hw)))
    simp only [guard, atermFam, ATerm.eval]
    split_ifs <;> simp
  | sub s t hs ht =>
    intro a f hw
    have hw' : max (max s.bound t.bound) (max s.width t.width) ≤ ℓ := hw
    refine Dig.congr (fun A _ _ w => ?_)
      (Dig.tsub (hs f (by omega)) (ht f (by omega))
        (atermFam_lt s f (by omega)) (atermFam_lt t f (by omega)))
    simp only [guard, atermFam, ATerm.eval]
    split_ifs <;> rfl
  | div s t hs ht =>
    intro a f hw
    have hw' : max (max s.bound t.bound) (max s.width t.width) ≤ ℓ := hw
    refine Dig.congr (fun A _ _ w => ?_)
      (Dig.div (hs f (by omega)) (ht f (by omega))
        (atermFam_lt s f (by omega)) (atermFam_lt t f (by omega)))
    simp only [guard, atermFam, ATerm.eval]
    split_ifs <;> simp
  | mod s t hs ht =>
    intro a f hw
    have hw' : max (max s.bound t.bound) (max s.width t.width) ≤ ℓ := hw
    refine Dig.congr (fun A _ _ w => ?_)
      (Dig.mod (hs f (by omega)) (ht f (by omega))
        (atermFam_lt s f (by omega)) (atermFam_lt t f (by omega)))
    simp only [guard, atermFam, ATerm.eval]
    split_ifs <;> simp
  | sum n t ht =>
    intro a f hw
    refine Dig.congr (fun A _ _ w => ?_)
      (Dig.sum (m := n) (ht (Sum.elim (fun y => Fin.castAdd n (f y)) (Fin.natAdd a)) hw))
    simp only [guard, atermFam, ATerm.eval]
    split_ifs with hs
    · exact finsum_zero
    · refine finsum_congr fun u => ?_
      refine congrArg (@ATerm.eval _ A (ctxStr e₀ A) _ t) (funext fun y => ?_)
      rcases y with y | y <;> simp
  | prod n t ht =>
    intro a f hw
    refine Dig.congr (fun A _ _ w => ?_)
      (Dig.prod (m := n) (Dig.guard (Dig.one a))
        (ht (Sum.elim (fun y => Fin.castAdd n (f y)) (Fin.natAdd a)) hw))
    simp only [guard, atermFam, ATerm.eval]
    split_ifs with hs
    · exact zero_mul _
    · rw [one_mul]
      refine finprod_congr fun u => ?_
      refine congrArg (@ATerm.eval _ A (ctxStr e₀ A) _ t) (funext fun y => ?_)
      rcases y with y | y <;> simp

end Digits

end DescriptiveComplexity
