/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Digits.Closure
public import DescriptiveComplexity.Counting.Quantitative
public import DescriptiveComplexity.FixedPointInflationary
import all DescriptiveComplexity.Counting.Digits.Closure

/-!
# Least fixed points on top of a tower

A tower of inductions (`DescriptiveComplexity.Counting.Digits.Tower`) takes a
least fixed point as one more stratum: the rules of a Horn program whose
guards read the relations already computed are an inflationary induction over
the expanded vocabulary (`DescriptiveComplexity.hornStepDef`), and its limit is
the least fixed point of the rules at the limit of the tower
(`DescriptiveComplexity.Digits.exists_ext_of_rules`). Since a guard is an
arbitrary formula, the rules may negate what is below them: this is the
stratified composition of fixed points.

* `DescriptiveComplexity.Digits.Addable`: a relation that can be added to any
  tower above a given one, the notion `DescriptiveComplexity.Digits.Dig` is the
  instance of for the digits of a number;
* `DescriptiveComplexity.Digits.Addable.family`: finitely many such relations
  are added by one extension;
* `DescriptiveComplexity.Digits.addable_lfp`: the relations of the least fixed
  point of rules over the ordered vocabulary are of this kind.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace QTerm

variable {L L' : Language.{0, 0}}

/-- A term, its formulas read in a larger vocabulary. -/
def onLHom (Φ : L →ᴸ L') : ∀ {α : Type}, QTerm L α → QTerm L' α
  | _, ind φ => ind (Φ.onFormula φ)
  | _, const s => const s
  | _, add s t => add (s.onLHom Φ) (t.onLHom Φ)
  | _, mul s t => mul (s.onLHom Φ) (t.onLHom Φ)
  | _, sum n t => sum n (t.onLHom Φ)
  | _, prod n t => prod n (t.onLHom Φ)

theorem eval_onLHom (Φ : L →ᴸ L') {A : Type} [L.Structure A] [L'.Structure A]
    [Φ.IsExpansionOn A] {α : Type} (t : QTerm L α) (v : α → A) :
    (t.onLHom Φ).eval v = t.eval v := by
  induction t with
  | ind φ => by_cases h : φ.Realize v <;> simp [onLHom, eval, LHom.realize_onFormula, h]
  | const s => rfl
  | add s t hs ht => simp only [onLHom, eval, hs, ht]
  | mul s t hs ht => simp only [onLHom, eval, hs, ht]
  | sum n t ht => simp only [onLHom, eval, ht]
  | prod n t ht => simp only [onLHom, eval, ht]

end QTerm

namespace Digits

variable {K : Language.{0, 0}}

/-! ### A least fixed point as a stratum -/

/-- **The least fixed point of rules over a tower is computed by an extension
of it**: the relation variables of the rules are among those of the extension,
with the least fixed point of the rules, read at the limit of the tower, as
their limit. -/
theorem exists_ext_of_rules (e : StepDef (K.sum Language.order)) {B : SOBlock} {n : ℕ}
    (rules : List (HornClause ((K.sum Language.order).sum e.B.lang) B n)) :
    ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e') (emb : B.ι → e'.B.ι)
      (har : ∀ i, e'.B.arity (emb i) = B.arity i),
      ∀ (A : Type) [K.Structure A] [LinearOrder A] [Finite A],
        SOBlock.homAssign emb har (e'.inflLimit A) =
          @lfpAssign _ B n A (ctxStr e A) rules := by
  refine ⟨e.stratify (hornStepDef rules), StepDef.Ext.stratify e _, fun i => .inr i,
    fun _ => rfl, fun A _ _ _ => ?_⟩
  funext i x
  exact propext ((e.inflLimit_stratify_inr (hornStepDef rules) A i x).trans
    (iff_of_eq (congrFun (congrFun
      (@inflLimit_hornStepDef _ B n rules A (ctxStr e A)) i) x)))

/-! ### Relations that can be added to any tower -/

section Addable

variable (e₀ : StepDef (K.sum Language.order))

/-- **The relation `R` can be added to any tower above `e₀`.** -/
def Addable {r : ℕ} (R : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin r → A) → Prop) :
    Prop :=
  ∀ e : StepDef (K.sum Language.order), e₀.Ext e →
    ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e') (j : e'.B.lang.Relations r),
      e'.Computes j R

variable {e₀}

/-- The digits of a number that can be added to any tower are a relation
that can. -/
theorem Dig.addable {ℓ a : ℕ} {F : Fam K a} (h : Dig e₀ ℓ F) : Addable e₀ (digRel ℓ F) :=
  h

/-- **Finitely many relations that can be added to any tower are added by one
extension.** -/
theorem Addable.family {J : Type} [Finite J] {r : J → ℕ}
    {R : ∀ τ : J, ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin (r τ) → A) → Prop}
    (h : ∀ τ, Addable e₀ (R τ)) (e : StepDef (K.sum Language.order)) (x : e₀.Ext e) :
    ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e')
      (j : ∀ τ, e'.B.lang.Relations (r τ)), ∀ τ, e'.Computes (j τ) (R τ) := by
  classical
  have key : ∀ l : List J, ∃ (e' : StepDef (K.sum Language.order)) (_ : e.Ext e'),
      ∀ τ ∈ l, ∃ j : e'.B.lang.Relations (r τ), e'.Computes j (R τ) := by
    intro l
    induction l with
    | nil => exact ⟨e, StepDef.Ext.refl e, fun τ hτ => absurd hτ List.not_mem_nil⟩
    | cons τ l ih =>
      obtain ⟨e₁, y₁, h₁⟩ := ih
      obtain ⟨e₂, y₂, j, hj⟩ := h τ e₁ (x.trans y₁)
      refine ⟨e₂, y₁.trans y₂, fun τ' hτ' => ?_⟩
      rcases List.mem_cons.mp hτ' with hτ | hτ
      · subst hτ
        exact ⟨j, hj⟩
      · obtain ⟨j', hj'⟩ := h₁ τ' hτ
        exact ⟨y₂.sym j', hj'.ext y₂⟩
  let := Fintype.ofFinite J
  obtain ⟨e', y, hy⟩ := key Finset.univ.toList
  choose j hj using fun τ => hy τ (Finset.mem_toList.mpr (Finset.mem_univ τ))
  exact ⟨e', y, j, hj⟩

/-- **The relations of a least fixed point over the ordered vocabulary can be
added to any tower.** -/
theorem addable_lfp {B : SOBlock} {n : ℕ} (rules : List (HornClause (K.sum Language.order) B n))
    (i : B.ι) :
    Addable e₀ (fun A _ _ x => lfpAssign (A := A) rules i x) := by
  intro e _
  obtain ⟨e', y, emb, har, hlim⟩ := exists_ext_of_rules e
    (rules.map (HornClause.onLang
      (LHom.sumInl : K.sum Language.order →ᴸ (K.sum Language.order).sum e.B.lang)))
  refine ⟨e', y, ⟨emb i, har i⟩, fun A _ _ _ _ x => ?_⟩
  let := e.B.structure (e.inflLimit A)
  have h := congrFun (congrFun (hlim A) i) x
  rw [lfpAssign_onLang] at h
  exact iff_of_eq h

end Addable

end Digits

end DescriptiveComplexity
