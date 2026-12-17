/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Source
public import DescriptiveComplexity.Counting.Solve.TruthTable
public import DescriptiveComplexity.Counting.WeightedWorlds

/-!
# The arithmetic terms of the reduction from #Knapsack

The post-processing reads ranks, the number of items, factorials, and whether
the empty set of items is a solution, as arithmetic terms over the
vocabulary of Knapsack expanded with the answers. A factorial `e !` is the
product, over the pairs of elements, of the rank of the pair plus one for the
pairs of rank below `e` (`DescriptiveComplexity.ShapleyKnap.eval_factT`),
which is exact as long as `e` is at most the number of pairs.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ShapleyKnap

open Solve

/-- The vocabulary of the post-processing. -/
abbrev postL : Language.{0, 0} := ansVocab Language.binWeights Unit 145 1 2

/-- The item symbol, in the vocabulary of the post-processing. -/
abbrev pItem : postL.Relations 1 := Sum.inl (Sum.inl bwItem)

/-- The position symbol, in the vocabulary of the post-processing. -/
abbrev pPosn : postL.Relations 1 := Sum.inl (Sum.inl bwPosn)

/-- The target symbol, in the vocabulary of the post-processing. -/
abbrev pTgt : postL.Relations 1 := Sum.inl (Sum.inl bwTgt)

/-- The bit symbol, in the vocabulary of the post-processing. -/
abbrev pBit : postL.Relations 2 := Sum.inl (Sum.inl bwBit)

/-- The order symbol of the instance, in the vocabulary of the
post-processing. -/
abbrev pLe : postL.Relations 2 := Sum.inl (Sum.inl bwLe)

/-- The rank of an element, as a term. -/
noncomputable def rkT {γ : Type} (f : Fin 1 → γ) : ATerm postL γ :=
  ATerm.rankT (LHom.id postL) 1 f

/-- The rank of a pair, as a term. -/
noncomputable def rk2T {γ : Type} (f : Fin 2 → γ) : ATerm postL γ :=
  ATerm.rankT (LHom.id postL) 2 f

/-- The factorial of `e`, as a product over the pairs. -/
noncomputable def factT {γ : Type} (e : ATerm postL (γ ⊕ Fin 2)) : ATerm postL γ :=
  .prod 2 (ATerm.iteT (ATerm.ltT (rk2T Sum.inr) e) (.add (rk2T Sum.inr) (.const 1)) (.const 1))

/-- The number of items, as a term. -/
noncomputable def nT {γ : Type} : ATerm postL γ :=
  .sum 1 (.ind (Relations.formula₁ pItem (Term.var (Sum.inr 0))))

/-- The empty set of items is a solution: the order is linear and the target
has no bit. -/
noncomputable def empSent : postL.Sentence :=
  linOrdSentence pLe ⊓
    ∼(Formula.iExs (Fin 1) (Relations.formula₁ pPosn (Term.var (Sum.inr 0)) ⊓
      Relations.formula₁ pTgt (Term.var (Sum.inr 0))))

/-- Whether the empty set of items is a solution, as a term. -/
noncomputable def eT {γ : Type} : ATerm postL γ :=
  .ind (empSent.relabel Empty.elim)

variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]
  [(ansLang Unit 145 1 2).Structure A]

theorem eval_rkT {γ : Type} (f : Fin 1 → γ) (v : γ → A) :
    (rkT f).eval v = orank (toLex (v ∘ f)) :=
  ATerm.eval_rankT _ f v

theorem eval_rk2T {γ : Type} (f : Fin 2 → γ) (v : γ → A) :
    (rk2T f).eval v = orank (toLex (v ∘ f)) :=
  ATerm.eval_rankT _ f v

omit [Language.binWeights.Structure A] [(ansLang Unit 145 1 2).Structure A] in
/-- A product over the tuples of a function of their ranks. -/
theorem finprod_orank {s : ℕ} (g : ℕ → ℕ) :
    ∏ᶠ w : Fin s → A, g (orank (toLex w)) = ∏ i ∈ Finset.range (size (s := s) A), g i := by
  let := Fintype.ofFinite (Fin s → A)
  rw [finprod_eq_prod_of_fintype, ← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_equiv (toLex.trans (ixOf A s).toEquiv) _ _ fun w => by
    simp [ixOf_val]

theorem eval_factT {γ : Type} (e : ATerm postL (γ ⊕ Fin 2)) (v : γ → A) {M : ℕ}
    (hM : ∀ w, e.eval (Sum.elim v w) = M) (hle : M ≤ Nat.card A ^ 2) :
    (factT e).eval v = M.factorial := by
  classical
  have hb : ∀ w : Fin 2 → A,
      (ATerm.iteT (ATerm.ltT (rk2T Sum.inr) e) (.add (rk2T Sum.inr) (.const 1)) (.const 1) :
        ATerm postL (γ ⊕ Fin 2)).eval (Sum.elim v w) =
        (fun i => if i < M then i + 1 else 1) (orank (toLex w)) := fun w => by
    rw [ATerm.eval_iteT _ _ _ _ (P := orank (toLex w) < M)]
    · simp only [ATerm.eval, eval_rk2T]
      rfl
    · rw [ATerm.eval_ltT, eval_rk2T, hM]
      rfl
  change ∏ᶠ w : Fin 2 → A, _ = _
  rw [finprod_congr hb, finprod_orank (fun i => if i < M then i + 1 else 1)]
  have hs : size (s := 2) A = Nat.card A ^ 2 := by
    rw [show size (s := 2) A = Nat.card (Fin 2 → A) from rfl, Nat.card_fun, Nat.card_fin]
  rw [hs, Finset.prod_ite, Finset.prod_const_one, mul_one,
    show (Finset.range (Nat.card A ^ 2)).filter (· < M) = Finset.range M by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.prod_range_add_one_eq_factorial]

theorem eval_nT {γ : Type} (v : γ → A) : (nT : ATerm postL γ).eval v = Nat.card (Itm A) := by
  classical
  let := Fintype.ofFinite (Fin 1 → A)
  simp only [nT, ATerm.eval, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr]
  change ∑ᶠ w : Fin 1 → A, (if BWItem (w 0) then 1 else 0) = _
  rw [finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun w => ⟨w.val 0, w.property⟩
      invFun := fun x => ⟨fun _ => x.val, x.property⟩
      left_inv := fun w => Subtype.ext (fun_fin_one_eq w.val)
      right_inv := fun _ => rfl }

omit [Language.binWeights.Structure A] [LinearOrder A] [(ansLang Unit 145 1 2).Structure A] in
/-- A number is `0` exactly when it has no bit. -/
theorem binNum_eq_zero_iff {Le : A → A → Prop} {Posn b : A → Prop} :
    binNum Le Posn b = 0 ↔ ∀ x, Posn x → ¬b x := by
  rw [binNum, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_eq_zero_iff]
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, pow_eq_zero_iff', OfNat.ofNat_ne_zero,
    ne_eq, false_and, imp_false, not_and]

theorem eval_eT {γ : Type} (v : γ → A) : (eT : ATerm postL γ).eval v = emp A := by
  classical
  have hlin : A ⊨ linOrdSentence pLe ↔ IsLinOrd (BWLe (A := A)) := realize_linOrdSentence pLe
  have h0 : BWTarget A = 0 ↔ ∀ x : A, BWPosn x → ¬BWTgt x := binNum_eq_zero_iff
  change (if (empSent.relabel Empty.elim).Realize v then 1 else 0) = _
  rw [emp]
  refine if_congr ?_ rfl rfl
  rw [Formula.realize_relabel, show v ∘ Empty.elim = default from funext (fun e => e.elim)]
  simp only [empSent, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inr]
  rw [show Formula.Realize (linOrdSentence pLe) (default : Empty → A) ↔
    A ⊨ linOrdSentence pLe from Iff.rfl, hlin, h0]
  refine and_congr Iff.rfl ⟨fun h x hx ht => h ⟨fun _ => x, hx, ht⟩, fun h ⟨w, hx, ht⟩ =>
    h (w 0) hx ht⟩

end ShapleyKnap

end DescriptiveComplexity
