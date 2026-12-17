/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Digits.Arith
public import DescriptiveComplexity.Counting.Post
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.SetTheory.Cardinal.NatCard
import all DescriptiveComplexity.Counting.Post

/-!
# Post-processing terms as arithmetic terms

The arithmetic of a one-call reduction (`DescriptiveComplexity.PostTerm`) is
written with numerals, definable cardinalities, powers of two and the five
operations of the natural numbers. This file translates it into the
arithmetic terms of `DescriptiveComplexity.ATerm`, sums and products over
tuples with difference, quotient and remainder:

* a **definable cardinality** is a sum of indicators over the tuples of each
  tag (`DescriptiveComplexity.ATerm.cardT`);
* a **power with a polynomial exponent** follows the exponent: a product over
  tuples for a cardinality (`DescriptiveComplexity.ATerm.powCardT`), a product
  of two powers for a sum, an iterated power for a product
  (`DescriptiveComplexity.PolyTerm.powA`);
* the **answer of the oracle** is any closed term given for it
  (`DescriptiveComplexity.PostTerm.toATerm`).

The translation is read in a vocabulary `N` expanding the ordered one, which
is where the term standing for the oracle's answer lives.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ATerm

variable {N : Language.{0, 0}} {α : Type}

/-- The sum of a list of terms. -/
def listSum : List (ATerm N α) → ATerm N α
  | [] => const 0
  | t :: l => add t (listSum l)

/-- The product of a list of terms. -/
def listProd : List (ATerm N α) → ATerm N α
  | [] => const 1
  | t :: l => mul t (listProd l)

theorem eval_listSum {A : Type} [N.Structure A] (l : List (ATerm N α)) (v : α → A) :
    (listSum l).eval v = (l.map fun t => t.eval v).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [listSum, eval, ih, List.map_cons, List.sum_cons]

theorem eval_listProd {A : Type} [N.Structure A] (l : List (ATerm N α)) (v : α → A) :
    (listProd l).eval v = (l.map fun t => t.eval v).prod := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [listProd, eval, ih, List.map_cons, List.prod_cons]

variable {Tag : Type} [Finite Tag] {d : ℕ}

/-- **The number of tagged tuples satisfying the formula of their tag.** -/
noncomputable def cardT (φ : Tag → N.Formula (Fin d)) : ATerm N Empty :=
  letI := Fintype.ofFinite Tag
  listSum ((Finset.univ : Finset Tag).toList.map fun t =>
    sum d (ind (Formula.relabel Sum.inr (φ t))))

/-- **A term to the power of the number of tagged tuples satisfying the
formula of their tag.** -/
noncomputable def powCardT (b : ATerm N Empty) (φ : Tag → N.Formula (Fin d)) : ATerm N Empty :=
  letI := Fintype.ofFinite Tag
  listProd ((Finset.univ : Finset Tag).toList.map fun t =>
    prod d (add (mul (ind (Formula.relabel Sum.inr (φ t))) (b.relabel Sum.inl))
      (ind (∼(Formula.relabel Sum.inr (φ t))))))

omit [Finite Tag] in
private theorem card_tagged {A : Type} [N.Structure A] [Finite A] (φ : Tag → N.Formula (Fin d))
    [Fintype Tag] [Fintype (Fin d → A)] [∀ t, DecidablePred fun w : Fin d → A => (φ t).Realize w] :
    Nat.card {x : Tag × (Fin d → A) // (φ x.1).Realize x.2} =
      ∑ t : Tag, (Finset.univ.filter fun w : Fin d → A => (φ t).Realize w).card := by
  classical
  have e : {x : Tag × (Fin d → A) // (φ x.1).Realize x.2} ≃
      Σ t : Tag, {w : Fin d → A // (φ t).Realize w} :=
    ⟨fun x => ⟨x.val.1, x.val.2, x.property⟩, fun y => ⟨(y.1, y.2.val), y.2.property⟩, fun _ => rfl,
      fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun t _ => Fintype.card_subtype _

theorem eval_cardT {A : Type} [N.Structure A] [Finite A] (φ : Tag → N.Formula (Fin d))
    (v : Empty → A) :
    (cardT φ).eval v = Nat.card {x : Tag × (Fin d → A) // (φ x.1).Realize x.2} := by
  classical
  let := Fintype.ofFinite Tag
  let := Fintype.ofFinite (Fin d → A)
  rw [card_tagged, cardT, eval_listSum, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp, eval, Formula.realize_relabel, Sum.elim_comp_inr]
  rw [finsum_eq_sum_of_fintype, Finset.card_filter]

theorem eval_powCardT {A : Type} [N.Structure A] [Finite A] (b : ATerm N Empty)
    (φ : Tag → N.Formula (Fin d)) (v : Empty → A) :
    (powCardT b φ).eval v =
      b.eval v ^ Nat.card {x : Tag × (Fin d → A) // (φ x.1).Realize x.2} := by
  classical
  let := Fintype.ofFinite Tag
  let := Fintype.ofFinite (Fin d → A)
  rw [card_tagged, powCardT, eval_listProd, List.map_map, Finset.prod_map_toList,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Function.comp, eval, Formula.realize_relabel, Formula.realize_not,
    Sum.elim_comp_inr, eval_relabel, Sum.elim_comp_inl]
  rw [finprod_eq_prod_of_fintype]
  have hq : ∀ w : Fin d → A,
      ((if (φ t).Realize w then 1 else 0) * b.eval v + if ¬(φ t).Realize w then 1 else 0) =
        if (φ t).Realize w then b.eval v else 1 := fun w => by split_ifs <;> simp
  simp only [hq]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

end ATerm

/-! ### The translation -/

section Translate

variable {L N : Language.{0, 0}} (Φ : L.sum Language.order →ᴸ N)

/-- A polynomial term, as an arithmetic term. -/
noncomputable def PolyTerm.toATerm : PolyTerm L → ATerm N Empty
  | .num k => .const k
  | @PolyTerm.card _ _ inst _ J =>
    letI := inst
    ATerm.cardT fun t => Φ.onFormula (J.domFormula t)
  | .add p q => .add (toATerm p) (toATerm q)
  | .mul p q => .mul (toATerm p) (toATerm q)

/-- A term to the power of a polynomial term. -/
noncomputable def PolyTerm.powA : PolyTerm L → ATerm N Empty → ATerm N Empty
  | .num k, b => ATerm.listProd (List.replicate k b)
  | @PolyTerm.card _ _ inst _ J, b =>
    letI := inst
    ATerm.powCardT b fun t => Φ.onFormula (J.domFormula t)
  | .add p q, b => .mul (powA p b) (powA q b)
  | .mul p q, b => powA q (powA p b)

/-- A post-processing term, as an arithmetic term: `o` stands for the answer
of the oracle. -/
noncomputable def PostTerm.toATerm (o : ATerm N Empty) : PostTerm L → ATerm N Empty
  | .oracle => o
  | .poly p => p.toATerm Φ
  | .pow2 p => p.powA Φ (.const 2)
  | .add s t => .add (toATerm o s) (toATerm o t)
  | .mul s t => .mul (toATerm o s) (toATerm o t)
  | .sub s t => .sub (toATerm o s) (toATerm o t)
  | .div s t => .div (toATerm o s) (toATerm o t)
  | .mod s t => .mod (toATerm o s) (toATerm o t)

variable {A : Type} [L.Structure A] [LinearOrder A] [N.Structure A] [Φ.IsExpansionOn A]
  [Finite A]

omit [Finite A] in
private theorem card_dom {Tag : Type} {dim : ℕ}
    (J : RelFOInterpretation (L.sum Language.order) Language.empty Tag dim) :
    Nat.card {x : Tag × (Fin dim → A) // (Φ.onFormula (J.domFormula x.1)).Realize x.2} =
      Nat.card (J.MapRel A) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => LHom.realize_onFormula Φ _)

theorem PolyTerm.eval_toATerm (p : PolyTerm L) (v : Empty → A) :
    (p.toATerm Φ).eval v = p.eval A := by
  induction p with
  | num k => rfl
  | card J => exact (ATerm.eval_cardT _ v).trans (card_dom Φ J)
  | add p q hp hq => exact congrArg₂ (· + ·) hp hq
  | mul p q hp hq => exact congrArg₂ (· * ·) hp hq

theorem PolyTerm.eval_powA (p : PolyTerm L) :
    ∀ (b : ATerm N Empty) (v : Empty → A), (p.powA Φ b).eval v = b.eval v ^ p.eval A := by
  induction p with
  | num k =>
    intro b v
    simp only [powA, ATerm.eval_listProd, List.map_replicate, List.prod_replicate, eval]
  | card J =>
    intro b v
    exact (ATerm.eval_powCardT b _ v).trans (congrArg _ (card_dom Φ J))
  | add p q hp hq =>
    intro b v
    simp only [powA, ATerm.eval, hp, hq, eval, pow_add]
  | mul p q hp hq =>
    intro b v
    simp only [powA, hp, hq, eval, pow_mul]

theorem PostTerm.eval_toATerm (o : ATerm N Empty) (s : PostTerm L) (v : Empty → A) :
    (s.toATerm Φ o).eval v = s.eval A (o.eval v) := by
  induction s with
  | oracle => rfl
  | poly p => exact p.eval_toATerm Φ v
  | pow2 p => exact p.eval_powA Φ (.const 2) v
  | add s t hs ht => exact congrArg₂ (· + ·) hs ht
  | mul s t hs ht => exact congrArg₂ (· * ·) hs ht
  | sub s t hs ht => exact congrArg₂ (· - ·) hs ht
  | div s t hs ht => exact congrArg₂ (· / ·) hs ht
  | mod s t hs ht => exact congrArg₂ (· % ·) hs ht

end Translate

end DescriptiveComplexity
