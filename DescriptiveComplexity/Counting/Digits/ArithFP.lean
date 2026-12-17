/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Digits.Arith
public import DescriptiveComplexity.Counting.Digits.NormalForm
import DescriptiveComplexity.FixedPointInflationaryLFP
import DescriptiveComplexity.Padding
import Mathlib.Data.Set.Card
import all DescriptiveComplexity.Padding
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.Counting.Digits.Arith
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.SecondOrderBlockHom

/-!
# Arithmetic terms define functions of FP

`DescriptiveComplexity.ATerm.exists_qlfpDef`: the value of a closed arithmetic
term over the ordered vocabulary – sums and products over tuples, truncated
differences, quotients and remainders (`DescriptiveComplexity.ATerm`) – is the
value of a definition in QFO(LFP). So the three operations that the
quantitative logic lacks can be used freely when a function is to be shown
computable in polynomial time, and a function given by such a term is one of
FP.

## The construction

* On the structures with at least two elements, a tower of inductions computes
  the binary digits of the value (`DescriptiveComplexity.Digits.dig_aterm`),
  and the output term reads the number back: the sum, over the positions
  holding a digit `1`, of two to the power of the rank of the position, that
  power being a product over the positions below
  (`DescriptiveComplexity.Digits.readT`).
* On a one-element structure a term takes finitely many values, each
  recognized by a formula (`DescriptiveComplexity.ATerm.exists_formulas`), and
  the output term is a case distinction (`DescriptiveComplexity.Digits.caseT`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### One-element structures -/

namespace ATerm

variable {L : Language.{0, 0}}

/-- The formulas recognizing the values of a binary operation, from those
recognizing the values of its operands. -/
private def binF (op : ℕ → ℕ → ℕ) {α : Type} (Ms Mt : ℕ) (χs χt : ℕ → L.Formula α) (N : ℕ) :
    L.Formula α :=
  listSup ((List.range (Ms + 1)).map fun i =>
    listSup ((List.range (Mt + 1)).map fun j => if op i j = N then χs i ⊓ χt j else ⊥))

private theorem realize_binF (op : ℕ → ℕ → ℕ) {α : Type} (Ms Mt : ℕ) (χs χt : ℕ → L.Formula α)
    {A : Type} [L.Structure A] (v : α → A) {x y : ℕ} (hx : x ≤ Ms) (hy : y ≤ Mt)
    (hs : ∀ N, (χs N).Realize v ↔ x = N) (ht : ∀ N, (χt N).Realize v ↔ y = N) (N : ℕ) :
    (binF op Ms Mt χs χt N).Realize v ↔ op x y = N := by
  rw [binF, realize_listSup]
  constructor
  · rintro ⟨φ, hφ, hr⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨ψ, hψ, hr'⟩ := (realize_listSup _).mp hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hψ
    split_ifs at hr' with hij
    · rw [(hs i).mp (Formula.realize_inf.mp hr').1, (ht j).mp (Formula.realize_inf.mp hr').2]
      exact hij
    · exact hr'.elim
  · intro h
    refine ⟨_, List.mem_map.mpr ⟨x, List.mem_range.mpr (Nat.lt_succ_of_le hx), rfl⟩, ?_⟩
    refine (realize_listSup _).mpr ⟨_, List.mem_map.mpr ⟨y,
      List.mem_range.mpr (Nat.lt_succ_of_le hy), rfl⟩, ?_⟩
    rw [ite_eq_left h]
    exact Formula.realize_inf.mpr ⟨(hs _).mpr rfl, (ht _).mpr rfl⟩

/-- **On one-element structures an arithmetic term takes finitely many values,
each recognized by a formula.** -/
theorem exists_formulas {α : Type} (t : ATerm L α) :
    ∃ (M : ℕ) (χ : ℕ → L.Formula α), ∀ (A : Type) [L.Structure A] [Subsingleton A]
      [Nonempty A] (v : α → A), t.eval v ≤ M ∧ ∀ N, (χ N).Realize v ↔ t.eval v = N := by
  classical
  induction t with
  | ind φ =>
    refine ⟨1, fun N => if N = 1 then φ else if N = 0 then ∼φ else ⊥, fun A _ _ _ v => ?_⟩
    simp only [eval]
    refine ⟨by split_ifs <;> simp, fun N => ?_⟩
    by_cases h : φ.Realize v <;> rcases N with _ | _ | N <;> simp [h]
  | const s =>
    refine ⟨s, fun N => if N = s then ⊤ else ⊥, fun A _ _ _ v => ⟨le_rfl, fun N => ?_⟩⟩
    simp only [eval]
    by_cases h : N = s
    · simp [h]
    · rw [ite_eq_right h]
      exact iff_of_false id fun h' => h h'.symm
  | add s t hs ht =>
    obtain ⟨Ms, χs, hs⟩ := hs
    obtain ⟨Mt, χt, ht⟩ := ht
    exact ⟨Ms + Mt, binF (· + ·) Ms Mt χs χt, fun A _ _ _ v =>
      ⟨Nat.add_le_add (hs A v).1 (ht A v).1,
        realize_binF (· + ·) Ms Mt χs χt v (hs A v).1 (ht A v).1 (hs A v).2 (ht A v).2⟩⟩
  | mul s t hs ht =>
    obtain ⟨Ms, χs, hs⟩ := hs
    obtain ⟨Mt, χt, ht⟩ := ht
    exact ⟨Ms * Mt, binF (· * ·) Ms Mt χs χt, fun A _ _ _ v =>
      ⟨Nat.mul_le_mul (hs A v).1 (ht A v).1,
        realize_binF (· * ·) Ms Mt χs χt v (hs A v).1 (ht A v).1 (hs A v).2 (ht A v).2⟩⟩
  | sub s t hs ht =>
    obtain ⟨Ms, χs, hs⟩ := hs
    obtain ⟨Mt, χt, ht⟩ := ht
    exact ⟨Ms, binF (· - ·) Ms Mt χs χt, fun A _ _ _ v =>
      ⟨(Nat.sub_le _ _).trans (hs A v).1,
        realize_binF (· - ·) Ms Mt χs χt v (hs A v).1 (ht A v).1 (hs A v).2 (ht A v).2⟩⟩
  | div s t hs ht =>
    obtain ⟨Ms, χs, hs⟩ := hs
    obtain ⟨Mt, χt, ht⟩ := ht
    exact ⟨Ms, binF (· / ·) Ms Mt χs χt, fun A _ _ _ v =>
      ⟨(Nat.div_le_self _ _).trans (hs A v).1,
        realize_binF (· / ·) Ms Mt χs χt v (hs A v).1 (ht A v).1 (hs A v).2 (ht A v).2⟩⟩
  | mod s t hs ht =>
    obtain ⟨Ms, χs, hs⟩ := hs
    obtain ⟨Mt, χt, ht⟩ := ht
    exact ⟨Ms, binF (· % ·) Ms Mt χs χt, fun A _ _ _ v =>
      ⟨(Nat.mod_le _ _).trans (hs A v).1,
        realize_binF (· % ·) Ms Mt χs χt v (hs A v).1 (ht A v).1 (hs A v).2 (ht A v).2⟩⟩
  | sum n t ht =>
    obtain ⟨M, χ, h⟩ := ht
    refine ⟨M, fun N => Formula.iExs (Fin n) (χ N), fun A _ _ _ v => ?_⟩
    let : Unique (Fin n → A) :=
      ⟨⟨fun _ => Classical.arbitrary A⟩, fun _ => Subsingleton.elim _ _⟩
    have he : (sum n t).eval v = t.eval (Sum.elim v default) := finsum_unique _
    rw [he]
    refine ⟨(h A _).1, fun N => ?_⟩
    rw [Formula.realize_iExs]
    exact ⟨fun ⟨u, hu⟩ => ((h A _).2 N).mp (Unique.eq_default u ▸ hu),
      fun hN => ⟨default, ((h A _).2 N).mpr hN⟩⟩
  | prod n t ht =>
    obtain ⟨M, χ, h⟩ := ht
    refine ⟨M, fun N => Formula.iExs (Fin n) (χ N), fun A _ _ _ v => ?_⟩
    let : Unique (Fin n → A) :=
      ⟨⟨fun _ => Classical.arbitrary A⟩, fun _ => Subsingleton.elim _ _⟩
    have he : (prod n t).eval v = t.eval (Sum.elim v default) := finprod_unique _
    rw [he]
    refine ⟨(h A _).1, fun N => ?_⟩
    rw [Formula.realize_iExs]
    exact ⟨fun ⟨u, hu⟩ => ((h A _).2 N).mp (Unique.eq_default u ▸ hu),
      fun hN => ⟨default, ((h A _).2 N).mpr hN⟩⟩

end ATerm

namespace Digits

/-! ### Reading a number back from its digits -/

section Read

variable {K N : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {ℓ : ℕ} {γ : Type}

/-- Two to the power of the rank of a position: the product, over the
positions, of `2` for those below it and of `1` for the others. -/
noncomputable def powT : QTerm N (γ ⊕ Fin ℓ) :=
  .prod ℓ
    (.add (.mul (.ind (ι.onFormula (lexSelLtF Sum.inr (Sum.inl ∘ Sum.inr)))) (.const 2))
      (.ind (∼(ι.onFormula (lexSelLtF Sum.inr (Sum.inl ∘ Sum.inr))))))

/-- **The number whose digits `1` are at the positions a formula holds of.** -/
noncomputable def readT (ν : N.Formula (γ ⊕ Fin ℓ)) : QTerm N γ :=
  .sum ℓ (.mul (.ind ν) (powT ι))

variable {A : Type} [K.Structure A] [LinearOrder A] [N.Structure A] [ι.IsExpansionOn A]
  [Finite A]

theorem eval_powT (g : γ → A) (p : Fin ℓ → A) :
    (powT ι : QTerm N (γ ⊕ Fin ℓ)).eval (Sum.elim g p) = 2 ^ orank (toLex p) := by
  classical
  have hlt : ∀ q : Fin ℓ → A,
      (ι.onFormula (lexSelLtF (L := K) Sum.inr (Sum.inl ∘ Sum.inr)) :
        N.Formula ((γ ⊕ Fin ℓ) ⊕ Fin ℓ)).Realize (Sum.elim (Sum.elim g p) q) ↔
        toLex q < toLex p := fun q => (realize_lift ι _ _).trans
      (realize_lexSelLtF (L := K) (v := Sum.elim (Sum.elim g p) q) Sum.inr (Sum.inl ∘ Sum.inr))
  let := Fintype.ofFinite (Fin ℓ → A)
  have hcard : (Finset.univ.filter fun q : Fin ℓ → A => toLex q < toLex p).card =
      orank (toLex p) := by
    rw [orank, ← Nat.card_coe_set_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (toLex.subtypeEquiv fun q => Iff.rfl)
  simp only [powT, QTerm.eval, Formula.realize_not, hlt]
  rw [finprod_eq_prod_of_fintype, ← hcard]
  have hq : ∀ q : Fin ℓ → A,
      ((if toLex q < toLex p then 1 else 0) * 2 + if ¬toLex q < toLex p then 1 else 0) =
        if toLex q < toLex p then 2 else 1 := fun q => by split_ifs <;> rfl
  simp only [hq]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem eval_readT (ν : N.Formula (γ ⊕ Fin ℓ)) (g : γ → A) {V : ℕ}
    (hν : ∀ p : Fin ℓ → A, ν.Realize (Sum.elim g p) ↔ tupBits V p)
    (hV : V < 2 ^ Nat.card (Lex (Fin ℓ → A))) : (readT ι ν).eval g = V := by
  classical
  simp only [readT, QTerm.eval, hν, eval_powT]
  refine (finsum_congr fun p => ?_).trans (finsum_bitsOf (P := Lex (Fin ℓ → A)) hV)
  by_cases h : tupBits V p
  · rw [ite_eq_left h, one_mul]
    exact (ite_eq_left h).symm
  · rw [ite_eq_right h, zero_mul]
    exact (ite_eq_right h).symm

end Read

section Case

variable {N : Language.{0, 0}} {γ : Type}

/-- The sum of a list of terms. -/
def listSumT : List (QTerm N γ) → QTerm N γ
  | [] => .const 0
  | t :: l => .add t (listSumT l)

private theorem eval_listSumT {A : Type} [N.Structure A] (l : List (QTerm N γ)) (g : γ → A) :
    (listSumT l).eval g = (l.map fun t => t.eval g).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [listSumT, QTerm.eval, ih, List.map_cons, List.sum_cons]

/-- **A number given by cases**: `n` when the `n`-th formula holds, for `n` up
to `M`. -/
def caseT (M : ℕ) (χ : ℕ → N.Formula γ) : QTerm N γ :=
  listSumT ((List.range (M + 1)).map fun n => .mul (.const n) (.ind (χ n)))

private theorem sum_range_ite (V M : ℕ) :
    ((List.range (M + 1)).map fun n => n * (if V = n then 1 else 0)).sum =
      if V ≤ M then V else 0 := by
  induction M with
  | zero =>
    by_cases h : V = 0 <;> simp [h]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> omega

theorem eval_caseT {A : Type} [N.Structure A] {M : ℕ} {χ : ℕ → N.Formula γ} (g : γ → A)
    {V : ℕ} (hV : V ≤ M) (hχ : ∀ n, (χ n).Realize g ↔ V = n) : (caseT M χ).eval g = V := by
  classical
  rw [caseT, eval_listSumT, List.map_map]
  have h : ((fun t : QTerm N γ => t.eval g) ∘ fun n => QTerm.mul (.const n) (.ind (χ n))) =
      fun n => n * (if V = n then 1 else 0) := by
    funext n
    simp only [Function.comp, QTerm.eval, hχ]
  rw [h, sum_range_ite, ite_eq_left hV]

end Case

end Digits

/-! ### The definition in QFO(LFP) -/

open Digits in
/-- **An arithmetic term over a tower defines a function of FP**: the value of
a closed arithmetic term over the ordered vocabulary expanded by the relations
of an inflationary induction, read at the limit of the induction, is the value
of a definition in QFO(LFP). -/
theorem ATerm.exists_qlfpDef_of_tower {L : Language.{0, 0}}
    (e₀ : StepDef (L.sum Language.order))
    (t : ATerm ((L.sum Language.order).sum e₀.B.lang) Empty) :
    ∃ d : QLFPDef L, ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      d.value A = @ATerm.eval _ A (ctxStr e₀ A) Empty t default := by
  classical
  obtain ⟨M, χ, hχ⟩ := t.exists_formulas
  obtain ⟨e, x, jD, hjD⟩ := dig_aterm (e₀ := e₀) (ℓ := max t.width t.bound) t
    (Empty.elim : Empty → Fin 0) (le_max_left _ _) e₀ (StepDef.Ext.refl _)
  generalize hℓ : max t.width t.bound = ℓ at jD hjD
  let sym : (IFPLfp.trBlock e).lang.Relations (0 + ℓ) :=
    ⟨IFPLfp.rIx e jD.val, (IFPLfp.trArity_rIx e jD.val).trans jD.property⟩
  let ν : ((L.sum Language.order).sum (IFPLfp.trBlock e).lang).Formula (Empty ⊕ Fin ℓ) :=
    Relations.formula (Sum.inr sym) fun k => Term.var (Sum.inr (Fin.cast (Nat.zero_add ℓ) k))
  have har : ∀ i, (IFPLfp.trBlock e).arity (IFPLfp.rIx e (x.emb i)) = e₀.B.arity i :=
    fun i => (IFPLfp.trArity_rIx e (x.emb i)).trans (x.arity_emb i)
  let Λ : (L.sum Language.order).sum e₀.B.lang →ᴸ
      (L.sum Language.order).sum (IFPLfp.trBlock e).lang :=
    LHom.sumMap (LHom.id (L.sum Language.order))
      (SOBlock.homLHom (fun i => IFPLfp.rIx e (x.emb i)) har)
  refine ⟨⟨IFPLfp.trBlock e, IFPLfp.kk e, IFPLfp.trRules e,
    .add (.mul (.ind oneElF) (caseT M fun n => Λ.onFormula (χ n)))
      (.mul (.ind (∼oneElF)) (readT LHom.sumInl ν))⟩, fun A _ _ _ _ => ?_⟩
  have hlim : SOBlock.homAssign (fun i => IFPLfp.rIx e (x.emb i)) har
      (lfpAssign (A := A) (IFPLfp.trRules e)) = e₀.inflLimit A := by
    rw [← x.limit A, ← IFPLfp.homAssign_lfpAssign_trRules (d := e) (A := A)]
    rfl
  have hΛ : ∀ φ : ((L.sum Language.order).sum e₀.B.lang).Formula Empty,
      (@Formula.Realize _ A ((IFPLfp.trBlock e).structure₁ (L := L.sum Language.order)
        (lfpAssign (A := A) (IFPLfp.trRules e))) _ (Λ.onFormula φ) default) ↔
        @Formula.Realize _ A (ctxStr e₀ A) _ φ default := by
    intro φ
    have h := SOBlock.realize_homFormula (L := L.sum Language.order)
      (fun i => IFPLfp.rIx e (x.emb i)) har (lfpAssign (A := A) (IFPLfp.trRules e)) φ default
    rw [hlim] at h
    exact h
  let := (IFPLfp.trBlock e).structure (lfpAssign (A := A) (IFPLfp.trRules e))
  change QTerm.eval (A := A) _ default = _
  simp only [QTerm.eval, Formula.realize_not, realize_oneElF]
  by_cases hs : Subsingleton A
  · obtain ⟨hle, hval⟩ := @hχ A (ctxStr e₀ A) hs _ default
    rw [eval_caseT default hle fun n => (hΛ (χ n)).trans (hval n)]
    simp [hs]
  · have hV : @ATerm.eval _ A (ctxStr e₀ A) Empty t default <
        2 ^ Nat.card (Lex (Fin ℓ → A)) := by
      have h := guard_lt (ℓ := ℓ) (F := atermFam e₀ t (Empty.elim : Empty → Fin 0))
        (fun A _ _ _ hn _ => @ATerm.eval_lt_bound _ _ t A (ctxStr e₀ A) _ hn _)
        (hℓ ▸ le_max_right _ _) A Fin.elim0
      simp only [Digits.guard, atermFam] at h
      rw [ite_eq_right hs] at h
      rwa [show (fun y : Empty => (Fin.elim0 : Fin 0 → A) (Empty.elim y)) = default from
        Subsingleton.elim _ _] at h
    rw [eval_readT (K := L) LHom.sumInl ν default
      (V := @ATerm.eval _ A (ctxStr e₀ A) Empty t default) (fun p => ?_) hV]
    · simp [hs]
    · have hp : (fun k : Fin ℓ => p (Fin.cast (Nat.zero_add ℓ) (Fin.natAdd 0 k))) = p :=
        funext fun k => congrArg p (Fin.ext (Nat.zero_add _))
      have h2 := congrFun (congrFun (IFPLfp.homAssign_lfpAssign_trRules (d := e) (A := A)) jD.val)
        fun k => p (Fin.cast (Nat.zero_add ℓ) (Fin.cast jD.property k))
      have h3 := hjD A fun k => p (Fin.cast (Nat.zero_add ℓ) k)
      refine Formula.realize_rel.trans ((iff_of_eq h2).trans (h3.trans (iff_of_eq ?_)))
      simp only [digRel, Digits.guard, atermFam, hp]
      rw [ite_eq_right hs]
      exact congrArg (fun v => tupBits (@ATerm.eval _ A (ctxStr e₀ A) Empty t v) p)
        (Subsingleton.elim _ _)

open Digits in
/-- **An arithmetic term defines a function of FP**: the value of a closed
arithmetic term over the ordered vocabulary is the value of a definition in
QFO(LFP). -/
theorem ATerm.exists_qlfpDef {L : Language.{0, 0}} (t : ATerm (L.sum Language.order) Empty) :
    ∃ d : QLFPDef L, ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      d.value A = t.value A := by
  obtain ⟨d, hd⟩ := ATerm.exists_qlfpDef_of_tower
    (baseStep (⟨⟨Empty, fun x => x.elim⟩, 0, [], .const 0⟩ : QLFPDef L))
    (t.onLHom LHom.sumInl)
  refine ⟨d, fun A _ _ _ _ => (hd A).trans ?_⟩
  let := (baseStep (⟨⟨Empty, fun x => x.elim⟩, 0, [], .const 0⟩ : QLFPDef L)).B.structure
    ((baseStep (⟨⟨Empty, fun x => x.elim⟩, 0, [], .const 0⟩ : QLFPDef L)).inflLimit A)
  exact ATerm.eval_onLHom LHom.sumInl t default

end DescriptiveComplexity
