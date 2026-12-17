/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.TruthTableOneCall
public import DescriptiveComplexity.Counting.TruthTableParam
public import DescriptiveComplexity.Counting.Digits.Stack
public import DescriptiveComplexity.Problems.CircuitNumber
import DescriptiveComplexity.Syntax
import Mathlib.SetTheory.Cardinal.NatCard
import all DescriptiveComplexity.Counting.TruthTableOneCall
import all DescriptiveComplexity.Counting.Digits.NormalForm
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.Closure
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.Counting.Digits.ArithFP
import Mathlib.Algebra.BigOperators.Finprod

/-!
# FP is closed under truth-table reductions

`DescriptiveComplexity.mem_FP_of_truthTable`: a counting problem that reduces to a
problem of FP by a truth-table reduction (`DescriptiveComplexity.TruthTableReducible`)
is in FP. This is what certifies the reductions as polynomial-time ones.

## The proof

A round of queries (`DescriptiveComplexity.TruthTableStep`) to a problem `D` of FP
is turned into one definition in QFO(LFP), stratum by stratum
(`DescriptiveComplexity.TruthTableStep.mem_FP`).

* **Each query is a problem of FP.** The value of `D` at the instance a query
  defines is a counting problem over the vocabulary with the parameters, once
  the query is made total (`DescriptiveComplexity.RelFOInterpretation.total`),
  and it reduces to `D`; so its binary digits are relations of a least fixed
  point (`DescriptiveComplexity.exists_digitDef_of_mem_FP`).
* **The parameters become arguments.** The marks of the parameters are
  replaced by equalities with `k` more variables
  (`DescriptiveComplexity.lfpAssign_param`), so that one least fixed point over
  the instance holds the digits of all the answers
  (`DescriptiveComplexity.paramRules`).
* **The digits are moved.** A round reads an answer on `c` groups of
  `m`-tuples, whereas the definition writes it on groups of its own. The
  answer is read back as a number (`DescriptiveComplexity.groupsT`) and the
  digit wanted is that number divided by a place value, modulo `2`
  (`DescriptiveComplexity.bitT`), an arithmetic term whose digits a tower
  computes (`DescriptiveComplexity.Digits.dig_aterm`); on a one-element
  structure the digit is read directly
  (`DescriptiveComplexity.addable_ansBit`).
* **The post-processing is one more stratum.** Its least fixed point reads the
  answers as relations of the tower
  (`DescriptiveComplexity.Digits.exists_ext_of_rules`), and its output is a
  term over the tower, hence the value of a definition in QFO(LFP)
  (`DescriptiveComplexity.ATerm.exists_qlfpDef_of_tower`,
  `DescriptiveComplexity.exists_qlfpDef_of_ans`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

/-! ### A query as a problem of FP -/

section Total

variable {M L' : Language.{0, 0}} {Tag : Type} {dim : ℕ}

/-- “The domain of the interpretation is empty.” -/
noncomputable def RelFOInterpretation.emptyDomF [Finite Tag]
    (I : RelFOInterpretation M L' Tag dim) : M.Formula (Fin dim) :=
  letI := Fintype.ofFinite Tag
  listInf ((Finset.univ : Finset Tag).toList.map fun t =>
    ∼(Formula.iExs (Fin dim) (Formula.relabel Sum.inr (I.domFormula t))))

theorem RelFOInterpretation.realize_emptyDomF [Finite Tag]
    (I : RelFOInterpretation M L' Tag dim) {A : Type} [M.Structure A] (v : Fin dim → A) :
    I.emptyDomF.Realize v ↔ ¬∃ (t : Tag) (w : Fin dim → A), (I.domFormula t).Realize w := by
  let := Fintype.ofFinite Tag
  rw [RelFOInterpretation.emptyDomF, realize_listInf]
  constructor
  · rintro h ⟨t, w, hw⟩
    have := h _ (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩)
    rw [Formula.realize_not, Formula.realize_iExs] at this
    exact this ⟨w, by rwa [Formula.realize_relabel, Sum.elim_comp_inr]⟩
  · intro h φ hφ
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hφ
    rw [Formula.realize_not, Formula.realize_iExs]
    rintro ⟨w, hw⟩
    rw [Formula.realize_relabel, Sum.elim_comp_inr] at hw
    exact h ⟨t, w, hw⟩

/-- An interpretation made total: where its domain is empty, every tagged
tuple is taken. Where the domain is not empty, nothing changes. -/
noncomputable def RelFOInterpretation.total [Finite Tag]
    (I : RelFOInterpretation M L' Tag dim) : RelFOInterpretation M L' Tag dim where
  relFormula := I.relFormula
  domFormula := fun t => I.domFormula t ⊔ I.emptyDomF

theorem RelFOInterpretation.total_dom_nonempty [Finite Tag] [Nonempty Tag]
    (I : RelFOInterpretation M L' Tag dim) (A : Type) [M.Structure A] [Nonempty A] :
    ∃ (t : Tag) (w : Fin dim → A), (I.total.domFormula t).Realize w := by
  by_cases h : ∃ (t : Tag) (w : Fin dim → A), (I.domFormula t).Realize w
  · obtain ⟨t, w, hw⟩ := h
    exact ⟨t, w, Formula.realize_sup.mpr (Or.inl hw)⟩
  · exact ⟨Classical.arbitrary Tag, fun _ => Classical.arbitrary A,
      Formula.realize_sup.mpr (Or.inr ((I.realize_emptyDomF _).mpr h))⟩

/-- Where the domain is not empty, the total interpretation produces the same
structure. -/
noncomputable def RelFOInterpretation.totalLEquiv [Finite Tag] [L'.IsRelational]
    (I : RelFOInterpretation M L' Tag dim) {A : Type} [M.Structure A]
    (h : ∃ (t : Tag) (w : Fin dim → A), (I.domFormula t).Realize w) :
    I.total.MapRel A ≃[L'] I.MapRel A where
  toEquiv := Equiv.subtypeEquiv (Equiv.refl _) fun x =>
    Formula.realize_sup.trans ⟨fun hx => hx.elim id fun hx =>
      absurd h ((I.realize_emptyDomF _).mp hx), Or.inl⟩
  map_fun' := fun f => isEmptyElim f
  map_rel' := fun R x => by
    rw [RelFOInterpretation.relMap_mapRel, RelFOInterpretation.relMap_mapRel]
    exact Iff.rfl

variable [M.IsRelational] [L'.IsRelational]

/-- The counting problem asking the value of a problem at the instance an
interpretation defines. -/
noncomputable def CountingProblem.pullRel (D : CountingProblem L')
    (I : RelFOInterpretation M L' Tag dim) : CountingProblem M where
  Count := fun A _ => D (I.MapRel A)
  iso_invariant := fun e => D.iso_invariant (I.mapRelLEquiv e)

/-- **The value of a problem of FP at the instances an interpretation defines
has its digits in a least fixed point.** -/
theorem exists_digitDef_of_mem_FP {D : CountingProblem L'} (hD : D ∈ FP) [Finite Tag]
    [Nonempty Tag] (I : RelFOInterpretation M L' Tag dim) :
    ∃ d : DigitLFPDef M, ∀ (A : Type) [M.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      (∃ (t : Tag) (w : Fin dim → A), (I.domFormula t).Realize w) →
        d.value A = D (I.MapRel A) := by
  have hmem : D.pullRel I.total ∈ FP :=
    mem_FP_of_relOrderedParsimonious
      { Tag := Tag
        dim := dim
        toRelInterpretation := I.total.liftSource LHom.sumInl
        dom_nonempty := fun A _ _ _ _ => by
          obtain ⟨t, w, hw⟩ := I.total_dom_nonempty A
          exact ⟨t, w, (LHom.realize_onFormula _ _).mpr hw⟩
        correct := fun A _ _ _ _ => (D.iso_invariant
          (RelFOInterpretation.liftSourceLEquiv LHom.sumInl I.total inferInstance)).symm } hD
  obtain ⟨d, hd⟩ := FPDefinable.digitDefinable hmem
  exact ⟨d, fun A _ _ _ _ h => (hd A).symm.trans (D.iso_invariant (I.totalLEquiv h))⟩

end Total

/-! ### The digits of a digit definition -/

section Spec

/-- A number with prescribed binary digits below a rank. -/
private theorem exists_testBit (f : ℕ → Prop) (N : ℕ) :
    ∃ V < 2 ^ N, ∀ j, V.testBit j = true ↔ j < N ∧ f j := by
  classical
  induction N with
  | zero => exact ⟨0, by norm_num, fun j => by simp⟩
  | succ N ih =>
    obtain ⟨V, hV, hbits⟩ := ih
    refine ⟨2 ^ N * (if f N then 1 else 0) + V, ?_, fun j => ?_⟩
    · have : (if f N then 1 else 0) ≤ 1 := by split_ifs <;> simp
      calc 2 ^ N * (if f N then 1 else 0) + V < 2 ^ N * 1 + 2 ^ N :=
            Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ this) hV
        _ = 2 ^ (N + 1) := by rw [pow_succ]; ring
    · rw [Nat.testBit_two_pow_mul_add _ hV]
      by_cases hj : j < N
      · rw [ite_eq_left hj, hbits]
        exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨hj, h.2⟩⟩
      · rw [ite_eq_right hj]
        rcases Nat.lt_or_ge N j with hlt | hge
        · have : ¬(j < N + 1) := by omega
          have h0 : (if f N then 1 else 0 : ℕ).testBit (j - N) = false := by
            obtain ⟨i, hi⟩ : ∃ i, j - N = i + 1 := ⟨j - N - 1, by omega⟩
            rw [hi]
            split_ifs <;> simp [Nat.testBit_succ]
          rw [h0]
          exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h.1 this⟩
        · have hjN : j = N := by omega
          subst hjN
          rw [Nat.sub_self]
          by_cases hf : f j <;> simp [hf]

variable {P : Type} [LinearOrder P] [Finite P]

open Classical in
/-- **A sum of place values over a set of positions has that set as its
digits**, and is below two to the number of positions. -/
theorem finsum_place_spec (S : P → Prop) :
    (∑ᶠ p : P, if S p then 2 ^ orank p else 0) < 2 ^ Nat.card P ∧
      ∀ p, bitsOf (∑ᶠ p : P, if S p then 2 ^ orank p else 0) p ↔ S p := by
  obtain ⟨V, hV, hbits⟩ := exists_testBit (fun j => ∃ p : P, orank p = j ∧ S p) (Nat.card P)
  have hS : ∀ p, bitsOf V p ↔ S p := fun p => by
    rw [bitsOf, hbits]
    exact ⟨fun ⟨_, q, hq, hSq⟩ => orank_inj hq ▸ hSq, fun h => ⟨orank_lt_card p, p, rfl, h⟩⟩
  have hsum : (∑ᶠ p : P, if S p then 2 ^ orank p else 0) = V :=
    (finsum_congr fun p => if_congr (hS p).symm rfl rfl).trans (finsum_bitsOf hV)
  rw [hsum]
  exact ⟨hV, hS⟩

end Spec

/-! ### One digit of a number, as a term -/

section BitTerm

variable {K N : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {γ : Type}

/-- **The digit of a number at a group and a position**, as a term taking
the values `0` and `1`: the number is divided by the weight of the group and
by the place value of the position, and reduced modulo `2`. -/
noncomputable def bitT (t : ATerm N γ) (τ m : ℕ) : ATerm N (γ ⊕ Fin m) :=
  .mod (.div (t.relabel Sum.inl)
    (.mul (ATerm.listProd (List.replicate τ (.prod m (.const 2)))) (.ofQTerm (powT ι))))
    (.const 2)

theorem eval_bitT {A : Type} [K.Structure A] [LinearOrder A] [N.Structure A]
    [ι.IsExpansionOn A] [Finite A] (t : ATerm N γ) (τ m : ℕ) (g : γ → A) (b : Fin m → A) :
    (bitT ι t τ m).eval (Sum.elim g b) =
      if (t.eval g).testBit (τ * Nat.card (Lex (Fin m → A)) + orank (toLex b)) = true
        then 1 else 0 := by
  have hpow : (∏ᶠ _ : Fin m → A, 2) = 2 ^ Nat.card (Lex (Fin m → A)) := by
    let := Fintype.ofFinite (Fin m → A)
    rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
      show Nat.card (Lex (Fin m → A)) = Nat.card (Fin m → A) from rfl, Nat.card_eq_fintype_card]
  simp only [bitT, ATerm.eval, ATerm.eval_relabel, Sum.elim_comp_inl, ATerm.eval_listProd,
    List.map_replicate, List.prod_replicate, ATerm.eval_ofQTerm, eval_powT, hpow]
  rw [← pow_mul, ← pow_add, mul_comm, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one
    (t.eval g / 2 ^ (τ * Nat.card (Lex (Fin m → A)) + orank (toLex b))) with h | h <;>
    simp [h]

/-- The digit of a number at the least tuple is its parity. -/
private theorem tupBits_bot {A : Type} [LinearOrder A] [Finite A] {ℓ : ℕ} (Z : ℕ)
    {u : Fin ℓ → A} (hu : ∀ (q : Fin ℓ) (a : A), u q ≤ a) :
    tupBits Z u ↔ Z.testBit 0 = true := by
  rw [tupBits, bitsOf, orank_eq_zero (tup_isBot_iff.mpr hu)]

end BitTerm

/-! ### The digits of an answer can be added to any tower -/

section AnsBit

variable {L : Language.{0, 0}} {k : ℕ}

/-- The ordered vocabulary with `k` parameters. -/
abbrev paramVocab (L : Language.{0, 0}) (k : ℕ) : Language.{0, 0} :=
  (L.sum Language.order).sum (paramLang k)

/-- The second copy of the order, read as the first. -/
def paramOrdHom (L : Language.{0, 0}) (k : ℕ) :
    (paramVocab L k).sum Language.order →ᴸ paramVocab L k :=
  LHom.sumElim (LHom.id _)
    ((LHom.sumInl : L.sum Language.order →ᴸ paramVocab L k).comp
      (LHom.sumInr : Language.order →ᴸ L.sum Language.order))

/-- The structure with parameters `p`. -/
@[instance_reducible]
def paramVocabStructure {A : Type} [L.Structure A] [LinearOrder A] (p : Fin k → A) :
    (paramVocab L k).Structure A :=
  @sumStructure (L.sum Language.order) (paramLang k) A _ (paramStructure p)

private theorem paramOrdHom_isExpansionOn {A : Type} [L.Structure A] [LinearOrder A]
    (p : Fin k → A) :
    @LHom.IsExpansionOn _ _ (paramOrdHom L k) A
      (@sumOrderStructure (paramVocab L k) A (paramVocabStructure p) _)
      (paramVocabStructure p) := by
  let := paramVocabStructure (L := L) p
  refine @LHom.IsExpansionOn.mk _ _ (paramOrdHom L k) A _ _ (fun f x => ?_) (fun R x => ?_)
  · rcases f with f | f
    · rfl
    · exact isEmptyElim f
  · rcases R with R | R <;> rfl

/-- The value of a digit definition over the vocabulary with parameters, at
given parameters. -/
noncomputable def paramValue (d : DigitLFPDef (paramVocab L k)) (A : Type) [L.Structure A]
    [LinearOrder A] (p : Fin k → A) : ℕ :=
  @DigitLFPDef.value _ d A (paramVocabStructure p) _

/-- The rules of a digit definition, the parameters being `k` more arguments
of every relation variable. -/
noncomputable def paramRules (d : DigitLFPDef (paramVocab L k)) :
    List (HornClause (L.sum Language.order) (d.B.param k) (d.k + k)) :=
  HornProgram.param (d.rules.map (HornClause.onLang (paramOrdHom L k)))

private theorem lfpAssign_paramRules (d : DigitLFPDef (paramVocab L k)) {A : Type}
    [L.Structure A] [LinearOrder A] (i : d.B.ι) (x : Fin (d.B.arity i) → A) (p : Fin k → A) :
    lfpAssign (paramRules d) (B := d.B.param k) i (Fin.append x p) ↔
      @lfpAssign _ d.B d.k A
        (@sumOrderStructure (paramVocab L k) A (paramVocabStructure p) _)
        d.rules i x := by
  refine (lfpAssign_param _ i x p).trans (iff_of_eq ?_)
  let := paramVocabStructure (L := L) p
  have := paramOrdHom_isExpansionOn (L := L) p
  exact congrFun (congrFun (lfpAssign_onLang (paramOrdHom L k) d.rules) i) x

private theorem paramValue_spec (d : DigitLFPDef (paramVocab L k)) (A : Type) [L.Structure A]
    [LinearOrder A] [Finite A] (p : Fin k → A) :
    paramValue d A p < 2 ^ (d.c * Nat.card A ^ d.ℓ) ∧
      ∀ (τ : Fin d.c) (x : Fin d.ℓ → A),
        bitsOf (paramValue d A p) (toLex (τ, toLex x) : Fin d.c ×ₗ Lex (Fin d.ℓ → A)) ↔
          lfpAssign (paramRules d) (B := d.B.param k) (d.bit τ)
            (Fin.append (fun j => x (Fin.cast (d.arity_bit τ) j)) p) := by
  let := paramVocabStructure (L := L) p
  have h := finsum_place_spec (P := Fin d.c ×ₗ Lex (Fin d.ℓ → A)) (d.Holds A)
  have hcard : Nat.card (Fin d.c ×ₗ Lex (Fin d.ℓ → A)) = d.c * Nat.card A ^ d.ℓ := by
    rw [show Nat.card (Fin d.c ×ₗ Lex (Fin d.ℓ → A)) =
      Nat.card (Fin d.c × Lex (Fin d.ℓ → A)) from rfl, Nat.card_prod, Nat.card_fin,
      card_lex_tuple]
  refine ⟨hcard ▸ h.1, fun τ x => (h.2 _).trans ?_⟩
  exact (lfpAssign_paramRules d (d.bit τ) _ p).symm

/-- **The digits of an answer, at the positions a round of queries reads them,
can be added to any tower**: the digit of the group `τ` at an `m`-tuple, for
the value of a digit definition at given parameters. -/
theorem addable_ansBit (e₀ : StepDef (L.sum Language.order))
    (d : DigitLFPDef (paramVocab L k)) {c : ℕ} (m : ℕ) (τ : Fin c) :
    Addable e₀ (fun A _ _ (x : Fin (k + m) → A) =>
      (paramValue d A fun j => x (Fin.castAdd m j)).testBit
        (orank (toLex (τ, toLex fun j : Fin m => x (Fin.natAdd k j)) :
          Fin c ×ₗ Lex (Fin m → A))) = true) := by
  classical
  intro e _
  -- the digit relations of the definition, with the parameters as arguments
  obtain ⟨e₁, y₁, b, hb⟩ := Addable.family (e₀ := e) (J := Fin d.c)
    (r := fun τ' => d.B.arity (d.bit τ') + k)
    (R := fun τ' A _ _ x => lfpAssign (A := A) (paramRules d) (B := d.B.param k) (d.bit τ') x)
    (fun τ' => addable_lfp (paramRules d) (d.bit τ')) e (StepDef.Ext.refl e)
  -- the value, as a term
  let ts : ∀ τ' : Fin d.c, Fin (d.B.arity (d.bit τ') + k) → Fin k ⊕ Fin d.ℓ := fun τ' =>
    Fin.addCases (fun j => Sum.inr (Fin.cast (d.arity_bit τ') j)) Sum.inl
  let Nt : ATerm ((L.sum Language.order).sum e₁.B.lang) (Fin k) :=
    groupsT (K := L) LHom.sumInl d.c d.ℓ fun τ' => ctxAt (b τ') (ts τ')
  have hts : ∀ (A : Type) (τ' : Fin d.c) (p : Fin k → A) (x : Fin d.ℓ → A),
      (fun j => Sum.elim p x (ts τ' j)) =
        Fin.append (fun j => x (Fin.cast (d.arity_bit τ') j)) p := by
    intro A τ' p x
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [ts, Fin.addCases_left, Sum.elim_inr, Fin.append_left]
    · simp only [ts, Fin.addCases_right, Sum.elim_inl, Fin.append_right]
  have hN : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (p : Fin k → A), @ATerm.eval _ A (ctxStr e₁ A) _ Nt p = paramValue d A p := by
    intro A _ _ _ _ p
    obtain ⟨hlt, hbits⟩ := paramValue_spec d A p
    let := e₁.B.structure (e₁.inflLimit A)
    refine eval_groupsT (K := L) LHom.sumInl _ p (fun τ' x => ?_) hlt
    refine (realize_ctxAt (hb τ') A (ts τ') (Sum.elim p x)).trans ?_
    rw [hts A τ' p x]
    exact (hbits τ' x).symm
  -- the digit to compute, as a term with values `0` and `1`
  let T : ATerm ((L.sum Language.order).sum e₁.B.lang) (Fin k ⊕ Fin m) :=
    bitT (K := L) LHom.sumInl Nt τ m
  let f : Fin k ⊕ Fin m → Fin (k + m) := Sum.elim (Fin.castAdd m) (Fin.natAdd k)
  obtain ⟨e₂, y₂, g, hg⟩ := dig_aterm (e₀ := e₁) (ℓ := T.width) T f le_rfl e₁
    (StepDef.Ext.refl e₁)
  -- the formula of the digit
  let ψ₁ : ((L.sum Language.order).sum e₂.B.lang).Formula (Fin (k + m)) :=
    if h : (τ : ℕ) < d.c then
      Formula.iExs (Fin (d.B.arity (d.bit ⟨τ, h⟩) + k)) (ctxAt (y₂.sym (b ⟨τ, h⟩)) Sum.inr)
    else ⊥
  let ψ₂ : ((L.sum Language.order).sum e₂.B.lang).Formula (Fin (k + m)) :=
    Formula.iExs (Fin T.width)
      (LHom.sumInl.onFormula (minTupF (L := L) Sum.inr) ⊓ ctxAt g (Fin.addCases Sum.inl Sum.inr))
  suffices key : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
      (x : Fin (k + m) → A),
      (@Formula.Realize _ A (ctxStr e₂ A) _ ((oneElF ⊓ ψ₁) ⊔ (∼oneElF ⊓ ψ₂)) x) ↔
        (paramValue d A fun j => x (Fin.castAdd m j)).testBit
          (orank (toLex (τ, toLex fun j : Fin m => x (Fin.natAdd k j)) :
            Fin c ×ₗ Lex (Fin m → A))) = true by
    obtain ⟨e₃, y₃, j, hj⟩ := exists_ext_of_formula e₂ ((oneElF ⊓ ψ₁) ⊔ (∼oneElF ⊓ ψ₂)) _ key
    exact ⟨e₃, (y₁.trans y₂).trans y₃, j, hj⟩
  intro A _ _ _ _ x
  set p : Fin k → A := fun j => x (Fin.castAdd m j) with hp
  set bv : Fin m → A := fun j => x (Fin.natAdd k j) with hbv
  obtain ⟨hlt, hbits⟩ := paramValue_spec d A p
  rw [orank_prodLex, orank_fin]
  let := e₂.B.structure (e₂.inflLimit A)
  refine Formula.realize_sup.trans ?_
  rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_not, realize_oneElF]
  by_cases hs : Subsingleton A
  · -- one element: the digit of the group, if there is such a group
    have hcard : Nat.card (Lex (Fin m → A)) = 1 :=
      @Nat.card_of_subsingleton _ (toLex bv) (inferInstanceAs (Subsingleton (Fin m → A)))
    have hrank : orank (toLex bv) = 0 :=
      orank_eq_zero fun a => le_of_eq
        (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin m → A))) _ _)
    have hone : Nat.card A = 1 := @Nat.card_of_subsingleton _ (Classical.arbitrary A) hs
    rw [hcard, hrank, mul_one, add_zero]
    refine (or_iff_left fun h => h.1 hs).trans ((and_iff_right hs).trans ?_)
    by_cases h : (τ : ℕ) < d.c
    · simp only [ψ₁, h, ↓reduceDIte]
      rw [Formula.realize_iExs]
      let x₀ : Fin d.ℓ → A := fun _ => Classical.arbitrary A
      have hb' := fun z => realize_ctxAt ((hb ⟨τ, h⟩).ext y₂) A Sum.inr (Sum.elim x z)
      have hrank₀ : orank (toLex (⟨τ, h⟩, toLex x₀) : Fin d.c ×ₗ Lex (Fin d.ℓ → A)) = τ := by
        rw [orank_prodLex, orank_fin,
          @Nat.card_of_subsingleton _ (toLex x₀) (inferInstanceAs (Subsingleton (Fin d.ℓ → A))),
          orank_eq_zero fun a => le_of_eq
            (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (Fin d.ℓ → A))) _ _)]
        simp
      have hbit := hbits ⟨τ, h⟩ x₀
      rw [bitsOf, hrank₀] at hbit
      refine Iff.trans ?_ hbit.symm
      constructor
      · rintro ⟨z, hz⟩
        have := (hb' z).mp hz
        rwa [show (fun k_1 => Sum.elim x z (Sum.inr k_1)) =
          Fin.append (fun j => x₀ (Fin.cast (d.arity_bit ⟨τ, h⟩) j)) p from
            Subsingleton.elim _ _] at this
      · intro hz
        refine ⟨Fin.append (fun j => x₀ (Fin.cast (d.arity_bit ⟨τ, h⟩) j)) p, (hb' _).mpr ?_⟩
        exact hz
    · simp only [ψ₁, h, ↓reduceDIte]
      refine iff_of_false (fun hf => hf) ?_
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num)
        (by rw [hone, one_pow, mul_one]; omega)))]
      exact Bool.false_ne_true
  · -- at least two elements: the digit computed by the tower
    refine (or_iff_right fun h => hs h.1).trans ((and_iff_right hs).trans ?_)
    simp only [ψ₂]
    rw [Formula.realize_iExs]
    have hF : ∀ u : Fin T.width → A,
        guard (atermFam e₁ T f) A (fun i => Sum.elim x u (Fin.addCases Sum.inl Sum.inr
          (Fin.castAdd T.width i))) =
          if (paramValue d A p).testBit (τ * Nat.card (Lex (Fin m → A)) + orank (toLex bv)) = true
            then 1 else 0 := by
      intro u
      have hx : (fun i : Fin (k + m) => Sum.elim x u (Fin.addCases Sum.inl Sum.inr
          (Fin.castAdd T.width i))) = x := by
        funext i
        simp only [Fin.addCases_left, Sum.elim_inl]
      rw [hx, Digits.guard, ite_eq_right hs, atermFam]
      have hxf : (fun y => x (f y)) = Sum.elim p bv := by
        funext y
        rcases y with y | y <;> rfl
      rw [hxf, ← hN A p]
      let := e₁.B.structure (e₁.inflLimit A)
      exact eval_bitT (K := L) LHom.sumInl Nt τ m p bv
    have hreal : ∀ u : Fin T.width → A,
        (LHom.sumInl.onFormula (minTupF (L := L) Sum.inr) ⊓
          ctxAt g (Fin.addCases Sum.inl Sum.inr)).Realize (Sum.elim x u) ↔
          (∀ (q : Fin T.width) (a : A), u q ≤ a) ∧
            tupBits (if (paramValue d A p).testBit
              (τ * Nat.card (Lex (Fin m → A)) + orank (toLex bv)) = true then 1 else 0) u := by
      intro u
      refine Formula.realize_inf.trans (and_congr ((LHom.realize_onFormula
        (LHom.sumInl : L.sum Language.order →ᴸ (L.sum Language.order).sum e₂.B.lang) _).trans
        (realize_minTupF (L := L) (v := Sum.elim x u) Sum.inr)) ?_)
      refine (realize_ctxAt hg A (Fin.addCases Sum.inl Sum.inr) (Sum.elim x u)).trans ?_
      rw [digRel, hF u]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      simp only [Fin.addCases_right, Sum.elim_inr]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨hmin, hbit⟩ := (hreal u).mp hu
      have := (tupBits_bot _ hmin).mp hbit
      by_contra hne
      rw [ite_eq_right hne] at this
      simp at this
    · intro h
      obtain ⟨a₀, ha₀'⟩ := Finite.exists_min (id : A → A)
      have ha₀ : ∀ a : A, a₀ ≤ a := ha₀'
      refine ⟨fun _ => a₀, (hreal _).mpr ⟨fun _ a => ha₀ a, ?_⟩⟩
      rw [tupBits_bot _ fun _ a => ha₀ a, ite_eq_left h]
      rfl

end AnsBit

/-! ### Substituting the answers into the post-processing -/

section Post

variable {L : Language.{0, 0}} {ι : Type} {c k m : ℕ}

/-- The digit relation of a family of answers: the relation
`DescriptiveComplexity.ansStructure` gives to the group `τ` of the family
`i`. -/
def ansBitRel (ans : ∀ (A : Type) [L.Structure A] [LinearOrder A], ι → (Fin k → A) → ℕ)
    (i : ι) (τ : Fin c) :
    ∀ (A : Type) [L.Structure A] [LinearOrder A], (Fin (k + m) → A) → Prop :=
  fun A _ _ x => (ans A i fun j => x (Fin.castAdd m j)).testBit
    (orank (toLex (τ, toLex fun j : Fin m => x (Fin.natAdd k j)) :
      Fin c ×ₗ Lex (Fin m → A))) = true

/-- The symbols of the answers, read as relation variables of a tower. -/
def ansHom {e : StepDef (L.sum Language.order)} (a : ι × Fin c → e.B.lang.Relations (k + m)) :
    ansLang ι c k m →ᴸ (L.sum Language.order).sum e.B.lang where
  onFunction := fun {_} f => isEmptyElim f
  onRelation := fun {_} R =>
    match R with
    | .ans i τ => Sum.inr (a (i, τ))

/-- The ordered vocabulary with the answers, read over a tower that computes
them. -/
def ansTowerHom {e : StepDef (L.sum Language.order)}
    (a : ι × Fin c → e.B.lang.Relations (k + m)) :
    (L.sum (ansLang ι c k m)).sum Language.order →ᴸ (L.sum Language.order).sum e.B.lang :=
  LHom.sumElim
    (LHom.sumElim
      ((LHom.sumInl : L.sum Language.order →ᴸ (L.sum Language.order).sum e.B.lang).comp
        LHom.sumInl) (ansHom a))
    ((LHom.sumInl : L.sum Language.order →ᴸ (L.sum Language.order).sum e.B.lang).comp
      LHom.sumInr)

private theorem ansTowerHom_isExpansionOn {e : StepDef (L.sum Language.order)}
    {a : ι × Fin c → e.B.lang.Relations (k + m)}
    {ans : ∀ (A : Type) [L.Structure A] [LinearOrder A], ι → (Fin k → A) → ℕ}
    (ha : ∀ q, e.Computes (a q) (ansBitRel (m := m) ans q.1 q.2)) (A : Type) [L.Structure A]
    [LinearOrder A] [Finite A] [Nonempty A] :
    @LHom.IsExpansionOn _ _ (ansTowerHom a) A
      (@sumOrderStructure (L.sum (ansLang ι c k m)) A
        (@sumStructure L _ A _ (ansStructure c m (ans A))) _)
      (ctxStr e A) := by
  let := ansStructure c m (ans A)
  let := e.B.structure (e.inflLimit A)
  refine @LHom.IsExpansionOn.mk _ _ (ansTowerHom a) A _ _ (fun f x => ?_) (fun R x => ?_)
  · rcases f with (f | f) | f
    · rfl
    · exact isEmptyElim f
    · rfl
  · rcases R with (R | R) | R
    · rfl
    · cases R with
      | ans i τ => exact propext (ha (i, τ) A x)
    · rfl

/-- **A post-processing whose answers can be added to a tower is a definition
in QFO(LFP)**: the answers are computed by the tower, the least fixed point of
the post-processing is one more stratum, and the output is read on top. -/
theorem exists_qlfpDef_of_ans [Finite ι] (post : QLFPDef (L.sum (ansLang ι c k m)))
    (ans : ∀ (A : Type) [L.Structure A] [LinearOrder A], ι → (Fin k → A) → ℕ)
    (e₀ : StepDef (L.sum Language.order))
    (h : ∀ i τ, Addable e₀ (ansBitRel (c := c) (m := m) ans i τ)) :
    ∃ d : QLFPDef L, ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      d.value A = @QLFPDef.value _ post A
        (@sumStructure L _ A _ (ansStructure c m (ans A))) _ := by
  obtain ⟨e₃, -, a, ha⟩ := Addable.family (e₀ := e₀) (J := ι × Fin c) (r := fun _ => k + m)
    (R := fun q => ansBitRel (m := m) ans q.1 q.2) (fun q => h q.1 q.2) e₀
    (StepDef.Ext.refl e₀)
  obtain ⟨e₄, y₄, emb, har, hlim⟩ := exists_ext_of_rules e₃
    (post.rules.map (HornClause.onLang (ansTowerHom a)))
  let Λ₄ : ((L.sum (ansLang ι c k m)).sum Language.order).sum post.B.lang →ᴸ
      (L.sum Language.order).sum e₄.B.lang :=
    LHom.sumElim
      ((LHom.sumMap (LHom.id (L.sum Language.order))
        (SOBlock.homLHom y₄.emb y₄.arity_emb)).comp (ansTowerHom a))
      ((LHom.sumInr : e₄.B.lang →ᴸ (L.sum Language.order).sum e₄.B.lang).comp
        (SOBlock.homLHom emb har))
  obtain ⟨d, hd⟩ := ATerm.exists_qlfpDef_of_tower e₄ (.ofQTerm (post.out.onLHom Λ₄))
  refine ⟨d, fun A _ _ _ _ => (hd A).trans ?_⟩
  let sA : (L.sum (ansLang ι c k m)).Structure A :=
    @sumStructure L _ A _ (ansStructure c m (ans A))
  have hexp := ansTowerHom_isExpansionOn ha A
  have hlfp : SOBlock.homAssign emb har (e₄.inflLimit A) = lfpAssign (A := A) post.rules := by
    rw [hlim A]
    exact @lfpAssign_onLang _ _ post.B post.k A _ (ctxStr e₃ A) (ansTowerHom a) hexp post.rules
  have hexp₄ : @LHom.IsExpansionOn _ _ Λ₄ A
      (@sumStructure _ _ A _ (post.B.structure (lfpAssign (A := A) post.rules)))
      (ctxStr e₄ A) := by
    let := e₄.B.structure (e₄.inflLimit A)
    let := post.B.structure (lfpAssign (A := A) post.rules)
    refine @LHom.IsExpansionOn.mk _ _ Λ₄ A _ _ (fun f x => ?_) (fun R x => ?_)
    · rcases f with ((f | f) | f) | f
      · rfl
      · exact isEmptyElim f
      · rfl
      · exact isEmptyElim f
    · rcases R with ((R | R) | R) | R
      · rfl
      · cases R with
        | ans i τ => exact propext (((ha (i, τ)).ext y₄) A x)
      · rfl
      · exact congrFun (congrFun hlfp R.val) fun j => x (Fin.cast R.property j)
  refine (@ATerm.eval_ofQTerm _ A (ctxStr e₄ A) _ (post.out.onLHom Λ₄) default).trans ?_
  exact @QTerm.eval_onLHom _ _ Λ₄ A
    (@sumStructure _ _ A _ (post.B.structure (lfpAssign (A := A) post.rules)))
    (ctxStr e₄ A) hexp₄ _ post.out default

end Post

/-! ### The closure -/

section Closure

variable {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L'}

/-- **A problem that asks a round of queries to a problem of FP is in FP.** -/
theorem TruthTableStep.mem_FP (s : TruthTableStep C D) (hD : D ∈ FP) : C ∈ FP := by
  have := s.ιFinite
  have := s.tagFinite
  have hne : ∀ i, Nonempty (s.Tag i) := fun i => by
    let : L.Structure PUnit := ⟨fun f => isEmptyElim f, fun _ _ => False⟩
    obtain ⟨t, -⟩ := s.dom_nonempty PUnit i fun _ => PUnit.unit
    exact ⟨t⟩
  choose d hd using fun i => exists_digitDef_of_mem_FP (M := paramVocab L s.k) hD (s.query i)
  obtain ⟨q, hq⟩ := exists_qlfpDef_of_ans s.post
    (fun A _ _ i p => paramValue (d i) A p)
    (baseStep (⟨⟨Empty, fun x => x.elim⟩, 0, [], .const 0⟩ : QLFPDef L))
    (fun i τ => addable_ansBit _ (d i) s.m τ)
  refine ⟨q, fun A _ _ _ _ => (s.correct A).trans ?_⟩
  rw [hq A]
  have heq : (fun i => oracleAnswer D (s.query i) A) = fun i p => paramValue (d i) A p := by
    funext i p
    let := paramVocabStructure (L := L) p
    exact (hd i A (s.dom_nonempty A i p)).symm
  rw [heq]

/-- **FP is closed under truth-table reductions**: a counting problem that reduces
to a problem of FP by rounds of queries and parsimonious reductions is in
FP. -/
theorem mem_FP_of_truthTable (h : C ≤ᵗᵗ D) (hD : D ∈ FP) : C ∈ FP := by
  induction h with
  | refl _ => exact hD
  | step f _ ih => exact f.mem_FP (ih hD)
  | parsimonious f _ ih => exact mem_FP_of_relOrderedParsimonious f (ih hD)

/-- The closure of FP under truth-table reductions is FP. -/
theorem truthTableMem_FP_iff : FP.TruthTableMem C ↔ C ∈ FP :=
  ⟨fun ⟨_, _, _, hE, h⟩ => mem_FP_of_truthTable h hE, CountingClass.TruthTableMem.of_mem⟩

end Closure

end DescriptiveComplexity
