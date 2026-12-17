/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.LinearExtensions.Star
public import DescriptiveComplexity.Counting.TruthTableOneCall
public import DescriptiveComplexity.Counting.TruthTableParam
public import DescriptiveComplexity.Counting.Digits.NumTerm
import Mathlib.Tactic.FinCases
import all DescriptiveComplexity.OrderWalk

/-!
# Counting linear extensions reduces to height two

`DescriptiveComplexity.sharpLinearExtensions_truthTable_heightTwo`: counting
the linear extensions of a relation reduces to counting those of a relation
of height two, by a truth-table reduction. It is the reduction
of [Dittmer and Pak 2020][dittmer2020counting] (Section 6) in a variant with a
shorter count: the number of linear extensions is recovered from its residues
modulo polynomially many primes, each residue being read off the answer to
one query.

## The queries

For a prime `P`, the query is the **star relation**
(`DescriptiveComplexity.starRel`) with blocks of `P - 1` points: a top for
every element `y`, and `P - 1` lower points for every element `x`, each of
them below the top of `x` and the tops of the successors of `x`. Its number
of linear extensions is `(P - 1) ^ n` times that of the source modulo `P`
(`DescriptiveComplexity.leCount_starRel_modEq`); in the construction of
Dittmer and Pak only one of the lower points of `x` is below the tops of its
successors, and the count goes through binomial coefficients.

The primes are the values of the **codes** of
`DescriptiveComplexity.Counting.Digits.NumTerm`: an index below `325` and a
pair of elements. A query has the index as its family and the pair as its
parameters (`DescriptiveComplexity.LinExt.query`). Its points are tagged
triples: the tops carry the element and the parameters, and a lower point
carries the element and a code of positive value below that of the
parameters, which makes `P - 1` of them
(`DescriptiveComplexity.LinExt.starEquiv`,
`DescriptiveComplexity.LinExt.dgArc_query`). A query is asked at every code,
prime or not; only the answers at the primes are read.

## The post-processing

`DescriptiveComplexity.LinExt.postT` is the Chinese remaindering term
`DescriptiveComplexity.ATerm.crtT` over the primes between `2 * n + 16` and
its square, the residue modulo `P` being the answer times `(P - 1) ^ n`,
whose square is `1`. The source has at most `n !` linear extensions, fewer
than `2 ^ n ^ 2`, which is below the product of these primes
(`DescriptiveComplexity.two_pow_lt_prod_primes`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Counting in height two -/

section Count

variable {T T' : Type}

/-- The number of linear extensions of a relation of height two, and `0` for
the other relations. -/
noncomputable def h2Count (S : T → T → Prop) : ℕ :=
  Nat.card {F : T → T → Prop // HeightTwo S ∧ IsLinExt S F}

theorem h2Count_of_heightTwo {S : T → T → Prop} (h : HeightTwo S) : h2Count S = leCount S :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_right h)

theorem h2Count_of_not_heightTwo {S : T → T → Prop} (h : ¬HeightTwo S) : h2Count S = 0 := by
  have : IsEmpty {F : T → T → Prop // HeightTwo S ∧ IsLinExt S F} := ⟨fun F => h F.property.1⟩
  exact Nat.card_of_isEmpty

theorem heightTwo_congr (e : T ≃ T') {S : T → T → Prop} {S' : T' → T' → Prop}
    (h : ∀ x y, S x y ↔ S' (e x) (e y)) : HeightTwo S ↔ HeightTwo S' :=
  ⟨fun hS x y z hxy hyz => hS (e.symm x) (e.symm y) (e.symm z)
      ((h _ _).mpr (by simpa using hxy)) ((h _ _).mpr (by simpa using hyz)),
    fun hS x y z hxy hyz => hS _ _ _ ((h _ _).mp hxy) ((h _ _).mp hyz)⟩

theorem h2Count_congr (e : T ≃ T') {S : T → T → Prop} {S' : T' → T' → Prop}
    (h : ∀ x y, S x y ↔ S' (e x) (e y)) : h2Count S = h2Count S' := by
  have hiff : HeightTwo S ↔ HeightTwo S' := heightTwo_congr e h
  by_cases hS : HeightTwo S
  · rw [h2Count_of_heightTwo hS, h2Count_of_heightTwo (hiff.mp hS), leCount_congr e h]
  · rw [h2Count_of_not_heightTwo hS, h2Count_of_not_heightTwo fun h' => hS (hiff.mpr h')]

/-- A relation has at most as many linear extensions as its universe has
linear orders. -/
theorem leCount_le_factorial [Finite T] (S : T → T → Prop) :
    leCount S ≤ (Nat.card T).factorial := by
  rw [← leCount_false (T := T)]
  exact Nat.card_le_card_of_injective
    (fun F : {F : T → T → Prop // IsLinExt S F} =>
      (⟨F.val, F.property.mono fun _ _ h => h.elim⟩ :
        {F : T → T → Prop // IsLinExt (fun _ _ => False) F}))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)

theorem h2Count_le_factorial [Finite T] (S : T → T → Prop) :
    h2Count S ≤ (Nat.card T).factorial := by
  by_cases hS : HeightTwo S
  · rw [h2Count_of_heightTwo hS]
    exact leCount_le_factorial S
  · rw [h2Count_of_not_heightTwo hS]
    exact Nat.zero_le _

end Count

/-- **A problem counting linear extensions, at least in height two**: on
every digraph its value is the number of linear extensions of the arc
relation, or it is `0` at a relation that is not of height two. Both
`DescriptiveComplexity.SharpLinearExtensions` and
`DescriptiveComplexity.SharpHeightTwoLinearExtensions` are such problems, so a
reduction that only asks about relations of height two reaches both. -/
def CountsLinExt (D : CountingProblem Language.digraph) : Prop :=
  ∀ (B : Type) [Language.digraph.Structure B],
    D B = leCount (fun x y : B => DGArc x y) ∨
      ¬HeightTwo (fun x y : B => DGArc x y) ∧ D B = 0

theorem countsLinExt_sharpLinearExtensions : CountsLinExt SharpLinearExtensions :=
  fun _ _ => Or.inl rfl

theorem countsLinExt_sharpHeightTwoLinearExtensions :
    CountsLinExt SharpHeightTwoLinearExtensions := fun B _ => by
  by_cases h : HeightTwo fun x y : B => DGArc x y
  · exact Or.inl (h2Count_of_heightTwo h)
  · exact Or.inr ⟨h, h2Count_of_not_heightTwo h⟩

/-! ### The queries -/

namespace LinExt

/-- The number of indices of the codes: enough for the codes of pairs to
reach `(2 * n + 16) ^ 2` over `n` elements. -/
abbrev idx : ℕ := 325

/-- The tags of a query: the tops, and one tag for each index of a code, for
the lower points. -/
abbrev QTag : Type := Option (Fin idx)

/-- The ordered vocabulary of digraphs. -/
abbrev ordL : Language.{0, 0} := Language.digraph.sum Language.order

section Formulas

/-- The arc symbol of the source, in the ordered vocabulary. -/
abbrev arcSym : ordL.Relations 2 := Sum.inl dgArc

/-- The arc relation of the source. -/
def arcF {α : Type} (x y : α) : ordL.Formula α :=
  Relations.formula₂ arcSym (Term.var x) (Term.var y)

/-- The coordinates of a point of a query that hold its code. -/
def codeSel : Fin 2 → Fin 3 ⊕ Fin 2 := fun s => Sum.inl s.succ

open Classical in
/-- “The code of the point, of index `i'`, has a smaller value than the
parameters, read as a code of index `i`.” -/
noncomputable def ltCodeF (i' i : Fin idx) : ordL.Formula (Fin 3 ⊕ Fin 2) :=
  if i' < i then ⊤ else if i' = i then lexSelLtF codeSel Sum.inr else ⊥

open Classical in
/-- “The code of the point, of index `i'`, has a positive value.” -/
noncomputable def posCodeF (i' : Fin idx) : ordL.Formula (Fin 3 ⊕ Fin 2) :=
  if 0 < (i' : ℕ) then ⊤ else Formula.iExs (Fin 2) (lexSelLtF Sum.inr (Sum.inl ∘ codeSel))

/-- The domain of a query at the code of index `i`: the tops are the points
whose last two coordinates are the parameters, and the lower points are those
with a code of positive value below that of the parameters. -/
noncomputable def domF (i : Fin idx) : QTag → (ordL.sum (paramLang 2)).Formula (Fin 3)
  | none => Formula.atParams
      (Term.equal (Term.var (Sum.inl 1)) (Term.var (Sum.inr 0)) ⊓
        Term.equal (Term.var (Sum.inl 2)) (Term.var (Sum.inr 1)))
  | some i' => Formula.atParams (ltCodeF i' i ⊓ posCodeF i')

/-- The arcs of a query: from a lower point of `x` to the top of `x` and to
the tops of its successors, and from every top to every lower point when the
source has a loop. -/
noncomputable def starF : QTag → QTag → (ordL.sum (paramLang 2)).Formula (Fin 2 × Fin 3)
  | some _, none => LHom.sumInl.onFormula
      (Term.equal (Term.var ((0 : Fin 2), (0 : Fin 3))) (Term.var (1, 0)) ⊔ arcF (0, 0) (1, 0))
  | none, some _ => LHom.sumInl.onFormula
      (Formula.iExs (Fin 1) (arcF (Sum.inr 0) (Sum.inr 0)))
  | _, _ => ⊥

end Formulas

/-- **The query at a code**: the star relation of the source, with one lower
point of each element for each code of positive value below that of the
parameters. -/
noncomputable def query (i : Fin idx) :
    RelFOInterpretation (ordL.sum (paramLang 2)) Language.digraph QTag 3 where
  relFormula {n} R :=
    match n, R with
    | _, .arc => fun t => starF (t 0) (t 1)
  domFormula := domF i

/-! ### What a query defines -/

section Semantics

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Finite A]

omit [Finite A] in
theorem realize_arcF {α : Type} (x y : α) (v : α → A) :
    (arcF x y).Realize v ↔ DGArc (v x) (v y) := by
  refine Formula.realize_rel₂.trans ?_
  exact relMap_sumInl _ _

theorem realize_ltCodeF (i' i : Fin idx) (v : Fin 3 ⊕ Fin 2 → A) :
    (ltCodeF i' i).Realize v ↔
      ATerm.codeVal idx (i', v ∘ codeSel) < ATerm.codeVal idx (i, v ∘ Sum.inr) := by
  rw [ATerm.codeVal_lt_codeVal_iff, ltCodeF]
  by_cases h : i' < i
  · simp [h]
  · by_cases h' : i' = i
    · simp only [h', lt_self_iff_false, ↓reduceIte, realize_lexSelLtF, false_or, true_and]
    · simp [h, h']

theorem realize_posCodeF (i' : Fin idx) (v : Fin 3 ⊕ Fin 2 → A) :
    (posCodeF i').Realize v ↔ 0 < ATerm.codeVal idx (i', v ∘ codeSel) := by
  rw [ATerm.codeVal_pos_iff, posCodeF]
  by_cases h : 0 < (i' : ℕ)
  · simp [h]
  · simp only [h, ↓reduceIte, Formula.realize_iExs, realize_lexSelLtF, false_or]
    exact Iff.rfl

variable (i : Fin idx) (p : Fin 2 → A)

/-- The labels of the lower points of a query: the codes with a positive
value below that of the parameters. -/
abbrev Lower : Type :=
  {c : Fin idx × (Fin 2 → A) //
    0 < ATerm.codeVal idx c ∧ ATerm.codeVal idx c < ATerm.codeVal idx (i, p)}

omit [Finite A] in
theorem realize_domF_none (w : Fin 3 → A) :
    letI := paramStructure p
    (domF i none).Realize w ↔ w 1 = p 0 ∧ w 2 = p 1 := by
  let := paramStructure p
  refine (Formula.realize_atParams p w _).trans ?_
  simp only [Formula.realize_inf, Formula.realize_equal, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]

theorem realize_domF_some (i' : Fin idx) (w : Fin 3 → A) :
    letI := paramStructure p
    (domF i (some i')).Realize w ↔
      0 < ATerm.codeVal idx (i', w ∘ Fin.succ) ∧
        ATerm.codeVal idx (i', w ∘ Fin.succ) < ATerm.codeVal idx (i, p) := by
  let := paramStructure p
  refine (Formula.realize_atParams p w _).trans ?_
  rw [Formula.realize_inf, realize_ltCodeF, realize_posCodeF, and_comm]
  exact Iff.rfl

/-- **The points of a query**: a top for each element, and a lower point for
each element and each label. -/
noncomputable def starEquiv :
    (letI := paramStructure p; (query i).MapRel A) ≃ A ⊕ A × Lower i p := by
  let := paramStructure p
  exact
    { toFun := fun x =>
        match x with
        | ⟨(none, w), _⟩ => Sum.inl (w 0)
        | ⟨(some i', w), h⟩ =>
          Sum.inr (w 0, ⟨(i', w ∘ Fin.succ), (realize_domF_some i p i' w).mp h⟩)
      invFun := fun y =>
        match y with
        | Sum.inl x => ⟨(none, Fin.cons x p), (realize_domF_none i p _).mpr ⟨rfl, rfl⟩⟩
        | Sum.inr (x, c) =>
          ⟨(some c.val.1, Fin.cons x c.val.2), (realize_domF_some i p _ _).mpr c.property⟩
      left_inv := by
        rintro ⟨⟨t, w⟩, h⟩
        cases t with
        | none =>
          obtain ⟨h1, h2⟩ := (realize_domF_none i p w).mp h
          refine Subtype.ext (Prod.ext rfl (funext fun s => ?_))
          fin_cases s
          · rfl
          · exact h1.symm
          · exact h2.symm
        | some i' =>
          refine Subtype.ext (Prod.ext rfl (funext fun s => ?_))
          fin_cases s <;> rfl
      right_inv := by
        rintro (x | ⟨x, c⟩) <;> rfl }

/-- **The arcs of a query are those of the star relation.** -/
theorem dgArc_query (a b : (letI := paramStructure p; (query i).MapRel A)) :
    letI := paramStructure p
    DGArc a b ↔ starRel (fun x y : A => DGArc x y) (starEquiv i p a) (starEquiv i p b) := by
  let := paramStructure p
  change RelMap dgArc ![a, b] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨ta, wa⟩, ha⟩ := a
  obtain ⟨⟨tb, wb⟩, hb⟩ := b
  cases ta with
  | none =>
    cases tb with
    | none => exact Iff.rfl
    | some j =>
      change (LHom.sumInl.onFormula _ : (ordL.sum (paramLang 2)).Formula _).Realize _ ↔
        ∃ w : A, DGArc w w
      rw [LHom.realize_onFormula, Formula.realize_iExs]
      simp only [realize_arcF, Sum.elim_inr]
      exact ⟨fun ⟨q, h⟩ => ⟨q 0, h⟩, fun ⟨w, h⟩ => ⟨fun _ => w, h⟩⟩
  | some j =>
    cases tb with
    | none =>
      change (LHom.sumInl.onFormula _ : (ordL.sum (paramLang 2)).Formula _).Realize _ ↔
        wa 0 = wb 0 ∨ DGArc (wa 0) (wb 0)
      rw [LHom.realize_onFormula, Formula.realize_sup, Formula.realize_equal, realize_arcF]
      exact Iff.rfl
    | some j' => exact Iff.rfl

end Semantics

/-! ### The answers -/

section Answers

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Finite A]
  (i : Fin idx) (p : Fin 2 → A)

/-- **The answer to a query is the count of the star relation.** -/
theorem oracleAnswer_query :
    oracleAnswer SharpHeightTwoLinearExtensions (query i) A p =
      h2Count (starRel (Λ := Lower i p) fun x y : A => DGArc x y) := by
  let := paramStructure p
  exact h2Count_congr (starEquiv i p) (dgArc_query i p)

/-- **The answer at a prime is the number of linear extensions of the source,
times a unit**: `(P - 1) ^ n`, i.e., `(-1) ^ n`. -/
theorem oracleAnswer_query_modEq (hP : (ATerm.codeVal idx (i, p)).Prime) :
    oracleAnswer SharpHeightTwoLinearExtensions (query i) A p ≡
      (ATerm.codeVal idx (i, p) - 1) ^ Nat.card A * SharpLinearExtensions A
      [MOD ATerm.codeVal idx (i, p)] := by
  rw [oracleAnswer_query]
  by_cases hH : HeightTwo (starRel (Λ := Lower i p) fun x y : A => DGArc x y)
  · rw [h2Count_of_heightTwo hH]
    exact leCount_starRel_modEq _ hP
      (ATerm.card_codeVal_between (le_of_lt (ATerm.codeVal_lt _)))
  · rw [h2Count_of_not_heightTwo hH]
    obtain ⟨w, hw⟩ : ∃ w : A, DGArc w w := by
      by_contra hcon
      exact hH (heightTwo_starRel fun w hw => hcon ⟨w, hw⟩)
    have h0 : SharpLinearExtensions A = 0 := by
      have : IsEmpty {F : A → A → Prop // IsLinExt (fun x y : A => DGArc x y) F} :=
        ⟨fun F => F.property.1 w (F.property.2.2.2 w w hw)⟩
      exact Nat.card_of_isEmpty
    rw [h0, mul_zero]

/-- The answers have polynomially many digits. -/
theorem oracleAnswer_query_lt [Nonempty A] :
    oracleAnswer SharpHeightTwoLinearExtensions (query i) A p <
      2 ^ (326 ^ 2 * Nat.card A ^ 6) := by
  rw [oracleAnswer_query]
  set N := Nat.card (A ⊕ A × Lower i p) with hN
  have hn : 0 < Nat.card A := Nat.card_pos
  have hpos : N ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨Sum.inl (Classical.arbitrary A)⟩, inferInstance⟩
  have hle : N ≤ 326 * Nat.card A ^ 3 := by
    have h1 : Nat.card (Lower i p) ≤ 325 * Nat.card A ^ 2 := by
      refine (Finite.card_subtype_le _).trans (le_of_eq ?_)
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_fin]
    have h2 : Nat.card A ≤ Nat.card A ^ 3 := Nat.le_self_pow (by norm_num) _
    rw [hN, Nat.card_sum, Nat.card_prod]
    calc Nat.card A + Nat.card A * Nat.card (Lower i p)
        ≤ Nat.card A ^ 3 + Nat.card A * (325 * Nat.card A ^ 2) :=
          Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)
      _ = 326 * Nat.card A ^ 3 := by ring
  calc h2Count (starRel (Λ := Lower i p) fun x y : A => DGArc x y)
      ≤ N.factorial := h2Count_le_factorial _
    _ ≤ N ^ N := Nat.factorial_le_pow N
    _ < (2 ^ N) ^ N := Nat.pow_lt_pow_left Nat.lt_two_pow_self hpos
    _ = 2 ^ (N * N) := (pow_mul 2 N N).symm
    _ ≤ 2 ^ (326 ^ 2 * Nat.card A ^ 6) := Nat.pow_le_pow_right (by norm_num) (by
        calc N * N ≤ (326 * Nat.card A ^ 3) * (326 * Nat.card A ^ 3) := Nat.mul_le_mul hle hle
          _ = 326 ^ 2 * Nat.card A ^ 6 := by ring)

end Answers

/-! ### The post-processing -/

section Post

/-- The vocabulary of the post-processing. -/
abbrev postL : Language.{0, 0} := ansVocab Language.digraph (Fin idx) (326 ^ 2) 2 6

/-- The number of elements, as a term. -/
noncomputable def nT : ATerm postL Empty := .sum 1 (.const 1)

/-- The lower end `2 * n + 16` of the interval of the primes. -/
noncomputable def loT : ATerm postL Empty := .add (.mul (.const 2) nT) (.const 16)

/-- The upper end of the interval of the primes, the square of the lower
end. -/
noncomputable def hiT : ATerm postL Empty := .mul loT loT

/-- The residue of the number of linear extensions modulo the prime of a
code: the answer at the code, times the unit `(P - 1) ^ n`. -/
noncomputable def resT (i : Fin idx) : ATerm postL (Empty ⊕ Fin 2) :=
  .mul (oracleAt Language.digraph (326 ^ 2) 6 i Sum.inr)
    (.prod 1 (.sub (ATerm.codeT (LHom.id postL) 2 i (Sum.inl ∘ Sum.inr)) (.const 1)))

/-- **The post-processing**: Chinese remaindering of the residues, over the
primes between `2 * n + 16` and its square. -/
noncomputable def postT : ATerm postL Empty :=
  ATerm.crtT (LHom.id postL) (fun i => ATerm.primeInT (LHom.id postL) idx loT hiT i) resT

end Post

/-- The square of `P - 1` is `1` modulo `P`. -/
private theorem pred_sq_modEq {P : ℕ} (hP : 2 ≤ P) : (P - 1) ^ 2 ≡ 1 [MOD P] := by
  obtain ⟨q, rfl⟩ : ∃ q, P = q + 2 := ⟨P - 2, by omega⟩
  change (q + 2 - 1) ^ 2 % (q + 2) = 1 % (q + 2)
  rw [show (q + 2 - 1) ^ 2 = 1 + (q + 2) * q by
    rw [show q + 2 - 1 = q + 1 by omega]
    ring, Nat.add_mul_mod_self_left]

end LinExt

open LinExt in
/-- **Counting linear extensions reduces to counting them in height two**, by
a truth-table reduction: one query for each prime between `2 * n + 16` and
its square, and Chinese remaindering. -/
theorem sharpLinearExtensions_truthTable_heightTwo :
    SharpLinearExtensions ≤ᵗᵗ SharpHeightTwoLinearExtensions := by
  refine (TruthTableStep.nonempty_of_aterm (ι := Fin idx) (k := 2) (c := 326 ^ 2) (m := 6)
    (Tag := fun _ => QTag) (dim := fun _ => 3) query
    (fun A _ _ _ _ i p => ?_) postT fun A _ _ _ _ => ?_).some.truthTableReducible
  · exact ⟨none, Fin.cons (Classical.arbitrary A) p, (realize_domF_none i p _).mpr ⟨rfl, rfl⟩⟩
  · let := ansStructure (326 ^ 2) 6 fun i =>
      oracleAnswer SharpHeightTwoLinearExtensions (query i) A
    have hn : 0 < Nat.card A := Nat.card_pos
    have hnT : nT.eval (default : Empty → A) = Nat.card A := by
      rw [nT, ATerm.eval_cardPow, pow_one]
    have hlo : loT.eval (default : Empty → A) = 2 * Nat.card A + 16 := by
      simp only [loT, ATerm.eval, hnT]
    have hhi : hiT.eval (default : Empty → A) = (2 * Nat.card A + 16) ^ 2 := by
      simp only [hiT, ATerm.eval, hlo, sq]
    have hx : SharpLinearExtensions A < 2 ^ Nat.card A ^ 2 :=
      calc SharpLinearExtensions A ≤ (Nat.card A).factorial := leCount_le_factorial _
        _ ≤ Nat.card A ^ Nat.card A := Nat.factorial_le_pow _
        _ < (2 ^ Nat.card A) ^ Nat.card A :=
          Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
        _ = 2 ^ Nat.card A ^ 2 := by rw [← pow_mul, sq]
    rw [ATerm.value]
    refine (ATerm.eval_crtT_primeInT (LHom.id postL) loT hiT resT hlo hhi (by omega) ?_ ?_ hx
      fun c hc _ _ => ?_).symm
    · nlinarith [hn]
    · nlinarith [hn]
    · have hans : (oracleAt Language.digraph (326 ^ 2) 6 c.1 Sum.inr :
          ATerm postL (Empty ⊕ Fin 2)).eval (Sum.elim (default : Empty → A) c.2) =
          oracleAnswer SharpHeightTwoLinearExtensions (query c.1) A c.2 :=
        eval_oracleAt (fun i => oracleAnswer SharpHeightTwoLinearExtensions (query i) A) c.1
          Sum.inr _ (oracleAnswer_query_lt c.1 _)
      have hcode : ∀ q : Fin 1 → A,
          (ATerm.codeT (LHom.id postL) 2 c.1 (Sum.inl ∘ Sum.inr) :
            ATerm postL ((Empty ⊕ Fin 2) ⊕ Fin 1)).eval
              (Sum.elim (Sum.elim (default : Empty → A) c.2) q) = ATerm.codeVal idx c :=
        fun q => ATerm.eval_codeT (LHom.id postL) c.1 _ _
      have hunit : (ATerm.prod 1 (.sub (ATerm.codeT (LHom.id postL) 2 c.1 (Sum.inl ∘ Sum.inr))
          (.const 1)) : ATerm postL (Empty ⊕ Fin 2)).eval
            (Sum.elim (default : Empty → A) c.2) = (ATerm.codeVal idx c - 1) ^ Nat.card A := by
        let := Fintype.ofFinite (Fin 1 → A)
        simp only [ATerm.eval, hcode]
        rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, pow_one]
      have hmod := oracleAnswer_query_modEq c.1 c.2 hc
      change (ATerm.mul _ _ : ATerm postL (Empty ⊕ Fin 2)).eval _ ≡ _ [MOD _]
      rw [ATerm.eval, hans, hunit]
      calc _ ≡ (ATerm.codeVal idx c - 1) ^ Nat.card A * SharpLinearExtensions A *
            (ATerm.codeVal idx c - 1) ^ Nat.card A [MOD ATerm.codeVal idx c] :=
          hmod.mul_right _
        _ = ((ATerm.codeVal idx c - 1) ^ 2) ^ Nat.card A * SharpLinearExtensions A := by ring
        _ ≡ 1 ^ Nat.card A * SharpLinearExtensions A [MOD ATerm.codeVal idx c] :=
          ((pred_sq_modEq hc.two_le).pow _).mul_right _
        _ = SharpLinearExtensions A := by rw [one_pow, one_mul]

end DescriptiveComplexity
