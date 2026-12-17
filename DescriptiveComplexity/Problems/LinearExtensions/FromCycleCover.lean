/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.LinearExtensions.HeightTwo
public import DescriptiveComplexity.Problems.LinearExtensions.Cover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.Problems.LinearExtensions.HeightTwo

/-!
# The permanent reduces to counting linear extensions in height two

`DescriptiveComplexity.sharpCycleCover_truthTable_of_countsLinExt`: counting
the cycle covers of a digraph, i.e., evaluating the permanent of a 0-1
matrix, reduces by a truth-table reduction to counting linear extensions,
all the queries being relations of height two. With the completeness of the
permanent this makes counting linear extensions `#P`-complete
(`DescriptiveComplexity.Problems.LinearExtensions`), a theorem
of [Brightwell and Winkler 1991][brightwell1991counting], and of
[Dittmer and Pak 2020][dittmer2020counting] in height two. The reduction is
not theirs, which goes from `#3SAT` through posets with literal and clause
points and needs an auxiliary count to be invertible modulo the primes it
uses; it keeps their method, counting modulo polynomially many primes with
blocks of points that are interchangeable, and Chinese remaindering.

## The queries

For a prime `P` and a digraph on `n` elements, the query is the **cover
relation** (`DescriptiveComplexity.coverRel`): its tops are the arcs; every
element `v` has a *row block* of `n ^ 2` lower points, below the arcs leaving
`v`, and a *column block* of `P - 1 - n ^ 2` lower points, below the arcs
entering `v`. In a linear extension the tops come in some order, and each
block comes before the first arc of its row or column. The extensions with a
given order of the tops number the product of the positions that no top
occupies, and that product is a multiple of `P` unless the tops occupy every
multiple of `P`; with the two sizes of blocks, this happens exactly when the
first `n` arcs form a cycle cover. Hence the number of linear extensions is
`(P - 1) ^ n * n ! * (m - n)!` times the number of cycle covers modulo `P`,
`m` being the number of arcs (`DescriptiveComplexity.leCount_coverRel_modEq`,
in `DescriptiveComplexity.Problems.LinearExtensions.Cover`). A digraph in
which some element has no successor or no predecessor has no cycle cover, and
its query is a relation with loops, which has no linear extension.

A query is a family indexed by the index of a code, with six parameters
(`DescriptiveComplexity.CoverLE.query`): the prime is the value of the code
plus `n ^ 2 + 1`, so that the lower points of a column are the codes of a
smaller value, and those of a row the pairs of elements
(`DescriptiveComplexity.CoverLE.coverEquiv`,
`DescriptiveComplexity.CoverLE.dgArc_query`).

## The post-processing

`DescriptiveComplexity.CoverLE.postT` recovers `n ! * (m - n)!` times the
number of cycle covers by Chinese remaindering
(`DescriptiveComplexity.ATerm.crtT`) over the primes between
`n ^ 3 + n ^ 2 + 16` and its square, the residue modulo `P` being the answer
at the code `n ^ 2 + 1` below (`DescriptiveComplexity.ATerm.shiftT`) times
`(P - 1) ^ n`, and divides by the two factorials
(`DescriptiveComplexity.ATerm.factT`).

The target is any problem that counts linear extensions at least in height
two (`DescriptiveComplexity.CountsLinExt`), which covers
`DescriptiveComplexity.SharpLinearExtensions` and
`DescriptiveComplexity.SharpHeightTwoLinearExtensions` at once.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### The queries -/

namespace CoverLE

open LinExt (idx ordL arcF realize_arcF)

/-- The tags of a query: the tops, the lower points of the rows, and one tag
for each index of a code, for the lower points of the columns. -/
abbrev CTag : Type := Option (Option (Fin idx))

section Formulas

open Classical in
/-- “The code of index `i'` at the coordinates `sel` has a smaller value than
the code of index `i` at the coordinates `sel'`.” -/
noncomputable def ltCodeG {α : Type} {ℓ : ℕ} (i' i : Fin idx) (sel sel' : Fin ℓ → α) :
    ordL.Formula α :=
  if i' < i then ⊤ else if i' = i then lexSelLtF sel sel' else ⊥

/-- “Some element has no successor, or some element has no predecessor.” -/
noncomputable def defF {α : Type} : ordL.Formula α :=
  Formula.iExs (Fin 1) (Formula.iAlls (Fin 1) (∼(arcF (Sum.inl (Sum.inr 0)) (Sum.inr 0)))) ⊔
    Formula.iExs (Fin 1) (Formula.iAlls (Fin 1) (∼(arcF (Sum.inr 0) (Sum.inl (Sum.inr 0)))))

/-- The domain of a query at the code of index `i`. A top is an arc, held by
its first two coordinates; a lower point of a row holds its element and a
pair; a lower point of a column holds its element and a code of a value below
that of the parameters. The coordinates that are not used repeat the first
one. -/
noncomputable def domF (i : Fin idx) : CTag → (ordL.sum (paramLang 6)).Formula (Fin 7)
  | none => LHom.sumInl.onFormula (arcF 0 1 ⊓
      Formula.iInf fun s : Fin 5 => Term.equal (Term.var (Fin.natAdd 2 s)) (Term.var 0))
  | some none => LHom.sumInl.onFormula
      (Formula.iInf fun s : Fin 4 => Term.equal (Term.var (Fin.natAdd 3 s)) (Term.var 0))
  | some (some i') => Formula.atParams (ltCodeG i' i (fun s => Sum.inl s.succ) Sum.inr)

/-- The arcs of a query, apart from those of the degenerate case: from a
lower point of the row of `v` to the arcs leaving `v`, and from a lower point
of the column of `v` to the arcs entering `v`. -/
noncomputable def baseF : CTag → CTag → ordL.Formula (Fin 2 × Fin 7)
  | some none, none => Term.equal (Term.var ((0 : Fin 2), (0 : Fin 7))) (Term.var (1, 0))
  | some (some _), none => Term.equal (Term.var ((0 : Fin 2), (0 : Fin 7))) (Term.var (1, 1))
  | _, _ => ⊥

end Formulas

/-- **The query at a code**: the relation of
`DescriptiveComplexity.coverRel`, with a lower point of each row for each
pair of elements, and a lower point of each column for each code of a value
below that of the parameters. -/
noncomputable def query (i : Fin idx) :
    RelFOInterpretation (ordL.sum (paramLang 6)) Language.digraph CTag 7 where
  relFormula {n} R :=
    match n, R with
    | _, .arc => fun t => LHom.sumInl.onFormula (defF ⊔ baseF (t 0) (t 1))
  domFormula := domF i

/-! ### What a query defines -/

section Semantics

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Finite A]

theorem realize_ltCodeG {α : Type} {ℓ : ℕ} (i' i : Fin idx) (sel sel' : Fin ℓ → α)
    (v : α → A) :
    (ltCodeG i' i sel sel').Realize v ↔
      ATerm.codeVal idx (i', v ∘ sel) < ATerm.codeVal idx (i, v ∘ sel') := by
  rw [ATerm.codeVal_lt_codeVal_iff, ltCodeG]
  by_cases h : i' < i
  · simp [h]
  · by_cases h' : i' = i
    · simp only [h', lt_self_iff_false, ↓reduceIte, realize_lexSelLtF, false_or, true_and]
    · simp [h, h']

omit [Finite A] in
theorem realize_defF {α : Type} (v : α → A) :
    (defF (α := α)).Realize v ↔ Deficient fun x y : A => DGArc x y := by
  simp only [defF, Formula.realize_sup, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_not, realize_arcF, Sum.elim_inl, Sum.elim_inr, Deficient]
  exact or_congr
    ⟨fun ⟨q, h⟩ => ⟨q 0, fun w => h fun _ => w⟩, fun ⟨x, h⟩ => ⟨fun _ => x, fun q => h (q 0)⟩⟩
    ⟨fun ⟨q, h⟩ => ⟨q 0, fun w => h fun _ => w⟩, fun ⟨x, h⟩ => ⟨fun _ => x, fun q => h (q 0)⟩⟩

variable (i : Fin idx) (p : Fin 6 → A)

/-- The labels of the lower points of the columns: the codes of a value below
that of the parameters. -/
abbrev ColLow : Type :=
  {c : Fin idx × (Fin 6 → A) // ATerm.codeVal idx c < ATerm.codeVal idx (i, p)}

omit [Finite A] in
theorem realize_domF_top (w : Fin 7 → A) :
    letI := paramStructure p
    (domF i none).Realize w ↔ DGArc (w 0) (w 1) ∧ ∀ s : Fin 5, w (Fin.natAdd 2 s) = w 0 := by
  let := paramStructure p
  change (LHom.sumInl.onFormula _ : (ordL.sum (paramLang 6)).Formula _).Realize _ ↔ _
  rw [LHom.realize_onFormula, Formula.realize_inf, realize_arcF, Formula.realize_iInf]
  exact Iff.rfl

omit [Finite A] in
theorem realize_domF_row (w : Fin 7 → A) :
    letI := paramStructure p
    (domF i (some none)).Realize w ↔ ∀ s : Fin 4, w (Fin.natAdd 3 s) = w 0 := by
  let := paramStructure p
  change (LHom.sumInl.onFormula _ : (ordL.sum (paramLang 6)).Formula _).Realize _ ↔ _
  rw [LHom.realize_onFormula, Formula.realize_iInf]
  exact Iff.rfl

theorem realize_domF_col (i' : Fin idx) (w : Fin 7 → A) :
    letI := paramStructure p
    (domF i (some (some i'))).Realize w ↔
      ATerm.codeVal idx (i', w ∘ Fin.succ) < ATerm.codeVal idx (i, p) := by
  let := paramStructure p
  refine (Formula.realize_atParams p w _).trans ?_
  rw [realize_ltCodeG]
  exact Iff.rfl

/-- The tuple of a top: the arc, then its source repeated. -/
def topTuple (x y : A) : Fin 7 → A := Fin.cons x (Fin.cons y fun _ : Fin 5 => x)

/-- The tuple of a lower point of a row: its element, a pair, then its
element repeated. -/
def rowTuple (x : A) (q : Fin 2 → A) : Fin 7 → A :=
  Fin.cons x (Fin.append q fun _ : Fin 4 => x)

/-- **The points of a query**: the arcs, a lower point for each element and
each pair, and a lower point for each element and each code below the
parameters. -/
noncomputable def coverEquiv :
    (letI := paramStructure p; (query i).MapRel A) ≃
      Arc (fun x y : A => DGArc x y) ⊕ (A × (Fin 2 → A)) ⊕ (A × ColLow i p) := by
  let := paramStructure p
  exact
    { toFun := fun x =>
        match x with
        | ⟨(none, w), h⟩ => Sum.inl ⟨(w 0, w 1), ((realize_domF_top i p w).mp h).1⟩
        | ⟨(some none, w), _⟩ =>
          Sum.inr (Sum.inl (w 0, fun s : Fin 2 => w (Fin.natAdd 1 (Fin.castAdd 4 s))))
        | ⟨(some (some i'), w), h⟩ =>
          Sum.inr (Sum.inr (w 0, ⟨(i', w ∘ Fin.succ), (realize_domF_col i p i' w).mp h⟩))
      invFun := fun y =>
        match y with
        | Sum.inl e => ⟨(none, topTuple e.val.1 e.val.2),
            (realize_domF_top i p _).mpr ⟨e.property, fun s => by fin_cases s <;> rfl⟩⟩
        | Sum.inr (Sum.inl (x, q)) => ⟨(some none, rowTuple x q),
            (realize_domF_row i p _).mpr fun s => by fin_cases s <;> rfl⟩
        | Sum.inr (Sum.inr (x, c)) =>
          ⟨(some (some c.val.1), Fin.cons x c.val.2), (realize_domF_col i p _ _).mpr c.property⟩
      left_inv := by
        rintro ⟨⟨t, w⟩, h⟩
        rcases t with _ | _ | i'
        · have h2 := ((realize_domF_top i p w).mp h).2
          refine Subtype.ext (Prod.ext rfl (funext fun s => ?_))
          fin_cases s
          · rfl
          · rfl
          · exact (h2 0).symm
          · exact (h2 1).symm
          · exact (h2 2).symm
          · exact (h2 3).symm
          · exact (h2 4).symm
        · have h2 := (realize_domF_row i p w).mp h
          refine Subtype.ext (Prod.ext rfl (funext fun s => ?_))
          fin_cases s
          · rfl
          · rfl
          · rfl
          · exact (h2 0).symm
          · exact (h2 1).symm
          · exact (h2 2).symm
          · exact (h2 3).symm
        · refine Subtype.ext (Prod.ext rfl (funext fun s => ?_))
          fin_cases s <;> rfl
      right_inv := by
        rintro (e | ⟨x, q⟩ | ⟨x, c⟩)
        · rfl
        · refine congrArg Sum.inr (congrArg Sum.inl (Prod.ext rfl (funext fun s => ?_)))
          fin_cases s <;> rfl
        · rfl }

/-- **The arcs of a query are those of the cover relation.** -/
theorem dgArc_query (a b : (letI := paramStructure p; (query i).MapRel A)) :
    letI := paramStructure p
    DGArc a b ↔ coverRel (fun x y : A => DGArc x y) (coverEquiv i p a) (coverEquiv i p b) := by
  let := paramStructure p
  change RelMap dgArc ![a, b] ↔ _
  rw [RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨ta, wa⟩, ha⟩ := a
  obtain ⟨⟨tb, wb⟩, hb⟩ := b
  change (LHom.sumInl.onFormula _ : (ordL.sum (paramLang 6)).Formula _).Realize _ ↔ _
  rw [LHom.realize_onFormula, Formula.realize_sup, realize_defF]
  refine or_congr Iff.rfl ?_
  rcases ta with _ | _ | ia <;> rcases tb with _ | _ | ib <;> exact Iff.rfl

end Semantics

/-! ### The answers -/

section Answers

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Finite A]
  (i : Fin idx) (p : Fin 6 → A) {D : CountingProblem Language.digraph}

/-- The number the Chinese remaindering recovers: the number of cycle covers,
times the two factorials that count the orders of the tops. -/
noncomputable def scaled (A : Type) [Language.digraph.Structure A] : ℕ :=
  (Nat.card A).factorial *
    (Nat.card (Arc fun x y : A => DGArc x y) - Nat.card A).factorial * SharpCycleCover A

/-- **The answer to a query is the count of the cover relation**, or `0` when
that relation is not of height two. -/
theorem oracleAnswer_query (hD : CountsLinExt D) :
    oracleAnswer D (query i) A p =
        leCount (coverRel (Λr := Fin 2 → A) (Λc := ColLow i p) fun x y : A => DGArc x y) ∨
      ¬HeightTwo (coverRel (Λr := Fin 2 → A) (Λc := ColLow i p) fun x y : A => DGArc x y) ∧
        oracleAnswer D (query i) A p = 0 := by
  let := paramStructure p
  rcases hD ((query i).MapRel A) with h | ⟨h, h0⟩
  · exact Or.inl (h.trans (leCount_congr (coverEquiv i p) (dgArc_query i p)))
  · exact Or.inr ⟨fun hH => h ((heightTwo_congr (coverEquiv i p) (dgArc_query i p)).mpr hH), h0⟩

/-- **The answer at a prime is the scaled number of cycle covers, times a
unit**: the prime is the value of the parameters plus `n ^ 2 + 1`. -/
theorem oracleAnswer_query_modEq [Nonempty A] (hD : CountsLinExt D) {P : ℕ} (hP : P.Prime)
    (hPv : ATerm.codeVal idx (i, p) + (Nat.card A ^ 2 + 1) = P)
    (hbig : (Nat.card A ^ 2 + Nat.card A) * Nat.card A < P) :
    oracleAnswer D (query i) A p ≡ (P - 1) ^ Nat.card A * scaled A [MOD P] := by
  rcases oracleAnswer_query i p hD with h | ⟨hH, h0⟩
  · rw [h]
    have hr : Nat.card (Fin 2 → A) = Nat.card A ^ 2 := by rw [Nat.card_fun, Nat.card_fin]
    have hc : Nat.card (ColLow i p) = ATerm.codeVal idx (i, p) :=
      ATerm.card_codeVal_lt (le_of_lt (ATerm.codeVal_lt _))
    have hsum : Nat.card (Fin 2 → A) + Nat.card (ColLow i p) = P - 1 := by
      rw [hr, hc, ← hPv]
      generalize Nat.card A ^ 2 = a
      omega
    refine leCount_coverRel_modEq _ hP hsum ?_ (by rwa [hr])
    rw [hr, sq]
    have h0 : 0 < Nat.card A := Nat.card_pos
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt h0 one_pos) h0
  · rw [h0]
    have hdef : Deficient fun x y : A => DGArc x y := by
      by_contra hcon
      exact hH (heightTwo_coverRel hcon)
    have h0' : SharpCycleCover A = 0 := by
      have : IsEmpty {F : A → A → Prop // IsCycleCover (fun x y : A => DGArc x y) F} := by
        refine ⟨fun F => ?_⟩
        rcases hdef with ⟨v, hv⟩ | ⟨w, hw⟩
        · obtain ⟨y, hy, -⟩ := F.property.1 v
          exact hv y (F.property.2.2 v y hy)
        · obtain ⟨x, hx, -⟩ := F.property.2.1 w
          exact hw x (F.property.2.2 x w hx)
      exact Nat.card_of_isEmpty
    rw [scaled, h0', mul_zero, mul_zero]

/-- The answers have polynomially many digits. -/
theorem oracleAnswer_query_lt [Nonempty A] (hD : CountsLinExt D) :
    oracleAnswer D (query i) A p < 2 ^ (327 ^ 2 * Nat.card A ^ 14) := by
  have hle' : oracleAnswer D (query i) A p ≤
      leCount (coverRel (Λr := Fin 2 → A) (Λc := ColLow i p) fun x y : A => DGArc x y) := by
    rcases oracleAnswer_query i p hD with h | ⟨-, h0⟩
    · exact h.le
    · rw [h0]
      exact Nat.zero_le _
  refine lt_of_le_of_lt hle' ?_
  set N := Nat.card (Arc (fun x y : A => DGArc x y) ⊕ (A × (Fin 2 → A)) ⊕ (A × ColLow i p))
    with hN
  have hn : 0 < Nat.card A := Nat.card_pos
  have hpos : N ≠ 0 := Nat.card_ne_zero.mpr
    ⟨⟨Sum.inr (Sum.inl (Classical.arbitrary A, fun _ => Classical.arbitrary A))⟩, inferInstance⟩
  have hle : N ≤ 327 * Nat.card A ^ 7 := by
    have h1 : Nat.card (ColLow i p) ≤ 325 * Nat.card A ^ 6 := by
      refine (Finite.card_subtype_le _).trans (le_of_eq ?_)
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fun, Nat.card_fin]
    have h2 : Nat.card (Arc fun x y : A => DGArc x y) ≤ Nat.card A ^ 2 := by
      refine (Finite.card_subtype_le _).trans (le_of_eq ?_)
      rw [Nat.card_prod, sq]
    have h3 : Nat.card A ^ 2 ≤ Nat.card A ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
    have h4 : Nat.card A * Nat.card A ^ 2 ≤ Nat.card A ^ 7 := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hn (by norm_num)
    rw [hN, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin]
    calc Nat.card (Arc fun x y : A => DGArc x y) +
          (Nat.card A * Nat.card A ^ 2 + Nat.card A * Nat.card (ColLow i p))
        ≤ Nat.card A ^ 7 + (Nat.card A ^ 7 + Nat.card A * (325 * Nat.card A ^ 6)) :=
          Nat.add_le_add (h2.trans h3) (Nat.add_le_add h4 (Nat.mul_le_mul_left _ h1))
      _ = 327 * Nat.card A ^ 7 := by ring
  calc leCount (coverRel (Λr := Fin 2 → A) (Λc := ColLow i p) fun x y : A => DGArc x y)
      ≤ N.factorial := leCount_le_factorial _
    _ ≤ N ^ N := Nat.factorial_le_pow N
    _ < (2 ^ N) ^ N := Nat.pow_lt_pow_left Nat.lt_two_pow_self hpos
    _ = 2 ^ (N * N) := (pow_mul 2 N N).symm
    _ ≤ 2 ^ (327 ^ 2 * Nat.card A ^ 14) := Nat.pow_le_pow_right (by norm_num) (by
        calc N * N ≤ (327 * Nat.card A ^ 7) * (327 * Nat.card A ^ 7) := Nat.mul_le_mul hle hle
          _ = 327 ^ 2 * Nat.card A ^ 14 := by ring)

omit [LinearOrder A] in
/-- There are at most `n ^ n` cycle covers. -/
theorem sharpCycleCover_le : SharpCycleCover A ≤ Nat.card A ^ Nat.card A := by
  rw [← Nat.card_fun]
  refine Nat.card_le_card_of_injective
    (fun F : {F : A → A → Prop // IsCycleCover (fun x y : A => DGArc x y) F} => F.property.toFun)
    fun F F' h => Subtype.ext (funext fun x => funext fun y => propext ?_)
  have key : ∀ G : {F : A → A → Prop // IsCycleCover (fun x y : A => DGArc x y) F},
      G.val x y ↔ y = G.property.toFun x := fun G =>
    ⟨fun hxy => (G.property.1 x).unique hxy (G.property.rel_toFun x), fun hy =>
      hy ▸ G.property.rel_toFun x⟩
  rw [key F, key F']
  exact ⟨fun hy => hy.trans (congrFun h x), fun hy => hy.trans (congrFun h x).symm⟩

omit [LinearOrder A] in
/-- The scaled number of cycle covers has polynomially many digits. -/
theorem scaled_lt [Nonempty A] : scaled A < 2 ^ (Nat.card A ^ 4 + 2 * Nat.card A ^ 2) := by
  have hn : 0 < Nat.card A := Nat.card_pos
  have hE : Nat.card (Arc fun x y : A => DGArc x y) - Nat.card A ≤ Nat.card A ^ 2 := by
    refine (Nat.sub_le _ _).trans ((Finite.card_subtype_le _).trans (le_of_eq ?_))
    rw [Nat.card_prod, sq]
  have h1 : (Nat.card A).factorial ≤ 2 ^ Nat.card A ^ 2 :=
    calc (Nat.card A).factorial ≤ Nat.card A ^ Nat.card A := Nat.factorial_le_pow _
      _ ≤ (2 ^ Nat.card A) ^ Nat.card A := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ Nat.card A ^ 2 := by rw [← pow_mul, sq]
  have h2 : (Nat.card (Arc fun x y : A => DGArc x y) - Nat.card A).factorial ≤
      2 ^ Nat.card A ^ 4 :=
    calc _ ≤ (Nat.card A ^ 2).factorial := Nat.factorial_le hE
      _ ≤ (Nat.card A ^ 2) ^ Nat.card A ^ 2 := Nat.factorial_le_pow _
      _ ≤ (2 ^ Nat.card A ^ 2) ^ Nat.card A ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ Nat.card A ^ 4 := by rw [← pow_mul, ← pow_add]
  have h3 : SharpCycleCover A < 2 ^ Nat.card A ^ 2 :=
    calc SharpCycleCover A ≤ Nat.card A ^ Nat.card A := sharpCycleCover_le
      _ < (2 ^ Nat.card A) ^ Nat.card A := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
      _ = 2 ^ Nat.card A ^ 2 := by rw [← pow_mul, sq]
  calc scaled A ≤ 2 ^ Nat.card A ^ 2 * 2 ^ Nat.card A ^ 4 * SharpCycleCover A :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    _ < 2 ^ Nat.card A ^ 2 * 2 ^ Nat.card A ^ 4 * 2 ^ Nat.card A ^ 2 :=
        Nat.mul_lt_mul_of_pos_left h3 (by positivity)
    _ = 2 ^ (Nat.card A ^ 4 + 2 * Nat.card A ^ 2) := by rw [← pow_add, ← pow_add]; ring_nf

end Answers

/-! ### The post-processing -/

section Post

/-- The vocabulary of the post-processing. -/
abbrev postL : Language.{0, 0} := ansVocab Language.digraph (Fin idx) (327 ^ 2) 6 14

/-- The arc symbol of the source, in the vocabulary of the post-processing. -/
abbrev postArc : postL.Relations 2 := Sum.inl (Sum.inl dgArc)

/-- The number of elements, as a term. -/
noncomputable def nT : ATerm postL Empty := .sum 1 (.const 1)

/-- The number of arcs, as a term. -/
noncomputable def eT : ATerm postL Empty :=
  .sum 2 (.ind (Relations.formula₂ postArc (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))

/-- The difference `n ^ 2 + 1` between a prime and the value of the
parameters of its query. -/
noncomputable def kT : ATerm postL Empty := .add (.mul nT nT) (.const 1)

/-- The lower end `n ^ 3 + n ^ 2 + 16` of the interval of the primes. -/
noncomputable def loT : ATerm postL Empty :=
  .add (.add (.mul (.mul nT nT) nT) (.mul nT nT)) (.const 16)

/-- The upper end of the interval of the primes, the square of the lower
end. -/
noncomputable def hiT : ATerm postL Empty := .mul loT loT

/-- The residue of the scaled number of cycle covers modulo the prime of a
code: the answer at the code `n ^ 2 + 1` below, times the unit
`(P - 1) ^ n`. -/
noncomputable def resT (i : Fin idx) : ATerm postL (Empty ⊕ Fin 6) :=
  .mul (ATerm.shiftT (LHom.id postL) kT i fun j =>
      oracleAt Language.digraph (327 ^ 2) 14 j Sum.inr)
    (.prod 1 (.sub (ATerm.codeT (LHom.id postL) 6 i (Sum.inl ∘ Sum.inr)) (.const 1)))

/-- **The post-processing**: Chinese remaindering of the residues, over the
primes between `n ^ 3 + n ^ 2 + 16` and its square, then a division by the
two factorials. -/
noncomputable def postT : ATerm postL Empty :=
  .div (ATerm.crtT (LHom.id postL)
      (fun i => ATerm.primeInT (LHom.id postL) idx loT hiT i) resT)
    (.mul (ATerm.factT (LHom.id postL) 2 nT) (ATerm.factT (LHom.id postL) 2 (.sub eT nT)))

end Post

end CoverLE

open CoverLE in
/-- **Counting cycle covers reduces to counting linear extensions**, by a
truth-table reduction: one query for each prime of an interval, each at a
relation of height two, and Chinese remaindering. -/
theorem sharpCycleCover_truthTable_of_countsLinExt {D : CountingProblem Language.digraph}
    (hD : CountsLinExt D) : SharpCycleCover ≤ᵗᵗ D := by
  refine (TruthTableStep.nonempty_of_aterm (ι := Fin LinExt.idx) (k := 6) (c := 327 ^ 2) (m := 14)
    (Tag := fun _ => CTag) (dim := fun _ => 7) CoverLE.query
    (fun A _ _ _ _ i p => ?_) CoverLE.postT fun A _ _ _ _ => ?_).some.truthTableReducible
  · exact ⟨some none, rowTuple (Classical.arbitrary A) fun _ => Classical.arbitrary A,
      (realize_domF_row i p _).mpr fun s => by fin_cases s <;> rfl⟩
  · let := ansStructure (327 ^ 2) 14 fun i =>
      oracleAnswer D (CoverLE.query i) A
    have hn : 0 < Nat.card A := Nat.card_pos
    obtain ⟨n, hnA⟩ : ∃ n, n = Nat.card A := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = n * n := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = n * n * n := ⟨_, rfl⟩
    have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.mul_pos (hnA ▸ hn) (hnA ▸ hn)
    have hQX : Q ≤ X := by rw [hQ, hX]; exact Nat.le_mul_of_pos_right _ (hnA ▸ hn)
    have hnQ : n ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_right _ (hnA ▸ hn)
    have hnT : CoverLE.nT.eval (default : Empty → A) = n := by
      rw [CoverLE.nT, ATerm.eval_cardPow, pow_one, hnA]
    have hk : kT.eval (default : Empty → A) = Q + 1 := by
      simp only [kT, ATerm.eval, hnT, hQ]
    have hlo : CoverLE.loT.eval (default : Empty → A) = X + Q + 16 := by
      simp only [CoverLE.loT, ATerm.eval, hnT, hQ, hX]
    have hhi : CoverLE.hiT.eval (default : Empty → A) = (X + Q + 16) ^ 2 := by
      simp only [CoverLE.hiT, ATerm.eval, hlo, sq]
    have hcard6 : Nat.card A ^ 6 = X * X := by rw [hX, ← hnA]; ring
    have hcard4 : Nat.card A ^ 4 + 2 * Nat.card A ^ 2 = Q * Q + 2 * Q := by
      rw [hQ, ← hnA]; ring
    -- the scaled number of cycle covers
    have hscaled : (ATerm.crtT (LHom.id postL)
        (fun i => ATerm.primeInT (LHom.id postL) LinExt.idx CoverLE.loT CoverLE.hiT i) resT).eval
          (default : Empty → A) = scaled A := by
      refine ATerm.eval_crtT_primeInT (LHom.id postL) CoverLE.loT CoverLE.hiT resT
        (t := Q * Q + 2 * Q) hlo hhi (by omega) ?_ ?_ (hcard4 ▸ scaled_lt) fun c hc hlt hle => ?_
      · rw [hcard6]
        have hle : X + Q + 16 ≤ 18 * X := by omega
        have hXX : 0 < X * X := Nat.mul_pos (by omega) (by omega)
        calc (X + Q + 16) ^ 2 ≤ (18 * X) ^ 2 := Nat.pow_le_pow_left hle 2
          _ = 324 * (X * X) := by ring
          _ < 325 * (X * X) := by omega
      · nlinarith [Nat.mul_le_mul hQX hQX, Nat.zero_le (X * Q)]
      · -- the query whose prime is the value of `c`
        obtain ⟨d, hd⟩ := ATerm.exists_codeVal_eq (c₀ := LinExt.idx) (ℓ := 6) (A := A)
          (n := ATerm.codeVal LinExt.idx c - (Q + 1))
          (lt_of_le_of_lt (Nat.sub_le _ _) (ATerm.codeVal_lt c))
        have hdc : ATerm.codeVal LinExt.idx d + (Q + 1) = ATerm.codeVal LinExt.idx c := by omega
        have hans : (ATerm.shiftT (LHom.id postL) kT c.1 fun j =>
            oracleAt Language.digraph (327 ^ 2) 14 j Sum.inr).eval
              (Sum.elim (default : Empty → A) c.2) =
            oracleAnswer D (CoverLE.query d.1) A d.2 := by
          rw [ATerm.eval_shiftT (LHom.id postL) kT _ c d (by rw [hk]; exact hdc)]
          exact eval_oracleAt
            (fun i => oracleAnswer D (CoverLE.query i) A) d.1
            Sum.inr _ (CoverLE.oracleAnswer_query_lt d.1 _ hD)
        have hcode : ∀ q : Fin 1 → A,
            (ATerm.codeT (LHom.id postL) 6 c.1 (Sum.inl ∘ Sum.inr) :
              ATerm postL ((Empty ⊕ Fin 6) ⊕ Fin 1)).eval
                (Sum.elim (Sum.elim (default : Empty → A) c.2) q) = ATerm.codeVal LinExt.idx c :=
          fun q => ATerm.eval_codeT (LHom.id postL) c.1 _ _
        have hunit : (ATerm.prod 1 (.sub (ATerm.codeT (LHom.id postL) 6 c.1
            (Sum.inl ∘ Sum.inr)) (.const 1)) : ATerm postL (Empty ⊕ Fin 6)).eval
              (Sum.elim (default : Empty → A) c.2) =
            (ATerm.codeVal LinExt.idx c - 1) ^ Nat.card A := by
          let := Fintype.ofFinite (Fin 1 → A)
          simp only [ATerm.eval, hcode]
          rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
            ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, pow_one]
        have hmod := CoverLE.oracleAnswer_query_modEq d.1 d.2 hD hc
          (by rw [← hnA, sq, ← hQ]; exact hdc)
          (by rw [← hnA, show (n ^ 2 + n) * n = n * n * n + n * n by ring, ← hX, ← hQ]; omega)
        change (ATerm.mul _ _ : ATerm postL (Empty ⊕ Fin 6)).eval _ ≡ _ [MOD _]
        rw [ATerm.eval, hans, hunit]
        calc _ ≡ (ATerm.codeVal LinExt.idx c - 1) ^ Nat.card A * scaled A *
              (ATerm.codeVal LinExt.idx c - 1) ^ Nat.card A [MOD ATerm.codeVal LinExt.idx c] :=
            hmod.mul_right _
          _ = ((ATerm.codeVal LinExt.idx c - 1) ^ 2) ^ Nat.card A * scaled A := by ring
          _ ≡ 1 ^ Nat.card A * scaled A [MOD ATerm.codeVal LinExt.idx c] :=
            ((LinExt.pred_sq_modEq hc.two_le).pow _).mul_right _
          _ = scaled A := by rw [one_pow, one_mul]
    -- the number of arcs
    have heT : eT.eval (default : Empty → A) =
        Nat.card (Arc fun x y : A => DGArc x y) := by
      classical
      let := Fintype.ofFinite (Fin 2 → A)
      have hreal : ∀ q : Fin 2 → A,
          (Relations.formula₂ postArc (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) :
            postL.Formula (Empty ⊕ Fin 2)).Realize (Sum.elim (default : Empty → A) q) ↔
          DGArc (q 0) (q 1) := fun q =>
        Formula.realize_rel₂.trans ((relMap_sumInl _ _).trans (relMap_sumInl _ _))
      simp only [eT, ATerm.eval, hreal]
      rw [finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ((finTwoArrowEquiv A).subtypeEquiv fun q => Iff.rfl)
    have hsq : Nat.card A ≤ Nat.card A ^ 2 := by rw [sq, ← hnA, ← hQ]; exact hnQ
    have hf1 : (ATerm.factT (LHom.id postL) 2 CoverLE.nT).eval (default : Empty → A) =
        (Nat.card A).factorial := by
      rw [ATerm.eval_factT _ _ _ (by rw [hnT, hnA]; exact hsq), hnT, hnA]
    have hsub : (ATerm.sub eT CoverLE.nT).eval (default : Empty → A) =
        Nat.card (Arc fun x y : A => DGArc x y) - Nat.card A := by
      rw [ATerm.eval, heT, hnT, hnA]
    have hf2 : (ATerm.factT (LHom.id postL) 2 (.sub eT CoverLE.nT)).eval
        (default : Empty → A) =
        (Nat.card (Arc fun x y : A => DGArc x y) - Nat.card A).factorial := by
      rw [ATerm.eval_factT _ _ _ (by
        rw [hsub]
        refine (Nat.sub_le _ _).trans ((Finite.card_subtype_le _).trans (le_of_eq ?_))
        rw [Nat.card_prod, sq]), hsub]
    rw [ATerm.value, CoverLE.postT]
    change _ = _ / ((ATerm.factT (LHom.id postL) 2 CoverLE.nT).eval (default : Empty → A) *
      (ATerm.factT (LHom.id postL) 2 (.sub eT CoverLE.nT)).eval (default : Empty → A))
    rw [hscaled, hf1, hf2, scaled,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

/-- **Counting cycle covers reduces to counting linear extensions.** -/
theorem sharpCycleCover_truthTable_sharpLinearExtensions :
    SharpCycleCover ≤ᵗᵗ SharpLinearExtensions :=
  sharpCycleCover_truthTable_of_countsLinExt countsLinExt_sharpLinearExtensions

/-- **Counting cycle covers reduces to counting linear extensions in height
two.** -/
theorem sharpCycleCover_truthTable_sharpHeightTwoLinearExtensions :
    SharpCycleCover ≤ᵗᵗ SharpHeightTwoLinearExtensions :=
  sharpCycleCover_truthTable_of_countsLinExt countsLinExt_sharpHeightTwoLinearExtensions

end DescriptiveComplexity
