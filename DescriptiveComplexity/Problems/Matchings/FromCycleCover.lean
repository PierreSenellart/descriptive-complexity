/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Matchings.Pendant
public import DescriptiveComplexity.Counting.Solve.TruthTable
public import DescriptiveComplexity.Counting.TruthTableParam
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Counting cycle covers reduces to counting matchings, by interpolation

`DescriptiveComplexity.sharpCycleCover_truthTable_sharpBipMatchings`: the
number of cycle covers of a digraph, i.e., its permanent, is computed from
the numbers of matchings of polynomially many bipartite graphs, by solving a
Vandermonde system (`DescriptiveComplexity.TruthTableStep.nonempty_of_solve`).
The theorem is [Valiant 1979][valiant1979enumeration]; the proof here
attaches pendant vertices and interpolates.

## The queries

There is one query for each element `p`: the double cover of the digraph,
with `r + 1` pendant vertices attached to every copy, `r` being the rank of
`p` (`DescriptiveComplexity.PendMatch.query`). Its number of matchings is

`∑ F, ((r + 2) ^ 2) ^ (n - k(F))`

over the partial covers `F` of the digraph, `k(F)` being the number of pairs
of `F` (`DescriptiveComplexity.card_pendMatching`). Grouped by degree, this is
the value at `x = (r + 2) ^ 2` of a polynomial of degree `n` with leading
coefficient `1` (the empty cover), whose coefficient of degree `e < n` is the
number `c_e` of partial covers with `n - e` pairs; the constant coefficient
`c_0` is the number of cycle covers.

## The system

Subtracting `x ^ n` leaves `n` unknowns `c_0, …, c_{n-1}` and `n` equations,
one for each rank `r`, with matrix `(((r + 2) ^ 2) ^ e)_{r, e}`: a Vandermonde
matrix at distinct points, hence nonsingular. The unknowns and the equations
are indexed by the elements, through their ranks, and the count sought is the
unknown at the least element. Pendant vertices only scale the count by
`r + 2` for each uncovered vertex, a number polynomial in `n`, so the
coefficients cannot be read off the digits of one answer: interpolation is
what recovers them.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace PendMatch

/-! ### The query -/

/-- The ordered vocabulary of digraphs. -/
abbrev dgOrd : Language.{0, 0} := Language.digraph.sum Language.order

/-- The tags of the query: `inl b` for the copies of the side `b`, `inr b`
for their pendant vertices. -/
abbrev MTag : Type := Bool ⊕ Bool

/-- The arc relation of the source. -/
def arcF {α : Type} (x y : α) : dgOrd.Formula α :=
  Relations.formula₂ (Sum.inl dgArc : dgOrd.Relations 2) (Term.var x) (Term.var y)

/-- The domain of the query: a copy is a diagonal pair, and a pendant vertex
a pair whose second coordinate is at most the parameter. -/
noncomputable def domF : MTag → (dgOrd.sum (paramLang 1)).Formula (Fin 2)
  | .inl _ => LHom.sumInl.onFormula (Term.equal (Term.var 0) (Term.var 1))
  | .inr _ => Formula.atParams (leF (Sum.inl 1) (Sum.inr 0))

/-- The left side: the left copies and the pendant vertices of the right
copies. -/
def leftF : MTag → (dgOrd.sum (paramLang 1)).Formula (Fin 1 × Fin 2)
  | .inl false => ⊤
  | .inr true => ⊤
  | _ => ⊥

/-- The edges, from the left to the right: along the arcs between the copies,
and between a copy and its pendant vertices. -/
noncomputable def edgeF : MTag → MTag → dgOrd.Formula (Fin 2 × Fin 2)
  | .inl false, .inl true => arcF (0, 0) (1, 0)
  | .inl false, .inr false => Term.equal (Term.var (0, 0)) (Term.var (1, 0))
  | .inr true, .inl true => Term.equal (Term.var (0, 0)) (Term.var (1, 0))
  | _, _ => ⊥

/-- **The query at a parameter `p`**: the double cover of the digraph, with
the elements up to `p` as pendant vertices of every copy. -/
noncomputable def query :
    RelFOInterpretation (dgOrd.sum (paramLang 1)) Language.bipGraph MTag 2 where
  relFormula {n} R :=
    match n, R with
    | _, .left => fun t => leftF (t 0)
    | _, .edge => fun t => LHom.sumInl.onFormula (edgeF (t 0) (t 1))
  domFormula := domF

/-! ### What the query defines -/

section Semantics

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] (p : Fin 1 → A)

theorem realize_arcF {α : Type} (x y : α) (v : α → A) :
    (arcF x y).Realize v ↔ DGArc (v x) (v y) :=
  Formula.realize_rel₂.trans (relMap_sumInl _ _)

/-- The pendant vertices of a copy: the elements up to the parameter. -/
abbrev Pend (p : Fin 1 → A) : Type := {z : A // z ≤ p 0}

theorem realize_domF_copy (b : Bool) (w : Fin 2 → A) :
    letI := paramStructure p
    (domF (.inl b)).Realize w ↔ w 0 = w 1 := by
  let := paramStructure p
  change (LHom.sumInl.onFormula _ : (dgOrd.sum (paramLang 1)).Formula _).Realize _ ↔ _
  rw [LHom.realize_onFormula]
  simp

theorem realize_domF_pend (b : Bool) (w : Fin 2 → A) :
    letI := paramStructure p
    (domF (.inr b)).Realize w ↔ w 1 ≤ p 0 :=
  (Formula.realize_atParams p w _).trans (by simp)

/-- **The points of the query**: the copies and their pendant vertices. -/
noncomputable def queryEquiv : (letI := paramStructure p; query.MapRel A) ≃ PendV A (Pend p) := by
  let := paramStructure p
  exact
    { toFun := fun x =>
        match x with
        | ⟨(.inl b, w), _⟩ => .inl (b, w 0)
        | ⟨(.inr b, w), h⟩ => .inr ((b, w 0), ⟨w 1, (realize_domF_pend p b w).mp h⟩)
      invFun := fun y =>
        match y with
        | .inl (b, u) => ⟨(.inl b, fun _ => u), (realize_domF_copy p b _).mpr rfl⟩
        | .inr ((b, u), z) => ⟨(.inr b, ![u, z.val]), (realize_domF_pend p b _).mpr z.property⟩
      left_inv := by
        rintro ⟨⟨t | t, w⟩, h⟩
        · have h' := (realize_domF_copy p t w).mp h
          refine Subtype.ext (Prod.ext rfl (funext fun s => ?_))
          fin_cases s
          · rfl
          · exact h'
        · refine Subtype.ext (Prod.ext rfl (funext fun s => ?_))
          fin_cases s <;> rfl
      right_inv := by
        rintro (⟨b, u⟩ | ⟨⟨b, u⟩, z⟩) <;> rfl }

theorem bgLeft_query (x : (letI := paramStructure p; query.MapRel A)) :
    letI := paramStructure p
    BGLeft x ↔ pendLeft (queryEquiv p x) := by
  let := paramStructure p
  rw [BGLeft, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, h⟩ := x
  rcases t with (_ | _) | (_ | _)
  · change (leftF (.inl false)).Realize _ ↔ (false = false)
    simp [leftF]
  · change (leftF (.inl true)).Realize _ ↔ (true = false)
    simp [leftF]
  · change (leftF (.inr false)).Realize _ ↔ (false = true)
    simp [leftF]
  · change (leftF (.inr true)).Realize _ ↔ (true = true)
    simp [leftF]

theorem bgEdge_query (x y : (letI := paramStructure p; query.MapRel A)) :
    letI := paramStructure p
    BGEdge x y ↔ pendEdge (fun u v : A => DGArc u v) (queryEquiv p x) (queryEquiv p y) := by
  let := paramStructure p
  rw [BGEdge, RelFOInterpretation.relMap_mapRel]
  obtain ⟨⟨t, w⟩, h⟩ := x
  obtain ⟨⟨t', w'⟩, h'⟩ := y
  change (LHom.sumInl.onFormula _ : (dgOrd.sum (paramLang 1)).Formula _).Realize _ ↔ _
  rw [LHom.realize_onFormula]
  rcases t with (_ | _) | (_ | _) <;> rcases t' with (_ | _) | (_ | _) <;>
    first
      | exact Iff.rfl
      | exact realize_arcF _ _ _

omit [Language.digraph.Structure A] in
/-- The number of pendant vertices of a copy is the rank of the parameter
plus one. -/
theorem card_pend [Finite A] : Nat.card (Pend p) = orank (p 0) + 1 := by
  have : {z : A | z ≤ p 0} = insert (p 0) {z : A | z < p 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact le_iff_eq_or_lt
  rw [orank, show Nat.card (Pend p) = Set.ncard {z : A | z ≤ p 0} from
    Nat.card_coe_set_eq {z : A | z ≤ p 0}, this, Set.ncard_insert_of_notMem (by simp)]

/-- **The answer to the query**: a sum over the partial covers of the
digraph. -/
theorem sharpBipMatchings_query [Finite A] :
    letI := paramStructure p
    SharpBipMatchings (query.MapRel A) =
      ∑ᶠ F : {F : A → A → Prop // IsPartialCover (fun u v : A => DGArc u v) F},
        ((orank (p 0) + 2) ^ 2) ^ (Nat.card A - pairCount F.val) := by
  let := paramStructure p
  rw [sharpBipMatchings_apply,
    card_isBipMatching_congr (queryEquiv p) (bgLeft_query p) (bgEdge_query p),
    card_pendMatching, card_pend]

end Semantics

/-! ### The post-processing -/

section Post

open Solve

/-- The vocabulary of the post-processing. -/
abbrev postL : Language.{0, 0} := ansVocab Language.digraph Unit 4 1 2

/-- The arc symbol, in the vocabulary of the post-processing. -/
abbrev postArc : postL.Relations 2 := Sum.inl (Sum.inl dgArc)

/-- The rank of an element, as a term. -/
noncomputable def rkT {γ : Type} (f : Fin 1 → γ) : ATerm postL γ :=
  ATerm.rankT (LHom.id postL) 1 f

/-- The point `(r + 2) ^ 2` of the query at an element of rank `r`. -/
noncomputable def ptT {γ : Type} (f : Fin 1 → γ) : ATerm postL γ :=
  .mul (.add (rkT f) (.const 2)) (.add (rkT f) (.const 2))

/-- The matrix: the point of the row to the power of the rank of the
column. -/
noncomputable def aT : ATerm postL (Fin 1 ⊕ Fin 1) :=
  .prod 1 (ATerm.iteT (ATerm.ltT (rkT Sum.inr) (rkT (Sum.inl ∘ Sum.inr)))
    (ptT (Sum.inl ∘ Sum.inl)) (.const 1))

/-- The right-hand side: the answer, minus the point to the power `n`. -/
noncomputable def yT : ATerm postL (Fin 1) :=
  .sub (oracleAt Language.digraph 4 2 () id) (.prod 1 (ptT Sum.inl))

/-- The weights: `1` at the least element, `0` elsewhere. -/
noncomputable def wT : ATerm postL (Fin 1) :=
  ATerm.zeroT (rkT id)

/-- The number of elements, as a term. -/
noncomputable def nT : ATerm postL Empty := .sum 1 (.const 1)

/-- The lower end `4 n ^ 2` of the interval of the primes. -/
noncomputable def loT : ATerm postL Empty := .mul (.const 4) (.mul nT nT)

/-- The upper end of the interval of the primes, the square of the lower
end. -/
noncomputable def hiT : ATerm postL Empty := .mul loT loT

/-- The count at a one-element structure: `1` if its element has a loop. -/
noncomputable def oneT : ATerm postL Empty :=
  .ind (Formula.iExs (Fin 1)
    (Relations.formula₂ postArc (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))))

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Finite A]
  [(ansLang Unit 4 1 2).Structure A]

theorem eval_rkT {γ : Type} (f : Fin 1 → γ) (v : γ → A) :
    (rkT f).eval v = orank (toLex (v ∘ f)) :=
  ATerm.eval_rankT _ f v

theorem eval_ptT {γ : Type} (f : Fin 1 → γ) (v : γ → A) :
    (ptT f).eval v = (orank (toLex (v ∘ f)) + 2) ^ 2 := by
  simp only [ptT, ATerm.eval, eval_rkT, sq]

omit [Language.digraph.Structure A] [Finite A] [(ansLang Unit 4 1 2).Structure A] in
/-- The rank of a one-element tuple is the rank of its element. -/
theorem orank_fin_one (I : Fin 1 → A) : orank (toLex I) = orank (I 0) := by
  have hlt : ∀ y : Fin 1 → A, toLex y < toLex I ↔ y 0 < I 0 := fun y => by
    constructor
    · rintro ⟨i, -, hi⟩
      rwa [Subsingleton.elim i 0] at hi
    · intro h
      exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
  rw [orank, orank, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun y => ⟨ofLex y.val 0, (hlt (ofLex y.val)).mp y.property⟩
      invFun := fun z => ⟨toLex fun _ => z.val, (hlt fun _ => z.val).mpr z.property⟩
      left_inv := fun y => Subtype.ext (funext fun j => by rw [Subsingleton.elim j 0]; rfl)
      right_inv := fun _ => rfl }

omit [Language.digraph.Structure A] [LinearOrder A] [Finite A]
  [(ansLang Unit 4 1 2).Structure A] in
theorem size_eq : size (s := 1) A = Nat.card A := by
  rw [show size (s := 1) A = Nat.card (Fin 1 → A) from rfl, Nat.card_fun, Nat.card_fin, pow_one]

/-- The product of a constant over the tuples below a given one. -/
theorem eval_aT (I J : Fin 1 → A) :
    aT.eval (Sum.elim I J) = ((orank (toLex I) + 2) ^ 2) ^ orank (toLex J) := by
  classical
  have hb : ∀ q : Fin 1 → A,
      (ATerm.iteT (ATerm.ltT (rkT Sum.inr) (rkT (Sum.inl ∘ Sum.inr)))
        (ptT (Sum.inl ∘ Sum.inl)) (.const 1) : ATerm postL ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)).eval
          (Sum.elim (Sum.elim I J) q) =
        if toLex q < toLex J then (orank (toLex I) + 2) ^ 2 else 1 := fun q => by
    rw [ATerm.eval_iteT _ _ _ _ (P := toLex q < toLex J)]
    · rw [eval_ptT]
      rfl
    · rw [ATerm.eval_ltT, eval_rkT, eval_rkT]
      exact if_congr (orank_strictMono (X := Lex (Fin 1 → A))).lt_iff_lt rfl rfl
  let := Fintype.ofFinite (Fin 1 → A)
  have hcard : (Finset.univ.filter fun q : Fin 1 → A => toLex q < toLex J).card =
      orank (toLex J) := by
    rw [orank, ← Nat.card_coe_set_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (toLex.subtypeEquiv fun q => Iff.rfl)
  change ∏ᶠ q : Fin 1 → A, _ = _
  rw [finprod_congr hb, finprod_eq_prod_of_fintype, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const, hcard]

omit [Language.digraph.Structure A] [(ansLang Unit 4 1 2).Structure A] in
theorem orank_ixOf_symm (i : Fin (size (s := 1) A)) : orank ((ixOf A 1).symm i) = i := by
  rw [← ixOf_val, OrderIso.apply_symm_apply]

/-- **The matrix is a Vandermonde matrix** at the points `(r + 2) ^ 2`. -/
theorem natMat_eq (i j : Fin (size (s := 1) A)) :
    natMat (sysOf aT yT) A i j = (((i : ℕ) + 2) ^ 2) ^ (j : ℕ) := by
  change aT.eval (Sum.elim (ofLex ((ixOf A 1).symm i)) (ofLex ((ixOf A 1).symm j))) = _
  rw [eval_aT]
  exact congrArg₂ (fun a b => ((a + 2) ^ 2) ^ b) (orank_ixOf_symm i) (orank_ixOf_symm j)

/-- The matrix over the integers. -/
theorem natMat_map :
    (natMat (sysOf aT yT) A).map (Nat.cast : ℕ → ℤ) =
      Matrix.vandermonde fun i : Fin (size (s := 1) A) => (((i : ℕ) + 2 : ℤ) ^ 2) := by
  ext i j
  rw [Matrix.map_apply, natMat_eq, Matrix.vandermonde_apply]
  push_cast
  rfl

theorem detZ_ne_zero : GaussJordan.detZ (natMat (sysOf aT yT) A) ≠ 0 := by
  rw [GaussJordan.detZ, natMat_map, Matrix.det_vandermonde_ne_zero_iff]
  intro i j h
  have h' : ((i : ℕ) + 2) ^ 2 = ((j : ℕ) + 2) ^ 2 := by
    simp only at h
    exact_mod_cast h
  exact Fin.ext (by
    have := Nat.pow_left_injective two_ne_zero h'
    omega)

/-- A bound on the determinant: `n ! * x ^ n`, with every entry at most
`x = 2 ^ (2 n²)`. -/
theorem natAbs_detZ_le [Nonempty A] :
    (GaussJordan.detZ (natMat (sysOf aT yT) A)).natAbs ≤
      2 ^ (Nat.card A * Nat.card A + 2 * Nat.card A * Nat.card A * Nat.card A) := by
  set n := Nat.card A with hn
  have hs : size (s := 1) A = n := size_eq
  have hlt : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hent : ∀ i j : Fin (size (s := 1) A),
      |(Matrix.vandermonde fun i : Fin (size (s := 1) A) => (((i : ℕ) + 2 : ℤ) ^ 2)) i j| ≤
        ((2 ^ (2 * n * n) : ℕ) : ℤ) := fun i j => by
    rw [Matrix.vandermonde_apply]
    have hi : (i : ℕ) + 2 ≤ n + 1 := by have := i.isLt; omega
    have hj : (j : ℕ) ≤ n := by have := j.isLt; omega
    have hle : (((i : ℕ) + 2) ^ 2) ^ (j : ℕ) ≤ 2 ^ (2 * n * n) :=
      calc (((i : ℕ) + 2) ^ 2) ^ (j : ℕ) ≤ ((n + 1) ^ 2) ^ n :=
            (Nat.pow_le_pow_left (Nat.pow_le_pow_left hi 2) _).trans
              (Nat.pow_le_pow_right (by positivity) hj)
        _ ≤ ((2 ^ n) ^ 2) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left hlt 2) _
        _ = 2 ^ (2 * n * n) := by rw [← pow_mul, ← pow_mul]; ring_nf
    have : (((i : ℕ) + 2 : ℤ) ^ 2) ^ (j : ℕ) = (((((i : ℕ) + 2) ^ 2) ^ (j : ℕ) : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [this, Nat.abs_cast]
    exact_mod_cast hle
  have hdet := Matrix.det_le (abv := AbsoluteValue.abs) hent
  rw [Fintype.card_fin, AbsoluteValue.abs_apply] at hdet
  have hfact : n.factorial ≤ 2 ^ (n * n) :=
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have hbound : (size (s := 1) A).factorial * (2 ^ (2 * n * n)) ^ size (s := 1) A ≤
      2 ^ (n * n + 2 * n * n * n) := by
    rw [hs, ← pow_mul, pow_add]
    exact Nat.mul_le_mul_right _ hfact
  rw [GaussJordan.detZ, natMat_map]
  have h1 : ((Matrix.vandermonde fun i : Fin (size (s := 1) A) =>
      (((i : ℕ) + 2 : ℤ) ^ 2)).det.natAbs : ℤ) ≤
        (((size (s := 1) A).factorial * (2 ^ (2 * n * n)) ^ size (s := 1) A : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    refine hdet.trans (le_of_eq ?_)
    push_cast
    rw [nsmul_eq_mul]
  exact (Int.ofNat_le.mp h1).trans hbound

end Post

/-! ### The counts -/

section Counts

open Solve

variable {A : Type} [Language.digraph.Structure A] [LinearOrder A] [Finite A]

omit [Language.digraph.Structure A] [LinearOrder A] in
/-- There are `2 ^ (n²)` binary relations. -/
theorem card_relations : Nat.card (A → A → Prop) = 2 ^ (Nat.card A * Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fun, Nat.card_congr Equiv.propEquivBool, Nat.card_eq_fintype_card,
    Fintype.card_bool, ← pow_mul]

/-- The answers have fewer than `4 n²` binary digits. -/
theorem sharpBipMatchings_query_lt [Nonempty A] (p : Fin 1 → A) :
    letI := paramStructure p
    SharpBipMatchings (query.MapRel A) < 2 ^ (4 * Nat.card A ^ 2) := by
  classical
  let := paramStructure p
  rw [sharpBipMatchings_query]
  set n := Nat.card A with hn
  have hpos : 0 < n := Nat.card_pos
  have hr : orank (p 0) + 2 ≤ 2 ^ n := by
    have := orank_lt_card' (p 0)
    have := Nat.lt_two_pow_self (n := n)
    omega
  have hb : (orank (p 0) + 2) ^ 2 ≤ 2 ^ (2 * n) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hr 2
  let := Fintype.ofFinite {F : A → A → Prop // IsPartialCover (fun u v : A => DGArc u v) F}
  have hcard : Fintype.card {F : A → A → Prop // IsPartialCover (fun u v : A => DGArc u v) F} ≤
      2 ^ (n * n) := by
    rw [← Nat.card_eq_fintype_card, ← card_relations]
    exact Finite.card_subtype_le _
  rw [finsum_eq_sum_of_fintype]
  calc ∑ F : {F : A → A → Prop // IsPartialCover (fun u v : A => DGArc u v) F},
        ((orank (p 0) + 2) ^ 2) ^ (n - pairCount F.val)
      ≤ ∑ _F : {F : A → A → Prop // IsPartialCover (fun u v : A => DGArc u v) F},
          ((orank (p 0) + 2) ^ 2) ^ n :=
        Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
    _ = Fintype.card {F : A → A → Prop // IsPartialCover (fun u v : A => DGArc u v) F} *
          ((orank (p 0) + 2) ^ 2) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 2 ^ (n * n) * (2 ^ (2 * n)) ^ n := Nat.mul_le_mul hcard (Nat.pow_le_pow_left hb n)
    _ = 2 ^ (3 * n ^ 2) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ < 2 ^ (4 * n ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

omit [LinearOrder A] in
/-- The number of cycle covers is the number of partial covers with `n`
pairs. -/
theorem sharpCycleCover_eq_card :
    SharpCycleCover A = Nat.card {F : {F : A → A → Prop //
      IsPartialCover (fun u v : A => DGArc u v) F} // pairCount F.val + 0 = Nat.card A} :=
  Nat.card_congr
    { toFun := fun F => ⟨⟨F.val, ((isCycleCover_iff _ _).mp F.property).1⟩,
        by rw [add_zero]; exact ((isCycleCover_iff _ _).mp F.property).2⟩
      invFun := fun F =>
        ⟨F.val.val, (isCycleCover_iff _ _).mpr ⟨F.val.property, (add_zero _).symm.trans F.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [LinearOrder A] in
/-- There are at most `2 ^ (n²)` cycle covers. -/
theorem sharpCycleCover_lt : SharpCycleCover A < 2 ^ (Nat.card A * Nat.card A + 1) :=
  calc SharpCycleCover A ≤ Nat.card (A → A → Prop) := Finite.card_subtype_le _
    _ = 2 ^ (Nat.card A * Nat.card A) := card_relations
    _ < 2 ^ (Nat.card A * Nat.card A + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

omit [Finite A] in
/-- **At a one-element structure**, there is one cycle cover if the element
has a loop, and none otherwise. -/
theorem sharpCycleCover_of_subsingleton [Subsingleton A] [Nonempty A]
    [(ansLang Unit 4 1 2).Structure A] : SharpCycleCover A = oneT.value A := by
  classical
  have hreal : ∀ q : Fin 1 → A,
      (Relations.formula₂ postArc (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)) :
        postL.Formula (Empty ⊕ Fin 1)).Realize (Sum.elim (default : Empty → A) q) ↔
      DGArc (q 0) (q 0) := fun q =>
    Formula.realize_rel₂.trans ((relMap_sumInl _ _).trans (relMap_sumInl _ _))
  have hval : oneT.value A = if ∃ x : A, DGArc x x then 1 else 0 := by
    simp only [oneT, ATerm.value, ATerm.eval, Formula.realize_iExs, hreal]
    exact if_congr ⟨fun ⟨q, h⟩ => ⟨q 0, h⟩, fun ⟨x, h⟩ => ⟨fun _ => x, h⟩⟩ rfl rfl
  rw [hval]
  change Nat.card {F : A → A → Prop // IsCycleCover (fun x y : A => DGArc x y) F} = _
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨fun _ _ => True, fun a => ⟨a, trivial, fun _ _ => Subsingleton.elim _ _⟩,
      fun b => ⟨b, trivial, fun _ _ => Subsingleton.elim _ _⟩,
      fun a b _ => by rwa [Subsingleton.elim a x, Subsingleton.elim b x]⟩, fun F => ?_⟩
    refine Subtype.ext (funext fun a => funext fun b => propext ⟨fun _ => trivial, fun _ => ?_⟩)
    obtain ⟨y, hy, -⟩ := F.property.1 a
    rwa [Subsingleton.elim y b] at hy
  · rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun F => ?_⟩
    let a := Classical.arbitrary A
    obtain ⟨y, hy, -⟩ := F.property.1 a
    have := F.property.2.2 a y hy
    rw [Subsingleton.elim y a] at this
    exact h ⟨a, this⟩

end Counts

end PendMatch

open PendMatch Solve in
/-- **Counting cycle covers reduces to counting matchings**, by a truth-table
reduction: one query for each element, the double cover with pendant
vertices, and the solution of a Vandermonde system. -/
theorem sharpCycleCover_truthTable_sharpBipMatchings : SharpCycleCover ≤ᵗᵗ SharpBipMatchings := by
  classical
  refine (TruthTableStep.nonempty_of_solve (ι := Unit) (k := 1) (c := 4) (m := 2)
    (Tag := fun _ => MTag) (dim := fun _ => 2) (fun _ => query)
    (fun A _ _ _ _ _ p => ?_) (s := 1) (ℓ := 9) aT yT wT loT hiT oneT
    (fun A _ _ _ _ hA => ?_) (fun A _ _ _ _ hA => ?_)).some.truthTableReducible
  · let := paramStructure p
    exact ⟨.inl false, fun _ => Classical.arbitrary A, (realize_domF_copy p false _).mpr rfl⟩
  · let := ansStructure 4 2 fun _ : Unit => oracleAnswer SharpBipMatchings query A
    exact sharpCycleCover_of_subsingleton
  · let := ansStructure 4 2 fun _ : Unit => oracleAnswer SharpBipMatchings query A
    set n := Nat.card A with hn
    have hn2 : 2 ≤ n := by
      have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
      exact Finite.one_lt_card_iff_nontrivial.mpr this
    set Xf : ℕ → ℕ := fun e => Nat.card {F : {F : A → A → Prop //
      IsPartialCover (fun u v : A => DGArc u v) F} // pairCount F.val + e = n} with hXf
    have hnT : nT.eval (default : Empty → A) = n := by
      rw [nT, ATerm.eval_cardPow, pow_one]
    have hlo : loT.eval (default : Empty → A) = 4 * (n * n) := by
      simp only [loT, ATerm.eval, hnT]
    have h1 : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
    have h2 : 2 * (n * n) ≤ n * n * n := by nlinarith
    have h3 : 2 * (n * n * n) ≤ n * n * n * n := by nlinarith
    refine ⟨4 * (n * n), n * n + 1, n * n + 2 * n * n * n, fun j => Xf j, hlo, ?_, ?_, ?_, ?_,
      detZ_ne_zero, natAbs_detZ_le, fun I => ?_, ?_, sharpCycleCover_lt⟩
    · change (ATerm.mul loT loT).eval (default : Empty → A) = _
      rw [ATerm.eval, hlo, sq]
    · nlinarith
    · have h5 : 32 ≤ n ^ 5 := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ n ^ 5 := Nat.pow_le_pow_left hn2 5
      have h4 : 0 < n ^ 4 := by positivity
      calc (4 * (n * n)) ^ 2 = 16 * n ^ 4 := by ring
        _ < 32 * n ^ 4 := by omega
        _ ≤ n ^ 5 * n ^ 4 := Nat.mul_le_mul_right _ h5
        _ = n ^ 9 := by ring
    · nlinarith
    · -- the right-hand side
      have hans := eval_oracleAt (L := Language.digraph) (c := 4) (m := 2)
        (fun _ : Unit => oracleAnswer SharpBipMatchings query A) () id I
        (sharpBipMatchings_query_lt (I ∘ id))
      set b := (orank (toLex I) + 2) ^ 2 with hb
      have hpow : (ATerm.prod 1 (ptT Sum.inl) : ATerm postL (Fin 1)).eval I = b ^ n := by
        let := Fintype.ofFinite (Fin 1 → A)
        simp only [ATerm.eval, eval_ptT, Sum.elim_comp_inl]
        rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ,
          ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin, pow_one]
      have hsum : oracleAnswer SharpBipMatchings query A I =
          b ^ n + ∑ e ∈ Finset.range n, b ^ e * Xf e := by
        change SharpBipMatchings _ = _
        rw [sharpBipMatchings_query, ← orank_fin_one, sum_pow_pairCount]
      change (oracleAt Language.digraph 4 2 () id).eval I - (ATerm.prod 1 (ptT Sum.inl)).eval I = _
      rw [hans, hpow]
      change oracleAnswer SharpBipMatchings query A I - _ = _
      rw [hsum, Nat.add_sub_cancel_left]
      simp only [Matrix.mulVec, dotProduct, natMat_eq, ixOf_val]
      rw [Fin.sum_univ_eq_sum_range (fun e => b ^ e * Xf e), size_eq]
    · -- the weighted sum
      have hpos : 0 < Nat.card (Lex (Fin 1 → A)) := Nat.card_pos
      obtain ⟨x₀, hx₀⟩ := exists_orank_eq' (X := Lex (Fin 1 → A)) hpos
      have hw : ∀ I : Fin 1 → A, wT.eval I = if orank (toLex I) = 0 then 1 else 0 := fun I => by
        rw [wT, ATerm.eval_zeroT, eval_rkT]
        rfl
      rw [finsum_eq_single _ (ofLex x₀) fun I hI => ?_]
      · rw [hw, toLex_ofLex, hx₀]
        simp only [↓reduceIte, one_mul]
        change _ = Xf (ixOf A 1 x₀ : ℕ)
        rw [ixOf_val, hx₀]
        exact sharpCycleCover_eq_card
      · rw [hw]
        split_ifs with h
        · exact absurd (congrArg ofLex ((orank_strictMono (X := Lex (Fin 1 → A))).injective
            (h.trans hx₀.symm))) hI
        · rw [zero_mul]

end DescriptiveComplexity
