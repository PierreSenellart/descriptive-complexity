/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Turing
public import DescriptiveComplexity.Counting.Reduction
public import DescriptiveComplexity.Counting.PostArith
public import DescriptiveComplexity.Counting.Digits.ArithFP
import DescriptiveComplexity.FixedPointReduction
import Mathlib.SetTheory.Cardinal.NatCard
import all DescriptiveComplexity.Counting.Digits.NormalForm
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.OrderWalk

/-!
# A one-call reduction is a Turing reduction

`DescriptiveComplexity.OneCallReduction.turingReducible`: a one-call reduction
(`DescriptiveComplexity.OneCallReduction`) whose oracle answers have
polynomially many binary digits is a Turing reduction in the sense of
`DescriptiveComplexity.TuringReducible`, with a single query. So the problems
proved hard for `#P` with one call are hard for `FP^#P`.

The bound on the answers is a hypothesis because a round of queries reads an
answer on a fixed number of digits, `c * |A| ^ m`, whereas a counting problem
is any function. It holds as soon as the target has polynomially many digits
(`DescriptiveComplexity.CountingProblem.PolyDigits`), as every problem of `#P`
does (`DescriptiveComplexity.SharpPDefinable.polyDigits`). Hence:

* the one-call closure of `#P` is included in `FP^#P`
  (`DescriptiveComplexity.CountingClass.fpSharpP_mem_of_oneCallMem`);
* post-processing keeps the number of digits polynomial
  (`DescriptiveComplexity.OneCallReduction.polyDigits`), so **a problem
  one-call complete for `#P` is Turing complete for `FP^#P`**
  (`DescriptiveComplexity.CountingClass.OneCallComplete.turingComplete_fpSharpP`),
  which covers the problems of the catalog proved complete with one call.

## The construction

The query is the interpretation of the reduction, with no parameter. The
post-processing term of the reduction is an arithmetic term
(`DescriptiveComplexity.PostTerm.toATerm`), in which the answer of the oracle
is read off the answer relations: the sum, over the groups of digits, of the
number written in the group times the weight of the group
(`DescriptiveComplexity.oracleT`). An arithmetic term is the value of a
definition in QFO(LFP) (`DescriptiveComplexity.ATerm.exists_qlfpDef`), which is
the post-processing of the step.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

/-! ### Reading the answer of the oracle -/

section Read

variable (L : Language.{0, 0}) (c m : ℕ)

/-- The ordered vocabulary expanded with the answers to one query without
parameter. -/
abbrev ansVocab : Language.{0, 0} :=
  (L.sum (ansLang Unit c 0 m)).sum Language.order

variable {L c m}

/-- The relation holding the digits of a group. -/
abbrev ansSym (τ : Fin c) : (ansVocab L c m).Relations (0 + m) :=
  Sum.inl (Sum.inr (AnsRel.ans () τ))

/-- “The digit at a position of a group is `1`.” -/
def ansAt (τ : Fin c) : (ansVocab L c m).Formula (Empty ⊕ Fin m) :=
  Relations.formula (ansSym τ) fun j : Fin (0 + m) =>
    Term.var (Sum.inr (Fin.cast (Nat.zero_add m) j))

/-- A number is the sum of its digits in base `B`, weighted. -/
private theorem sum_digits (B V c : ℕ) :
    ((List.range c).map fun τ => B ^ τ * ((V / B ^ τ) % B)).sum = V % B ^ c := by
  induction c with
  | zero => simp [Nat.mod_one]
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.mod_pow_succ]
    simp

section Groups

variable {K N : Language.{0, 0}} (ι : K.sum Language.order →ᴸ N) {γ : Type} (c m : ℕ)

/-- **The number whose digits are held by `c` groups of formulas**, each
about the `m`-tuples: the sum over the groups of the number written in the
group, times the weight of the group, which is a power of the number
`2 ^ (|A| ^ m)` of values of a group. -/
noncomputable def groupsT (φ : Fin c → N.Formula (γ ⊕ Fin m)) : ATerm N γ :=
  ATerm.listSum ((List.range c).map fun τ =>
    .mul (ATerm.listProd (List.replicate τ (.prod m (.const 2))))
      (if h : τ < c then .ofQTerm (readT ι (φ ⟨τ, h⟩)) else .const 0))

variable {c m}

theorem eval_groupsT {A : Type} [K.Structure A] [LinearOrder A] [N.Structure A]
    [ι.IsExpansionOn A] [Finite A] (φ : Fin c → N.Formula (γ ⊕ Fin m)) (g : γ → A) {V : ℕ}
    (hφ : ∀ (τ : Fin c) (p : Fin m → A), (φ τ).Realize (Sum.elim g p) ↔
      bitsOf V (toLex (τ, toLex p) : Fin c ×ₗ Lex (Fin m → A)))
    (hV : V < 2 ^ (c * Nat.card A ^ m)) : (groupsT ι c m φ).eval g = V := by
  classical
  set Nc := Nat.card (Lex (Fin m → A)) with hNc
  have hcard : Nc = Nat.card A ^ m := by
    rw [hNc, show Nat.card (Lex (Fin m → A)) = Nat.card (Fin m → A) from rfl, Nat.card_fun,
      Nat.card_fin]
  have hat : ∀ (τ : Fin c) (p : Fin m → A), (φ τ).Realize (Sum.elim g p) ↔
      tupBits ((V / (2 ^ Nc) ^ (τ : ℕ)) % 2 ^ Nc) p := by
    intro τ p
    refine (hφ τ p).trans ((bitsOf_pos V τ p).trans ?_)
    have hr : orank (toLex p) < Nc := orank_lt_card _
    simp only [tupBits, bitsOf, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← pow_mul, hr,
      decide_true, Bool.true_and, mul_comm Nc]
    exact iff_of_eq (congrArg (fun i => V.testBit i = true) (Nat.add_comm _ _))
  have hpow : (∏ᶠ _ : Fin m → A, 2) = 2 ^ Nc := by
    let := Fintype.ofFinite (Fin m → A)
    rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ, hNc,
      show Nat.card (Lex (Fin m → A)) = Nat.card (Fin m → A) from rfl, Nat.card_eq_fintype_card]
  have hmap : ((List.range c).map ((fun t : ATerm N γ => t.eval g) ∘ fun τ =>
        .mul (ATerm.listProd (List.replicate τ (.prod m (.const 2))))
          (if h : τ < c then .ofQTerm (readT ι (φ ⟨τ, h⟩)) else .const 0))) =
      (List.range c).map fun τ => (2 ^ Nc) ^ τ * ((V / (2 ^ Nc) ^ τ) % 2 ^ Nc) := by
    refine List.map_congr_left fun τ hτ => ?_
    have h := List.mem_range.mp hτ
    simp only [Function.comp, ATerm.eval, ATerm.eval_listProd, List.map_replicate,
      List.prod_replicate, hpow, h, ↓reduceDIte, ATerm.eval_ofQTerm]
    rw [eval_readT (K := K) ι (φ ⟨τ, h⟩) g (hat ⟨τ, h⟩) (Nat.mod_lt _ (by positivity))]
  rw [groupsT, ATerm.eval_listSum, List.map_map, hmap, sum_digits, ← pow_mul]
  refine Nat.mod_eq_of_lt ?_
  rw [hcard, mul_comm]
  exact hV

end Groups

variable (L c m) in
/-- **The answer of the oracle**, read off its digits
(`DescriptiveComplexity.groupsT`). -/
noncomputable def oracleT : ATerm (ansVocab L c m) Empty :=
  groupsT (K := L.sum (ansLang Unit c 0 m)) (LHom.id _) c m ansAt

theorem eval_oracleT {A : Type} [L.Structure A] [LinearOrder A] [Finite A]
    (ans : Unit → (Fin 0 → A) → ℕ) {V : ℕ} (hans : ∀ p, ans () p = V)
    (hV : V < 2 ^ (c * Nat.card A ^ m)) (v : Empty → A) :
    letI := ansStructure c m ans
    (oracleT L c m).eval v = V := by
  let := ansStructure c m ans
  refine eval_groupsT (K := L.sum (ansLang Unit c 0 m)) (LHom.id _) ansAt v (fun τ p => ?_) hV
  have hp : (fun k : Fin m => p (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 k))) = p :=
    funext fun k => congrArg p (Fin.ext (Nat.zero_add _))
  refine Formula.realize_rel.trans ?_
  change (ans () _).testBit (orank (toLex (τ, toLex fun k : Fin m =>
    p (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 k))) : Fin c ×ₗ Lex (Fin m → A))) = true ↔ _
  rw [hans, hp]
  exact Iff.rfl

end Read

/-! ### The step -/

variable {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational] {C : CountingProblem L}
  {D : CountingProblem L'}

/-- **A one-call reduction whose answers have polynomially many digits is a
round of queries**, with one query and no parameter. -/
theorem OneCallReduction.nonempty_turingStep (f : C ≤ᶜ[≤] D) (c m : ℕ)
    (hb : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      D (f.toRelInterpretation.MapRel A) < 2 ^ (c * Nat.card A ^ m)) :
    Nonempty (TuringStep C D) := by
  classical
  obtain ⟨d, hd⟩ := (f.post.toATerm (N := ansVocab L c m)
    (LHom.sumMap LHom.sumInl (LHom.id Language.order)) (oracleT L c m)).exists_qlfpDef
  have := f.tagFinite
  have hans : ∀ (A : Type) [L.Structure A] [LinearOrder A] (p : Fin 0 → A),
      oracleAnswer D (f.toRelInterpretation.liftSource
        (LHom.sumInl : L.sum Language.order →ᴸ (L.sum Language.order).sum (paramLang 0))) A p =
        D (f.toRelInterpretation.MapRel A) := fun A _ _ p => by
    let := paramStructure p
    exact D.iso_invariant
      (RelFOInterpretation.liftSourceLEquiv LHom.sumInl f.toRelInterpretation inferInstance)
  refine ⟨{
    ι := Unit
    k := 0
    c := c
    m := m
    Tag := fun _ => f.Tag
    dim := fun _ => f.dim
    query := fun _ => f.toRelInterpretation.liftSource LHom.sumInl
    dom_nonempty := ?_
    post := d
    correct := ?_ }⟩
  · intro A _ _ _ _ i p
    obtain ⟨t, w, h⟩ := f.dom_nonempty A
    let := paramStructure p
    exact ⟨t, w, (LHom.realize_onFormula _ _).mpr h⟩
  · intro A _ _ _ _
    let := ansStructure c m fun _ : Unit => oracleAnswer D
      (f.toRelInterpretation.liftSource
        (LHom.sumInl : L.sum Language.order →ᴸ (L.sum Language.order).sum (paramLang 0))) A
    change C A = d.value A
    rw [hd A, ATerm.value, PostTerm.eval_toATerm,
      eval_oracleT _ (fun p => hans A p) (hb A), ← f.correct A]

/-- **A one-call reduction whose answers have polynomially many digits is a
Turing reduction.** -/
theorem OneCallReduction.turingReducible (f : C ≤ᶜ[≤] D) (c m : ℕ)
    (hb : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      D (f.toRelInterpretation.MapRel A) < 2 ^ (c * Nat.card A ^ m)) : C ≤ᵀ D :=
  (f.nonempty_turingStep c m hb).some.turingReducible

/-! ### Problems with polynomially many digits -/

/-- A counting problem has **polynomially many digits** when its value is
below `2 ^ (c * n ^ m)` on the structures with `n` elements, for some `c` and
`m`. -/
def CountingProblem.PolyDigits (D : CountingProblem L) : Prop :=
  ∃ c m : ℕ, ∀ (A : Type) [L.Structure A] [Finite A] [Nonempty A],
    D A < 2 ^ (c * Nat.card A ^ m)

/-- **A problem of `#P` has polynomially many digits**: it counts assignments
of a block, of which there are `2` to the number of tuples the relation
variables range over. -/
theorem SharpPDefinable.polyDigits (h : SharpPDefinable D) : D.PolyDigits := by
  classical
  obtain ⟨B, φ, hφ⟩ := h
  let := Fintype.ofFinite B.ι
  refine ⟨Fintype.card B.ι + 1, blockArityBound B, fun A _ _ _ => ?_⟩
  let : LinearOrder A := finiteLinearOrder A
  rw [hφ A]
  have h1 : witnessCount B φ A ≤ Nat.card (B.Assignment A) := Finite.card_subtype_le _
  have h2 : Nat.card (B.Assignment A) ≤
      2 ^ (Fintype.card B.ι * Nat.card A ^ blockArityBound B) := by
    rw [show Nat.card (B.Assignment A) =
      Nat.card (∀ i : B.ι, (Fin (B.arity i) → A) → Prop) from rfl, Nat.card_pi]
    calc ∏ i : B.ι, Nat.card ((Fin (B.arity i) → A) → Prop)
        = ∏ i : B.ι, 2 ^ (Nat.card A ^ B.arity i) :=
          Finset.prod_congr rfl fun i _ => by
            rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Prop),
              Fintype.card_prop]
      _ ≤ ∏ _i : B.ι, 2 ^ (Nat.card A ^ blockArityBound B) :=
          Finset.prod_le_prod fun i _ => Nat.pow_le_pow_right (by norm_num)
            (Nat.pow_le_pow_right Nat.card_pos (arity_le_blockArityBound B i))
      _ = 2 ^ (Fintype.card B.ι * Nat.card A ^ blockArityBound B) := by
          rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine lt_of_le_of_lt (h1.trans h2) (Nat.pow_lt_pow_right (by norm_num) ?_)
  have hpos : 0 < Nat.card A ^ blockArityBound B := Nat.pow_pos Nat.card_pos
  rw [Nat.succ_mul]
  omega

/-- **A one-call reduction to a problem with polynomially many digits is a
Turing reduction.** -/
theorem OneCallReduction.turingReducible_of_polyDigits (f : C ≤ᶜ[≤] D) (hD : D.PolyDigits) :
    C ≤ᵀ D := by
  obtain ⟨c, m, h⟩ := hD
  have := f.tagFinite
  refine f.turingReducible (c * Nat.card f.Tag ^ m) (f.dim * m) fun A _ _ _ _ => ?_
  have := f.toRelInterpretation.mapRel_finite A
  have := f.mapRel_nonempty A
  refine lt_of_lt_of_le (h (f.toRelInterpretation.MapRel A))
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have hcard : Nat.card (f.toRelInterpretation.MapRel A) ≤
      Nat.card f.Tag * Nat.card A ^ f.dim := by
    calc Nat.card (f.toRelInterpretation.MapRel A)
        ≤ Nat.card (f.Tag × (Fin f.dim → A)) := Finite.card_subtype_le _
      _ = Nat.card f.Tag * Nat.card A ^ f.dim := by
          rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  calc c * Nat.card (f.toRelInterpretation.MapRel A) ^ m
      ≤ c * (Nat.card f.Tag * Nat.card A ^ f.dim) ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard m)
    _ = c * Nat.card f.Tag ^ m * Nat.card A ^ (f.dim * m) := by
        rw [mul_pow, ← pow_mul, mul_assoc]

/-! ### Post-processing keeps polynomially many digits -/

omit [L.IsRelational] in
/-- A polynomial term is bounded by a polynomial in the size of the
structure. -/
theorem PolyTerm.exists_le (p : PolyTerm L) :
    ∃ a b : ℕ, ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      p.eval A ≤ a * Nat.card A ^ b := by
  induction p with
  | num k => exact ⟨k, 0, fun A _ _ _ _ => by simp [PolyTerm.eval]⟩
  | @card Tag _ dim J =>
    refine ⟨Nat.card Tag, dim, fun A _ _ _ _ => ?_⟩
    calc Nat.card (J.MapRel A) ≤ Nat.card (Tag × (Fin dim → A)) := Finite.card_subtype_le _
      _ = Nat.card Tag * Nat.card A ^ dim := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  | add p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨a', b', hq⟩ := hq
    refine ⟨a + a', max b b', fun A _ _ _ _ => ?_⟩
    have h1 := Nat.pow_le_pow_right (Nat.card_pos (α := A)) (le_max_left b b')
    have h2 := Nat.pow_le_pow_right (Nat.card_pos (α := A)) (le_max_right b b')
    calc p.eval A + q.eval A ≤ a * Nat.card A ^ b + a' * Nat.card A ^ b' :=
          Nat.add_le_add (hp A) (hq A)
      _ ≤ a * Nat.card A ^ max b b' + a' * Nat.card A ^ max b b' :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = (a + a') * Nat.card A ^ max b b' := (Nat.add_mul _ _ _).symm
  | mul p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨a', b', hq⟩ := hq
    refine ⟨a * a', b + b', fun A _ _ _ _ => ?_⟩
    calc p.eval A * q.eval A ≤ (a * Nat.card A ^ b) * (a' * Nat.card A ^ b') :=
          Nat.mul_le_mul (hp A) (hq A)
      _ = a * a' * Nat.card A ^ (b + b') := by rw [pow_add]; ring

omit [L.IsRelational] in
/-- **A post-processing term keeps the number of digits polynomial**: applied
to an answer below `2 ^ (c * n ^ m)`, its value is at most `2 ^ (a * n ^ b)`. -/
theorem PostTerm.exists_le (s : PostTerm L) (c m : ℕ) :
    ∃ a b : ℕ, ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (x : ℕ),
      x ≤ 2 ^ (c * Nat.card A ^ m) → s.eval A x ≤ 2 ^ (a * Nat.card A ^ b) := by
  have two : ∀ {a b a' b' : ℕ} (A : Type) [Finite A] [Nonempty A],
      a * Nat.card A ^ b ≤ (a + a') * Nat.card A ^ max b b' ∧
        a' * Nat.card A ^ b' ≤ (a + a') * Nat.card A ^ max b b' := fun {a b a' b'} A _ _ =>
    ⟨Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_right Nat.card_pos (le_max_left b b')),
      Nat.mul_le_mul (Nat.le_add_left _ _)
        (Nat.pow_le_pow_right Nat.card_pos (le_max_right b b'))⟩
  induction s with
  | oracle => exact ⟨c, m, fun A _ _ _ _ x hx => hx⟩
  | poly p =>
    obtain ⟨a, b, hp⟩ := p.exists_le
    exact ⟨a, b, fun A _ _ _ _ x _ => (hp A).trans Nat.lt_two_pow_self.le⟩
  | pow2 p =>
    obtain ⟨a, b, hp⟩ := p.exists_le
    exact ⟨a, b, fun A _ _ _ _ x _ => Nat.pow_le_pow_right (by norm_num) (hp A)⟩
  | add s t hs ht =>
    obtain ⟨a, b, hs⟩ := hs
    obtain ⟨a', b', ht⟩ := ht
    refine ⟨a + a' + 1, max b b', fun A _ _ _ _ x hx => ?_⟩
    obtain ⟨h1, h2⟩ := two (a := a) (b := b) (a' := a') (b' := b') A
    have hpos : 0 < Nat.card A ^ max b b' := Nat.pow_pos Nat.card_pos
    calc s.eval A x + t.eval A x
        ≤ 2 ^ ((a + a') * Nat.card A ^ max b b') + 2 ^ ((a + a') * Nat.card A ^ max b b') :=
          Nat.add_le_add ((hs A x hx).trans (Nat.pow_le_pow_right (by norm_num) h1))
            ((ht A x hx).trans (Nat.pow_le_pow_right (by norm_num) h2))
      _ = 2 ^ ((a + a') * Nat.card A ^ max b b' + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ ((a + a' + 1) * Nat.card A ^ max b b') :=
          Nat.pow_le_pow_right (by norm_num) (by rw [Nat.succ_mul]; omega)
  | mul s t hs ht =>
    obtain ⟨a, b, hs⟩ := hs
    obtain ⟨a', b', ht⟩ := ht
    refine ⟨a + a' + (a + a'), max b b', fun A _ _ _ _ x hx => ?_⟩
    obtain ⟨h1, h2⟩ := two (a := a) (b := b) (a' := a') (b' := b') A
    calc s.eval A x * t.eval A x
        ≤ 2 ^ ((a + a') * Nat.card A ^ max b b') * 2 ^ ((a + a') * Nat.card A ^ max b b') :=
          Nat.mul_le_mul ((hs A x hx).trans (Nat.pow_le_pow_right (by norm_num) h1))
            ((ht A x hx).trans (Nat.pow_le_pow_right (by norm_num) h2))
      _ = 2 ^ ((a + a' + (a + a')) * Nat.card A ^ max b b') := by rw [← pow_add, ← Nat.add_mul]
  | sub s t hs _ =>
    obtain ⟨a, b, hs⟩ := hs
    exact ⟨a, b, fun A _ _ _ _ x hx => (Nat.sub_le _ _).trans (hs A x hx)⟩
  | div s t hs _ =>
    obtain ⟨a, b, hs⟩ := hs
    exact ⟨a, b, fun A _ _ _ _ x hx => (Nat.div_le_self _ _).trans (hs A x hx)⟩
  | mod s t hs _ =>
    obtain ⟨a, b, hs⟩ := hs
    exact ⟨a, b, fun A _ _ _ _ x hx => (Nat.mod_le _ _).trans (hs A x hx)⟩

/-- **A problem that reduces with one call to a problem with polynomially many
digits has polynomially many digits.** -/
theorem OneCallReduction.polyDigits (f : C ≤ᶜ[≤] D) (hD : D.PolyDigits) : C.PolyDigits := by
  obtain ⟨c, m, h⟩ := hD
  have := f.tagFinite
  obtain ⟨a, b, hs⟩ := f.post.exists_le (c * Nat.card f.Tag ^ m) (f.dim * m)
  refine ⟨a + 1, b, fun A _ _ _ => ?_⟩
  let : LinearOrder A := finiteLinearOrder A
  have := f.toRelInterpretation.mapRel_finite A
  have := f.mapRel_nonempty A
  have hcard : Nat.card (f.toRelInterpretation.MapRel A) ≤
      Nat.card f.Tag * Nat.card A ^ f.dim := by
    calc Nat.card (f.toRelInterpretation.MapRel A)
        ≤ Nat.card (f.Tag × (Fin f.dim → A)) := Finite.card_subtype_le _
      _ = Nat.card f.Tag * Nat.card A ^ f.dim := by
          rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  have hx : D (f.toRelInterpretation.MapRel A) ≤
      2 ^ (c * Nat.card f.Tag ^ m * Nat.card A ^ (f.dim * m)) := by
    refine (h (f.toRelInterpretation.MapRel A)).le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    calc c * Nat.card (f.toRelInterpretation.MapRel A) ^ m
        ≤ c * (Nat.card f.Tag * Nat.card A ^ f.dim) ^ m :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard m)
      _ = c * Nat.card f.Tag ^ m * Nat.card A ^ (f.dim * m) := by
          rw [mul_pow, ← pow_mul, mul_assoc]
  rw [f.correct A]
  refine lt_of_le_of_lt (hs A _ hx) (Nat.pow_lt_pow_right (by norm_num) ?_)
  have hpos : 0 < Nat.card A ^ b := Nat.pow_pos Nat.card_pos
  rw [Nat.succ_mul]
  omega

namespace CountingClass

variable {K : CountingClass}

/-- **A problem one-call hard for a class, with polynomially many digits, is
Turing hard for it.** -/
theorem TuringHard.of_oneCallHard (h : K.OneCallHard C) (hC : C.PolyDigits) :
    K.TuringHard C :=
  fun D hD => (h D hD).some.turingReducible_of_polyDigits hC

/-- **The one-call closure of `#P` is included in `FP^#P`.** -/
theorem fpSharpP_mem_of_oneCallMem (h : SharpP.OneCallMem C) : C ∈ FPSharpP := by
  obtain ⟨L'', _, E, hE, ⟨f⟩⟩ := h
  exact ⟨L'', inferInstance, E, hE,
    f.turingReducible_of_polyDigits (SharpPDefinable.polyDigits hE)⟩

/-- **A problem one-call complete for `#P`, with polynomially many digits, is
Turing complete for `FP^#P`.** -/
theorem turingComplete_fpSharpP_of_oneCallComplete (h : SharpP.OneCallComplete C)
    (hC : C.PolyDigits) : FPSharpP.TuringComplete C :=
  ⟨.of_mem (fpSharpP_mem_of_oneCallMem h.1),
    (turingHard_fpSharpP_iff C).mpr (TuringHard.of_oneCallHard h.2 hC)⟩

/-- **A problem of `#P` that is one-call hard for it is Turing complete for
`FP^#P`.** -/
theorem turingComplete_fpSharpP_of_mem_of_oneCallHard (hC : C ∈ SharpP)
    (h : SharpP.OneCallHard C) : FPSharpP.TuringComplete C :=
  ⟨.of_mem (sharpP_subset_fpSharpP hC),
    (turingHard_fpSharpP_iff C).mpr (TuringHard.of_oneCallHard h (SharpPDefinable.polyDigits hC))⟩

/-- **A problem one-call complete for `#P` is Turing complete for `FP^#P`.** -/
theorem OneCallComplete.turingComplete_fpSharpP (h : SharpP.OneCallComplete C) :
    FPSharpP.TuringComplete C := by
  obtain ⟨L'', _, E, hE, ⟨f⟩⟩ := h.1
  exact turingComplete_fpSharpP_of_oneCallComplete h
    (f.polyDigits (SharpPDefinable.polyDigits hE))

end CountingClass

end DescriptiveComplexity
