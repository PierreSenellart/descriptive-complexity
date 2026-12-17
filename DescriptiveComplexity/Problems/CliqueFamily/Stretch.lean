/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.CliqueFamily.Pendant
public import Mathlib.Tactic.NormNum.Core
public import DescriptiveComplexity.Numbers.DigitExtract

/-!
# Stretched edges: the independent sets of a graph, read off a bipartite one

The combinatorial core of the reduction from counting the independent sets of
a graph to counting those of a bipartite graph. Replace every edge `u – v` by
`t` paths `u – w – v` through new *middle* vertices: the result is bipartite,
the vertices on one side and the middles on the other. An independent set of
it is any set `S` of vertices together with any set of middles of the edges
having no endpoint in `S`, so there are

`∑ S, (2 ^ t) ^ e(S)`

of them, `e(S)` being the number of edges with no endpoint in `S`. When
`2 ^ t` exceeds the number `2 ^ n` of sets of vertices, the remainder modulo
`2 ^ t` is the number of sets `S` with `e(S) = 0`, i.e., whose complement is
independent (`DescriptiveComplexity.card_stretchIndep_mod`).
-/

@[expose] public section

namespace DescriptiveComplexity

variable {V W : Type}

/-- The edges of a graph, as ordered pairs of distinct adjacent vertices. -/
abbrev EdgePair (Adj : V → V → Prop) : Type := {p : V × V // p.1 ≠ p.2 ∧ Adj p.1 p.2}

/-- Independence in the stretched graph: no chosen middle vertex has a chosen
endpoint. -/
def StretchIndep (Adj : V → V → Prop) (T : V ⊕ EdgePair Adj × W → Prop) : Prop :=
  ∀ (q : EdgePair Adj × W) (a : V), T (.inr q) → T (.inl a) → ¬(a = q.1.val.1 ∨ a = q.1.val.2)

/-- An independent set of the stretched graph is a set of vertices, and middle
vertices of edges with no endpoint in it. -/
private theorem stretchIndep_iff (Adj : V → V → Prop) (T : V ⊕ EdgePair Adj × W → Prop) :
    StretchIndep Adj T ↔
      ∀ q : EdgePair Adj × W, T (.inr q) → ¬T (.inl q.1.val.1) ∧ ¬T (.inl q.1.val.2) := by
  constructor
  · intro h q hq
    exact ⟨fun ha => h q _ hq ha (Or.inl rfl), fun ha => h q _ hq ha (Or.inr rfl)⟩
  · rintro h q a hq ha (rfl | rfl)
    · exact (h q hq).1 ha
    · exact (h q hq).2 ha

/-- The edges of the stretched graph, from a middle vertex to an endpoint. -/
private def stretchEdge (Adj : V → V → Prop) :
    V ⊕ EdgePair Adj × W → V ⊕ EdgePair Adj × W → Prop
  | .inr q, .inl a => a = q.1.val.1 ∨ a = q.1.val.2
  | _, _ => False

/-- Independence in a bipartite graph presented as the stretched graph, the
middle vertices being its left side. -/
private theorem stretchIndep_equiv_iff {T : Type} {Adj : V → V → Prop}
    (E : T ≃ V ⊕ EdgePair Adj × W) {Left : T → Prop} {Edge : T → T → Prop}
    (hleft : ∀ x, Left x ↔ (E x).isRight = true)
    (hedge : ∀ x y, Edge x y ↔ stretchEdge Adj (E x) (E y)) (S : T → Prop) :
    (∀ x y, S x → S y → Left x → ¬Left y → ¬Edge x y) ↔
      StretchIndep Adj fun z => S (E.symm z) := by
  constructor
  · intro h q a hq ha hor
    refine h (E.symm (.inr q)) (E.symm (.inl a)) hq ha ((hleft _).mpr (by simp))
      (fun hl => ?_) ((hedge _ _).mpr ?_)
    · have := (hleft _).mp hl
      simp at this
    · rw [E.apply_symm_apply, E.apply_symm_apply]
      exact hor
  · intro h x y hx hy _ _ he
    have he' := (hedge x y).mp he
    have hx' : S (E.symm (E x)) := by simpa using hx
    have hy' : S (E.symm (E y)) := by simpa using hy
    generalize E x = ex at he' hx'
    generalize E y = ey at he' hy'
    rcases ex with a | q
    · exact he'
    · rcases ey with b | r
      · exact h q b hx' hy' he'
      · exact he'

/-- **The independent sets of a graph, as a remainder.** In the graph whose
edges are stretched through `|W|` middle vertices each, `W` having more
elements than the graph has vertices, the number of independent sets modulo
`2 ^ |W|` is the number of independent sets of the graph. -/
theorem card_stretchIndep_mod [Finite V] [Finite W] (Adj : V → V → Prop)
    (hW : Nat.card V < Nat.card W) :
    Nat.card {T : V ⊕ EdgePair Adj × W → Prop // StretchIndep Adj T} % 2 ^ Nat.card W =
      Nat.card {U : V → Prop // IndepSet Adj U} := by
  classical
  let := Fintype.ofFinite (V → Prop)
  have hcount : Nat.card {T : V ⊕ EdgePair Adj × W → Prop // StretchIndep Adj T} =
      ∑ S : V → Prop, (2 ^ Nat.card W) ^
        Nat.card {p : EdgePair Adj // ¬S p.val.1 ∧ ¬S p.val.2} := by
    have e1 : {T : V ⊕ EdgePair Adj × W → Prop // StretchIndep Adj T} ≃
        {q : (V → Prop) × (EdgePair Adj × W → Prop) //
          ∀ p, q.2 p → ¬q.1 p.1.val.1 ∧ ¬q.1 p.1.val.2} :=
      Equiv.subtypeEquiv (Equiv.sumArrowEquivProdArrow V (EdgePair Adj × W) Prop)
        fun T => stretchIndep_iff Adj T
    have e2 : {q : (V → Prop) × (EdgePair Adj × W → Prop) //
          ∀ p, q.2 p → ¬q.1 p.1.val.1 ∧ ¬q.1 p.1.val.2} ≃
        Σ S : V → Prop, {F : EdgePair Adj × W → Prop //
          ∀ p, F p → ¬S p.1.val.1 ∧ ¬S p.1.val.2} :=
      { toFun := fun q => ⟨q.val.1, ⟨q.val.2, q.property⟩⟩
        invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    have e3 : {p : EdgePair Adj × W // ¬S p.1.val.1 ∧ ¬S p.1.val.2} ≃
        W × {p : EdgePair Adj // ¬S p.val.1 ∧ ¬S p.val.2} :=
      { toFun := fun p => (p.val.2, ⟨p.val.1, p.property⟩)
        invFun := fun x => ⟨(x.2.val, x.1), x.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [card_subsets_eq_two_pow fun p : EdgePair Adj × W => ¬S p.1.val.1 ∧ ¬S p.1.val.2,
      Nat.card_congr e3, Nat.card_prod, pow_mul]
  have hbound : ∀ q, (Finset.univ.filter fun S : V → Prop =>
      Nat.card {p : EdgePair Adj // ¬S p.val.1 ∧ ¬S p.val.2} = q).card < 2 ^ Nat.card W := by
    intro q
    have hpow : Fintype.card (V → Prop) = 2 ^ Nat.card V := by
      rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card,
        Fintype.card_prop]
    calc _ ≤ Fintype.card (V → Prop) := Finset.card_le_univ _
      _ = 2 ^ Nat.card V := hpow
      _ < 2 ^ Nat.card W := Nat.pow_lt_pow_right (by norm_num) hW
  have h := sum_pow_div_mod (fun S : V → Prop =>
    Nat.card {p : EdgePair Adj // ¬S p.val.1 ∧ ¬S p.val.2}) (Nat.pow_pos (by norm_num)) hbound 0
  rw [pow_zero, Nat.div_one] at h
  rw [hcount, h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hiff : ∀ S : V → Prop, Nat.card {p : EdgePair Adj // ¬S p.val.1 ∧ ¬S p.val.2} = 0 ↔
      IndepSet Adj fun v => ¬S v := by
    intro S
    rw [Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.mpr inferInstance)]
    constructor
    · intro hE x y hx hy hxy hadj
      exact hE.false ⟨⟨(x, y), hxy, hadj⟩, hx, hy⟩
    · intro hI
      exact ⟨fun p =>
        hI p.val.val.1 p.val.val.2 p.property.1 p.property.2 p.val.property.1 p.val.property.2⟩
  exact Nat.card_congr
    { toFun := fun S => ⟨fun v => ¬S.val v, (hiff S.val).mp S.property⟩
      invFun := fun U => ⟨fun v => ¬U.val v, (hiff fun v => ¬U.val v).mpr fun x y hx hy =>
        U.property x y (not_not.mp hx) (not_not.mp hy)⟩
      left_inv := fun S => Subtype.ext (funext fun v => propext not_not)
      right_inv := fun U => Subtype.ext (funext fun v => propext not_not) }

end DescriptiveComplexity
