/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Games.Cycles
public import DescriptiveComplexity.Problems.Steiner.Defs
public import Mathlib.ModelTheory.Graph
public import DescriptiveComplexity.Problems.EvenWalk
import all DescriptiveComplexity.OrderWalk

/-!
# Connectivity

CONN (`DescriptiveComplexity.CONN`): is a directed graph weakly connected,
i.e., are any two vertices joined by a path ignoring the directions of the
edges?

It is not first-order definable without an order
(`DescriptiveComplexity.conn_not_foDefinableFree`), by Hanf's theorem: one
cycle of length `2 m` is connected, two cycles of length `m` are not, and the
two have the same neighborhoods (`DescriptiveComplexity.Cycles.efEquiv`). The
graphs are the edge relations of the structures over which REACH was shown
inexpressible, forgetting the marks (`DescriptiveComplexity.edgeGraph`), and
forgetting a relation keeps the duplicator's strategy
(`DescriptiveComplexity.EFEquiv.transfer`).

Nor is it first-order definable with an order, order-invariantly
(`DescriptiveComplexity.conn_not_foDefinable`), by an ordered reduction from
EVEN to its complement (`DescriptiveComplexity.even_ordered_fo_reduction_connCompl`):
join every element to the one two steps further, and the greatest element to
the second one. The elements of even rank form one path, those of odd rank
another, and the added edge joins the two exactly when the greatest element
has even rank, i.e., when the order has an odd number of elements.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

/-! ### The problem -/

variable (A : Type) [Language.graph.Structure A]

/-- A graph is **weakly connected**: any two vertices are joined by a path
ignoring the directions of the edges. -/
def GraphConnected : Prop :=
  ConnectedOn (fun a b : A => RelMap Language.adj ![a, b]) fun _ => True

variable {A}

theorem graphConnected_iso {B : Type} [Language.graph.Structure B] (e : A ≃[Language.graph] B) :
    GraphConnected A ↔ GraphConnected B :=
  ⟨ConnectedOn.of_equiv e.toEquiv (fun a a' => relMap_equiv₂ e Language.adj a a')
      (fun _ => Iff.rfl),
    ConnectedOn.of_equiv e.symm.toEquiv (fun b b' => relMap_equiv₂ e.symm Language.adj b b')
      (fun _ => Iff.rfl)⟩

/-- CONN, as a problem on directed graphs. -/
def CONN : DecisionProblem Language.graph where
  Holds := fun A _ => GraphConnected A
  iso_invariant := fun e => graphConnected_iso e

/-! ### Forgetting the marks -/

/-- The graph of the edges of a graph with marked sources and targets. -/
@[instance_reducible]
def edgeGraph (M : Type) [Language.stGraph.Structure M] : Language.graph.Structure M where
  funMap f := isEmptyElim f
  RelMap {n} R :=
    match n, R with
    | _, .adj => fun x => RelMap sgEdge x

/-- Forgetting the marks keeps a position legal. -/
theorem PartialIso.edgeGraph {M N : Type} [Language.stGraph.Structure M]
    [Language.stGraph.Structure N] {j : ℕ} {a : Fin j → M} {b : Fin j → N}
    (h : PartialIso Language.stGraph a b) :
    @PartialIso Language.graph M N (DescriptiveComplexity.edgeGraph M)
      (DescriptiveComplexity.edgeGraph N) j a b :=
  ⟨h.1, fun l R g => by cases R; exact h.2 2 sgEdge g⟩

namespace Cycles

variable {w : ℕ}

instance : Language.graph.Structure (Long w) := edgeGraph _

instance : Language.graph.Structure (Short w) := edgeGraph _

theorem lnext_iterate_zero (b : Bool) {a : ℕ} (ha : a < 4 * w + 4) :
    lnext^[a] (⟨b, 0⟩ : Long w) = ⟨b, (a : ZMod (4 * w + 4))⟩ := by
  induction a with
  | zero => rw [Function.iterate_zero, id_eq, Nat.cast_zero]
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp only [lnext, Long.mk.injEq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a < 4 * w + 4)]
    exact ⟨by simp [show a ≠ 4 * w + 3 by omega], by push_cast; ring⟩

/-- Every point of the long cycle lies on a path from the first point of the
first copy. -/
theorem reach_of_zero (u : Long w) :
    Relation.ReflTransGen (fun a b : Long w => RelMap Language.adj ![a, b]) ⟨false, 0⟩ u := by
  have key : ∀ k (x : Long w),
      Relation.ReflTransGen (fun a b : Long w => RelMap Language.adj ![a, b]) x (lnext^[k] x) := by
    intro k x
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail rfl
  obtain ⟨b, y⟩ := u
  have hy : (⟨b, y⟩ : Long w) = lnext^[y.val] ⟨b, 0⟩ := by
    rw [lnext_iterate_zero b (ZMod.val_lt y), ZMod.natCast_zmod_val]
  rw [hy]
  cases b
  · exact key _ _
  · have h1 : (⟨true, 0⟩ : Long w) = lnext^[4 * w + 4] ⟨false, 0⟩ := by
      rw [Function.iterate_succ_apply', lnext_iterate_zero false (by omega)]
      simp only [lnext, Long.mk.injEq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega :
        4 * w + 3 < 4 * w + 4)]
      refine ⟨by simp, ?_⟩
      rw [show ((4 * w + 3 : ℕ) : ZMod (4 * w + 4)) + 1 = ((4 * w + 4 : ℕ) : ZMod (4 * w + 4)) by
        push_cast; ring, ZMod.natCast_self]
    exact (h1 ▸ key _ _).trans (key _ _)

/-- **The long cycle is connected.** -/
theorem graphConnected_long : GraphConnected (Long w) := by
  have hbase : ∀ u : Long w, Relation.ReflTransGen
      (Link (fun a b : Long w => RelMap Language.adj ![a, b]) fun _ => True) ⟨false, 0⟩ u :=
    fun u => Relation.ReflTransGen.mono (fun _ _ h => ⟨trivial, trivial, Or.inl h⟩) _ _
      (reach_of_zero u)
  intro x y _ _
  exact (Relation.ReflTransGen.mono (fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃.symm⟩) _ _
    (hbase x).swap).trans (hbase y)

/-- **The two short cycles are not connected**: no edge leaves a cycle. -/
theorem not_graphConnected_short : ¬GraphConnected (Short w) := by
  intro h
  have key : ∀ u v : Short w, Relation.ReflTransGen
      (Link (fun a b : Short w => RelMap Language.adj ![a, b]) fun _ => True) u v → v.b = u.b := by
    intro u v huv
    induction huv with
    | refl => rfl
    | @tail b c _ hbc ih =>
      rw [← ih]
      rcases hbc.2.2 with e | e
      · have e : c = snext b := e
        rw [e]
        rfl
      · have e : b = snext c := e
        rw [e]
        rfl
  exact Bool.noConfusion (key ⟨false, 0⟩ ⟨true, 0⟩ (h _ _ trivial trivial))

end Cycles

/-- **CONN is not first-order definable** without an order: a sentence of
quantifier rank `n` cannot tell one cycle of length `2 (4 · 3 ^ n + 4)` from two
cycles of half that length. -/
theorem conn_not_foDefinableFree : ¬FODefinableFree CONN :=
  not_foDefinableFree_of_efEquiv fun n =>
    ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      Cycles.graphConnected_long, Cycles.not_graphConnected_short,
      (Cycles.efEquiv n).transfer fun _ _ h => h.edgeGraph⟩

/-! ### With an order: the reduction from EVEN -/

/-- The variable `y` holds the second element of the order. -/
noncomputable def secondF {L : Language.{0, 0}} {α : Type} (y : α) :
    (L.sum Language.order).Formula α :=
  (minF (Sum.inr 0) ⊓ succF (Sum.inr 0) (Sum.inl y)).iExs (Fin 1)

theorem realize_secondF {L : Language.{0, 0}} {α A : Type} [L.Structure A] [LinearOrder A]
    {v : α → A} (y : α) :
    (secondF (L := L) y).Realize v ↔ ∃ m : A, (∀ c, m ≤ c) ∧ m ⋖ v y := by
  rw [secondF]
  simp only [Formula.realize_iExs, Formula.realize_inf, realize_minF, realize_succF, Sum.elim_inl,
    Sum.elim_inr, covBy_iff_forall]
  exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨m, h⟩ => ⟨fun _ => m, h⟩⟩

/-- **Two paths, joined at the end exactly when the order has an odd number of
elements**: every element is joined to the one two steps further, and the
greatest element to the second one. -/
noncomputable def evenConnInterp :
    FOInterpretation (Language.empty.sum Language.order) Language.graph Unit 1 where
  relFormula {n} R :=
    match n, R with
    | _, .adj => fun _ => step2F (0, 0) (1, 0) ⊔ (maxF (0, 0) ⊓ secondF (1, 0))

section Semantics

variable {A : Type} [LinearOrder A]

/-- The adjacency of `DescriptiveComplexity.evenConnInterp`, on the
elements. -/
def ConnAdj (a b : A) : Prop :=
  Step2 a b ∨ ((∀ c, c ≤ a) ∧ ∃ m : A, (∀ c, m ≤ c) ∧ m ⋖ b)

theorem evenConn_adj [Language.empty.Structure A] (p q : evenConnInterp.Map A) :
    RelMap Language.adj ![p, q] ↔ ConnAdj (p.2 0) (q.2 0) := by
  rw [FOInterpretation.relMap_map]
  exact Formula.realize_sup.trans (or_congr (realize_step2F _ _)
    (Formula.realize_inf.trans (and_congr (realize_maxF _) (realize_secondF _))))

variable [Finite A] [Nonempty A]

/-- **The graph is connected exactly when the order has an odd number of
elements.** -/
theorem connectedOn_connAdj_iff :
    ConnectedOn (ConnAdj (A := A)) (fun _ => True) ↔ ¬Even (Nat.card A) := by
  obtain ⟨x, hx⟩ := exists_isMin_rank (A := A)
  obtain ⟨y, hy⟩ := exists_isMax_rank (A := A)
  have hx0 := orank_eq_zero hx
  have hyt := orank_isTop hy
  have hcard := Nat.card_pos (α := A)
  constructor
  · intro hconn hev
    rw [Nat.even_iff] at hev
    obtain ⟨s, hs⟩ := exists_orank_eq (A := A) (m := 1) (by omega)
    have step : ∀ {a b : A}, ConnAdj a b → (orank a % 2 = orank b % 2) := by
      intro a b hab
      rcases hab with h2 | ⟨htop, m, hm, hmb⟩
      · rw [step2_iff] at h2
        omega
      · rw [orank_isTop htop, orank_covBy hmb, orank_eq_zero hm]
        omega
    have key : ∀ u v : A, Relation.ReflTransGen (Link ConnAdj fun _ => True) u v →
        orank u % 2 = orank v % 2 := by
      intro u v h
      induction h with
      | refl => rfl
      | tail _ hbc ih =>
        rcases hbc.2.2 with h | h
        · exact ih.trans (step h)
        · exact ih.trans (step h).symm
    have := key x s (hconn x s trivial trivial)
    omega
  · intro hodd
    have lift : ∀ {a b : A}, Relation.ReflTransGen Step2 a b →
        Relation.ReflTransGen (Link ConnAdj fun _ => True) a b := fun h =>
      Relation.ReflTransGen.mono (fun _ _ h => ⟨trivial, trivial, Or.inl (Or.inl h)⟩) _ _ h
    have hreach : ∀ z, Relation.ReflTransGen (Link ConnAdj fun _ => True) x z := by
      intro z
      have hzc := orank_lt_card z
      by_cases hz : orank z % 2 = 0
      · exact lift (reflTransGen_step2_iff.mpr ⟨by omega, by rw [hx0, Nat.even_iff]; omega⟩)
      · obtain ⟨s, hs⟩ := exists_orank_eq (A := A) (m := 1) (by omega)
        have hxy : Relation.ReflTransGen Step2 x y := (reach_min_max_iff hx hy).mpr hodd
        have hys : Link ConnAdj (fun _ => True) y s :=
          ⟨trivial, trivial, Or.inl (Or.inr ⟨hy, x, hx, covBy_of_orank (by rw [hs, hx0])⟩)⟩
        have hsz : Relation.ReflTransGen Step2 s z :=
          reflTransGen_step2_iff.mpr ⟨by omega, by rw [hs, Nat.even_iff]; omega⟩
        exact ((lift hxy).tail hys).trans (lift hsz)
    intro u v _ _
    exact (Relation.ReflTransGen.mono (fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃.symm⟩) _ _
      (hreach u).swap).trans (hreach v)

end Semantics

/-- **EVEN reduces to the complement of CONN**, by an ordered first-order
reduction. -/
noncomputable def even_ordered_fo_reduction_connCompl : EVEN ≤ᶠᵒ[≤] CONNᶜ where
  Tag := Unit
  dim := 1
  toInterpretation := evenConnInterp
  correct A _ _ _ _ := by
    rw [even_holds_iff]
    change _ ↔ ¬GraphConnected (evenConnInterp.Map A)
    have : GraphConnected (evenConnInterp.Map A) ↔ ConnectedOn (ConnAdj (A := A)) fun _ => True :=
      ⟨ConnectedOn.of_equiv uptEquiv (fun p q => evenConn_adj p q) (fun _ => Iff.rfl),
        ConnectedOn.of_equiv (uptEquiv (I := evenConnInterp)).symm
          (fun a b => (evenConn_adj (A := A) (upt _ a) (upt _ b)).symm) (fun _ => Iff.rfl)⟩
    rw [this, connectedOn_connAdj_iff, not_not]

/-- **CONN is not first-order definable, even order-invariantly**: its
complement would be too, and EVEN reduces to it. -/
theorem conn_not_foDefinable : ¬FODefinable CONN := fun h =>
  even_not_foDefinable (h.compl.of_orderedReduction even_ordered_fo_reduction_connCompl)

end DescriptiveComplexity
