/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.TransitiveClosureDet
public import DescriptiveComplexity.OrderWalk
public import Mathlib.Data.ZMod.Basic
import all DescriptiveComplexity.OrderWalk

/-!
# Walking a marked subset of a linear order

Deterministic walks that visit the elements a unary symbol marks, in order,
without counting them: the shared machinery behind the problems that ask
something of the *size* of a marked subset.

A subset of a finite linear order is walked from its least element to its
greatest, each step moving to the next element of the subset
(`DescriptiveComplexity.IsNextIn`, first-order as
`DescriptiveComplexity.nextMarkedF`). The rank of an element inside the subset
(`DescriptiveComplexity.rankIn`) grows by one at each step
(`DescriptiveComplexity.rankIn_next`), and the last element is the one whose
rank is the size of the subset (`DescriptiveComplexity.rankIn_eq_ncard_iff`).
Two walks are built on this:

* `DescriptiveComplexity.syncSpec` walks **two markings in step**, holding the
  `i`-th element of each. The subset that runs out first is the smaller one,
  and both run out together exactly when they have the same size. What is
  accepted is a condition on the ranks both markings have
  (`DescriptiveComplexity.accepts_syncSpec_iff`).
* `DescriptiveComplexity.modSpec` walks **one marking with a counter modulo
  `n + 1`** in its mode, the rank of the element held, and accepts by the
  residue of the size (`DescriptiveComplexity.accepts_modSpec_iff`).

A walk over the marked elements has nowhere to start when nothing is marked, so
each walk carries a first-order condition settling those instances.

Both are functional outright (`DescriptiveComplexity.functional_syncSpec`,
`DescriptiveComplexity.functional_modSpec`), the next element of a subset being
unique, so determinizing changes nothing and a problem they decide is in
LOGSPACE.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### The rank of an element inside a subset of a linear order -/

section RankIn

variable {A : Type} [LinearOrder A]

/-- `x` is the least element of `S`. -/
def IsFirstIn (S : Set A) (x : A) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, x ≤ y

/-- `x` is the greatest element of `S`. -/
def IsLastIn (S : Set A) (x : A) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, y ≤ x

/-- `x'` is the least element of `S` above `x`. -/
def IsNextIn (S : Set A) (x x' : A) : Prop :=
  x' ∈ S ∧ x < x' ∧ ∀ y ∈ S, x < y → x' ≤ y

/-- The number of elements of `S` up to and including `x`. -/
noncomputable def rankIn (S : Set A) (x : A) : ℕ :=
  {y : A | y ≤ x ∧ y ∈ S}.ncard

variable {S : Set A} {x x' : A}

theorem IsNextIn.unique {a b : A} (ha : IsNextIn S x a) (hb : IsNextIn S x b) : a = b :=
  le_antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)

theorem rankIn_first (h : IsFirstIn S x) : rankIn S x = 1 := by
  have hset : {y : A | y ≤ x ∧ y ∈ S} = {x} := by
    ext y
    refine ⟨fun hy => le_antisymm hy.1 (h.2 y hy.2), fun hy => ?_⟩
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨le_refl x, h.1⟩
  rw [rankIn, hset, Set.ncard_singleton]

variable [Finite A]

theorem rankIn_next (h : IsNextIn S x x') : rankIn S x' = rankIn S x + 1 := by
  have hset : {y : A | y ≤ x' ∧ y ∈ S} = insert x' {y : A | y ≤ x ∧ y ∈ S} := by
    ext y
    constructor
    · rintro ⟨hy, hyS⟩
      rcases le_or_gt y x with hyx | hxy
      · exact Or.inr ⟨hyx, hyS⟩
      · exact Or.inl (le_antisymm hy (h.2.2 y hyS hxy))
    · rintro (hy | ⟨hy, hyS⟩)
      · rw [hy]
        exact ⟨le_refl _, h.1⟩
      · exact ⟨hy.trans h.2.1.le, hyS⟩
  rw [rankIn, hset,
    Set.ncard_insert_of_notMem
      (fun hx : x' ∈ {y : A | y ≤ x ∧ y ∈ S} => absurd hx.1 (not_le.mpr h.2.1)) (Set.toFinite _)]
  rfl

theorem rankIn_le (S : Set A) (x : A) : rankIn S x ≤ S.ncard :=
  Set.ncard_le_ncard (fun _ h => h.2) (Set.toFinite S)

theorem rankIn_pos (h : x ∈ S) : 1 ≤ rankIn S x :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, le_refl x, h⟩

/-- **The last element of a subset is the one of full rank.** -/
theorem rankIn_eq_ncard_iff (h : x ∈ S) : rankIn S x = S.ncard ↔ IsLastIn S x := by
  constructor
  · intro heq
    have hset := Set.eq_of_subset_of_ncard_le (s := {y : A | y ≤ x ∧ y ∈ S}) (t := S)
      (fun _ h => h.2) heq.ge (Set.toFinite S)
    exact ⟨h, fun y hy => ((Set.ext_iff.mp hset y).mpr hy).1⟩
  · intro hl
    have hset : {y : A | y ≤ x ∧ y ∈ S} = S :=
      Set.ext fun y => ⟨fun h => h.2, fun hy => ⟨hl.2 y hy, hy⟩⟩
    rw [rankIn, hset]

theorem exists_isFirstIn (h : S.Nonempty) : ∃ x, IsFirstIn S x := by
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min S h
  exact ⟨m, hm, fun y hy => not_lt.mp (hmin y hy)⟩

theorem exists_isNextIn (hx : x ∈ S) (h : ¬IsLastIn S x) : ∃ x', IsNextIn S x x' := by
  have hne : {y : A | y ∈ S ∧ x < y}.Nonempty := by
    by_contra hemp
    exact h ⟨hx, fun y hy => not_lt.mp fun hxy => hemp ⟨y, hy, hxy⟩⟩
  obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min _ hne
  exact ⟨m, hm.1, hm.2, fun y hy hxy => not_lt.mp (hmin y ⟨hy, hxy⟩)⟩

end RankIn

/-! ### Walking a marked subset, first-order -/

section Formulas

variable {L : Language.{0, 0}} (r : (L.sum Language.order).Relations 1) {α : Type}

/-- `x` is marked by `r`. -/
noncomputable def markedF (x : α) : (L.sum Language.order).Formula α :=
  Relations.formula₁ r (Term.var x)

/-- Some element is marked by `r`. -/
noncomputable def someMarkedF : (L.sum Language.order).Formula α :=
  ∼((show (L.sum Language.order).Formula (α ⊕ Fin 1) from ∼(markedF r (Sum.inr 0))).iAlls (Fin 1))

/-- `x` is the least marked element. -/
noncomputable def firstMarkedF (x : α) : (L.sum Language.order).Formula α :=
  markedF r x ⊓ (show (L.sum Language.order).Formula (α ⊕ Fin 1) from
    ∼(markedF r (Sum.inr 0) ⊓ ∼(leF (Sum.inl x) (Sum.inr 0)))).iAlls (Fin 1)

/-- `x` is the greatest marked element. -/
noncomputable def lastMarkedF (x : α) : (L.sum Language.order).Formula α :=
  markedF r x ⊓ (show (L.sum Language.order).Formula (α ⊕ Fin 1) from
    ∼(markedF r (Sum.inr 0) ⊓ ∼(leF (Sum.inr 0) (Sum.inl x)))).iAlls (Fin 1)

/-- `x'` is the least marked element above `x`. -/
noncomputable def nextMarkedF (x x' : α) : (L.sum Language.order).Formula α :=
  markedF r x' ⊓ ltF x x' ⊓ (show (L.sum Language.order).Formula (α ⊕ Fin 1) from
    ∼(markedF r (Sum.inr 0) ⊓ ltF (Sum.inl x) (Sum.inr 0) ⊓
      ∼(leF (Sum.inl x') (Sum.inr 0)))).iAlls (Fin 1)

variable (A : Type) [L.Structure A] [LinearOrder A]

/-- The subset a unary symbol marks. -/
def markedBy : Set A :=
  {x : A | RelMap r ![x]}

variable {A} {v : α → A}

@[simp]
theorem realize_markedF (x : α) : (markedF r x).Realize v ↔ v x ∈ markedBy r A := by
  rw [markedF, Formula.realize_rel₁]
  exact Iff.rfl

theorem realize_someMarkedF : (someMarkedF r (α := α)).Realize v ↔ (markedBy r A).Nonempty := by
  rw [someMarkedF]
  simp only [Formula.realize_not, Formula.realize_iAlls, realize_markedF, Sum.elim_inr]
  exact ⟨fun h => by_contra fun hne => h fun i hi => hne ⟨_, hi⟩,
    fun ⟨a, ha⟩ h => h (fun _ => a) ha⟩

theorem realize_firstMarkedF (x : α) :
    (firstMarkedF r x).Realize v ↔ IsFirstIn (markedBy r A) (v x) := by
  rw [firstMarkedF]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not, realize_markedF,
    realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact and_congr Iff.rfl ⟨fun h y hy => by_contra fun hn => h (fun _ => y) ⟨hy, hn⟩,
    fun h i hi => hi.2 (h _ hi.1)⟩

theorem realize_lastMarkedF (x : α) :
    (lastMarkedF r x).Realize v ↔ IsLastIn (markedBy r A) (v x) := by
  rw [lastMarkedF]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not, realize_markedF,
    realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact and_congr Iff.rfl ⟨fun h y hy => by_contra fun hn => h (fun _ => y) ⟨hy, hn⟩,
    fun h i hi => hi.2 (h _ hi.1)⟩

theorem realize_nextMarkedF (x x' : α) :
    (nextMarkedF r x x').Realize v ↔ IsNextIn (markedBy r A) (v x) (v x') := by
  rw [nextMarkedF]
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_not, realize_markedF,
    realize_leF, realize_ltF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1.1, h.1.2, fun y hy hxy => by_contra fun hn =>
      h.2 (fun _ => y) ⟨⟨hy, hxy⟩, hn⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun i hi => hi.2 (h.2.2 _ hi.1.1 hi.1.2)⟩⟩

end Formulas

/-! ### Two markings walked in step -/

section Sync

variable {L : Language.{0, 0}} (r r' : (L.sum Language.order).Relations 1)
variable (D T : (L.sum Language.order).Formula (Fin 2))

/-- **Two markings walked in step**: the two elements held are the `i`-th
marked element of each kind, and a step moves both to the next one. The walk
accepts where `T` holds; the formula `D` settles the instances on which there
is nothing to walk. -/
noncomputable def syncSpec : TCSpec L where
  Mode := Unit
  k := 2
  step _ _ := nextMarkedF r (Sum.inl 0) (Sum.inr 0) ⊓ nextMarkedF r' (Sum.inl 1) (Sum.inr 1)
  src _ := D ⊔ (firstMarkedF r 0 ⊓ firstMarkedF r' 1)
  tgt _ := D ⊔ T

variable {A : Type} [L.Structure A] [LinearOrder A]

/-- Both elements held are marked, and both have rank `i` among the marked
elements of their kind. -/
def SyncAt (S S' : Set A) (y : Fin 2 → A) (i : ℕ) : Prop :=
  y 0 ∈ S ∧ y 1 ∈ S' ∧ rankIn S (y 0) = i ∧ rankIn S' (y 1) = i

/-- The walk starts at the two least marked elements. -/
def SyncStart (S S' : Set A) (x : Fin 2 → A) : Prop :=
  IsFirstIn S (x 0) ∧ IsFirstIn S' (x 1)

private theorem step_syncSpec_iff (x y : Fin 2 → A) :
    (syncSpec r r' D T).Step ((), x) ((), y) ↔
      IsNextIn (markedBy r A) (x 0) (y 0) ∧ IsNextIn (markedBy r' A) (x 1) (y 1) := by
  change (nextMarkedF r (Sum.inl 0) (Sum.inr 0) ⊓ nextMarkedF r' (Sum.inl 1) (Sum.inr 1)).Realize
    (Sum.elim x y) ↔ _
  rw [Formula.realize_inf, realize_nextMarkedF, realize_nextMarkedF]
  exact Iff.rfl

/-- **The walk is functional**: the next marked element is unique. -/
theorem functional_syncSpec : (syncSpec r r' D T).Functional A := by
  intro a b c hab hac
  obtain ⟨hb₀, hb₁⟩ := (step_syncSpec_iff r r' D T a.2 b.2).mp hab
  obtain ⟨hc₀, hc₁⟩ := (step_syncSpec_iff r r' D T a.2 c.2).mp hac
  refine Prod.ext rfl (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact hb₀.unique hc₀
  | succ i =>
    rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
    exact hb₁.unique hc₁

variable [Finite A]

/-- Along the walk the two ranks stay equal. -/
private theorem syncAt_of_reach {x : Fin 2 → A} (hx : SyncStart (markedBy r A) (markedBy r' A) x)
    (b : (syncSpec r r' D T).Node A) (h : (syncSpec r r' D T).Reach ((), x) b) :
    ∃ i, SyncAt (markedBy r A) (markedBy r' A) b.2 i := by
  induction h with
  | refl => exact ⟨1, hx.1.1, hx.2.1, rankIn_first hx.1, rankIn_first hx.2⟩
  | tail _ hstep ih =>
    obtain ⟨i, -, -, h₀, h₁⟩ := ih
    obtain ⟨hn₀, hn₁⟩ := (step_syncSpec_iff r r' D T _ _).mp hstep
    exact ⟨i + 1, hn₀.1, hn₁.1, (rankIn_next hn₀).trans (congrArg (· + 1) h₀),
      (rankIn_next hn₁).trans (congrArg (· + 1) h₁)⟩

/-- Every rank both markings have is reached. -/
private theorem reach_syncAt {x : Fin 2 → A} (hx : SyncStart (markedBy r A) (markedBy r' A) x)
    (i : ℕ) (hi : 1 ≤ i) :
    i ≤ (markedBy r A).ncard → i ≤ (markedBy r' A).ncard →
      ∃ y : Fin 2 → A, (syncSpec r r' D T).Reach ((), x) ((), y) ∧
        SyncAt (markedBy r A) (markedBy r' A) y i := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro _ _
    exact ⟨x, Relation.ReflTransGen.refl, hx.1.1, hx.2.1, rankIn_first hx.1, rankIn_first hx.2⟩
  | succ i hi ih =>
    intro hc hd
    obtain ⟨y, hreach, hy₀, hy₁, h₀, h₁⟩ := ih (by omega) (by omega)
    obtain ⟨z₀, hz₀⟩ := exists_isNextIn hy₀ fun hl => by
      have := (rankIn_eq_ncard_iff hy₀).mpr hl
      omega
    obtain ⟨z₁, hz₁⟩ := exists_isNextIn hy₁ fun hl => by
      have := (rankIn_eq_ncard_iff hy₁).mpr hl
      omega
    exact ⟨![z₀, z₁], hreach.tail ((step_syncSpec_iff r r' D T y ![z₀, z₁]).mpr ⟨hz₀, hz₁⟩),
      hz₀.1, hz₁.1, (rankIn_next hz₀).trans (congrArg (· + 1) h₀),
      (rankIn_next hz₁).trans (congrArg (· + 1) h₁)⟩

/-- **What the walk accepts**: the instances `D` settles, and those on which
some rank both markings have satisfies what `T` says of it. -/
theorem accepts_syncSpec_iff [Nonempty A] (Dp : Prop) (Q : ℕ → Prop)
    (hD : ∀ x : Fin 2 → A, D.Realize x ↔ Dp)
    (hT : ∀ (y : Fin 2 → A) (i : ℕ), SyncAt (markedBy r A) (markedBy r' A) y i →
      (T.Realize y ↔ Q i)) :
    (syncSpec r r' D T).Accepts A ↔
      Dp ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ (markedBy r A).ncard ∧ i ≤ (markedBy r' A).ncard ∧ Q i := by
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    have hu' : (D ⊔ (firstMarkedF r 0 ⊓ firstMarkedF r' 1)).Realize (show Fin 2 → A from u.2) := hu
    have hv' : (D ⊔ T).Realize (show Fin 2 → A from v.2) := hv
    rcases Formula.realize_sup.mp hu' with hu' | hu'
    · exact Or.inl ((hD _).mp hu')
    rcases Formula.realize_sup.mp hv' with hv' | hv'
    · exact Or.inl ((hD _).mp hv')
    have hstart : SyncStart (markedBy r A) (markedBy r' A) u.2 :=
      ⟨(realize_firstMarkedF r 0).mp (Formula.realize_inf.mp hu').1,
        (realize_firstMarkedF r' 1).mp (Formula.realize_inf.mp hu').2⟩
    obtain ⟨i, hi⟩ := syncAt_of_reach r r' D T hstart v huv
    exact Or.inr ⟨i, hi.2.2.1 ▸ rankIn_pos hi.1, hi.2.2.1 ▸ rankIn_le _ _,
      hi.2.2.2 ▸ rankIn_le _ _, (hT _ i hi).mp hv'⟩
  · rintro (hDp | ⟨i, hi, hc, hd, hQ⟩)
    · obtain ⟨a⟩ := ‹Nonempty A›
      refine ⟨((), fun _ => a), ((), fun _ => a), ?_, ?_, Relation.ReflTransGen.refl⟩
      · exact Formula.realize_sup.mpr (Or.inl ((hD _).mpr hDp))
      · exact Formula.realize_sup.mpr (Or.inl ((hD _).mpr hDp))
    · have hne : (markedBy r A).Nonempty :=
        (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      have hne' : (markedBy r' A).Nonempty :=
        (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      obtain ⟨x₀, hx₀⟩ := exists_isFirstIn hne
      obtain ⟨x₁, hx₁⟩ := exists_isFirstIn hne'
      have hx : SyncStart (markedBy r A) (markedBy r' A) ![x₀, x₁] := ⟨hx₀, hx₁⟩
      obtain ⟨z, hreach, hz⟩ := reach_syncAt r r' D T hx i hi hc hd
      refine ⟨((), ![x₀, x₁]), ((), z), ?_, ?_, hreach⟩
      · exact Formula.realize_sup.mpr (Or.inr (Formula.realize_inf.mpr
          ⟨(realize_firstMarkedF (v := ![x₀, x₁]) r (0 : Fin 2)).mpr hx₀,
            (realize_firstMarkedF (v := ![x₀, x₁]) r' (1 : Fin 2)).mpr hx₁⟩))
      · exact Formula.realize_sup.mpr (Or.inr ((hT z i hz).mpr hQ))

end Sync

/-! ### One marking walked with a counter modulo `n + 1` -/

section Mod

variable {L : Language.{0, 0}} (r : (L.sum Language.order).Relations 1) (n : ℕ)
variable (acc : ZMod (n + 1) → Bool) (e : Bool)

/-- Nothing is marked, on the instances where that is accepted. -/
noncomputable def emptyMarkedF : (L.sum Language.order).Formula (Fin 1) :=
  if e then ∼(someMarkedF r) else ⊥

/-- **One marking walked with a counter**: the element held is a marked
element, and the mode is its rank among the marked elements, modulo `n + 1`.
The walk accepts at the last marked element when `acc` holds of the counter;
`e` says whether an instance with nothing marked is accepted. -/
noncomputable def modSpec : TCSpec L where
  Mode := ZMod (n + 1)
  k := 1
  step m m' := if m' = m + 1 then nextMarkedF r (Sum.inl 0) (Sum.inr 0) else ⊥
  src m := emptyMarkedF r e ⊔ (if m = 1 then firstMarkedF r 0 else ⊥)
  tgt m := emptyMarkedF r e ⊔ (if acc m then lastMarkedF r 0 else ⊥)

variable {A : Type} [L.Structure A] [LinearOrder A]

private theorem realize_emptyMarkedF (x : Fin 1 → A) :
    (emptyMarkedF r e).Realize x ↔ e = true ∧ ¬(markedBy r A).Nonempty := by
  rw [emptyMarkedF]
  split_ifs with h
  · rw [Formula.realize_not, realize_someMarkedF]
    exact ⟨fun hh => ⟨h, hh⟩, And.right⟩
  · exact ⟨fun hf => False.elim hf, fun hh => h hh.1⟩

private theorem step_modSpec_iff (m m' : ZMod (n + 1)) (x y : Fin 1 → A) :
    (modSpec r n acc e).Step (m, x) (m', y) ↔
      m' = m + 1 ∧ IsNextIn (markedBy r A) (x 0) (y 0) := by
  change (if m' = m + 1 then nextMarkedF r (Sum.inl 0) (Sum.inr 0) else ⊥).Realize
    (Sum.elim x y) ↔ _
  split_ifs with h
  · rw [realize_nextMarkedF]
    exact ⟨fun hh => ⟨h, hh⟩, And.right⟩
  · exact ⟨fun hf => False.elim hf, fun hh => h hh.1⟩

private theorem isSrc_modSpec_iff (m : ZMod (n + 1)) (x : Fin 1 → A) :
    (modSpec r n acc e).IsSrc (m, x) ↔
      (e = true ∧ ¬(markedBy r A).Nonempty) ∨ (m = 1 ∧ IsFirstIn (markedBy r A) (x 0)) := by
  change (emptyMarkedF r e ⊔ (if m = 1 then firstMarkedF r 0 else ⊥)).Realize x ↔ _
  rw [Formula.realize_sup, realize_emptyMarkedF]
  refine or_congr Iff.rfl ?_
  split_ifs with h
  · rw [realize_firstMarkedF]
    exact ⟨fun hh => ⟨h, hh⟩, And.right⟩
  · exact ⟨fun hf => False.elim hf, fun hh => h hh.1⟩

private theorem isTgt_modSpec_iff (m : ZMod (n + 1)) (x : Fin 1 → A) :
    (modSpec r n acc e).IsTgt (m, x) ↔
      (e = true ∧ ¬(markedBy r A).Nonempty) ∨
        (acc m = true ∧ IsLastIn (markedBy r A) (x 0)) := by
  change (emptyMarkedF r e ⊔ (if acc m then lastMarkedF r 0 else ⊥)).Realize x ↔ _
  rw [Formula.realize_sup, realize_emptyMarkedF]
  refine or_congr Iff.rfl ?_
  split_ifs with h
  · rw [realize_lastMarkedF]
    exact ⟨fun hh => ⟨h, hh⟩, And.right⟩
  · exact ⟨fun hf => False.elim hf, fun hh => h hh.1⟩

/-- **The walk is functional.** -/
theorem functional_modSpec : (modSpec r n acc e).Functional A := by
  intro a b c hab hac
  obtain ⟨hmb, hb⟩ := (step_modSpec_iff r n acc e a.1 b.1 a.2 b.2).mp hab
  obtain ⟨hmc, hc⟩ := (step_modSpec_iff r n acc e a.1 c.1 a.2 c.2).mp hac
  refine Prod.ext (hmb.trans hmc.symm) (funext fun i => ?_)
  rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
  exact hb.unique hc

variable [Finite A]

/-- Along the walk the counter is the rank of the element held. -/
private theorem modAt_of_reach {x : Fin 1 → A} (hx : IsFirstIn (markedBy r A) (x 0))
    (b : (modSpec r n acc e).Node A)
    (h : (modSpec r n acc e).Reach ((1 : ZMod (n + 1)), x) b) :
    b.2 (0 : Fin 1) ∈ markedBy r A ∧
      (rankIn (markedBy r A) (b.2 (0 : Fin 1)) : ZMod (n + 1)) = b.1 := by
  induction h with
  | refl => exact ⟨hx.1, by rw [rankIn_first hx, Nat.cast_one]⟩
  | tail _ hstep ih =>
    obtain ⟨hm, hn⟩ := (step_modSpec_iff r n acc e _ _ _ _).mp hstep
    refine ⟨hn.1, ?_⟩
    rw [rankIn_next hn, Nat.cast_succ, ih.2]
    exact hm.symm

/-- Every rank is reached, with its residue as the counter. -/
private theorem reach_modAt {x : Fin 1 → A} (hx : IsFirstIn (markedBy r A) (x 0))
    (i : ℕ) (hi : 1 ≤ i) :
    i ≤ (markedBy r A).ncard →
      ∃ y : Fin 1 → A,
        (modSpec r n acc e).Reach ((1 : ZMod (n + 1)), x) ((i : ZMod (n + 1)), y) ∧
          y 0 ∈ markedBy r A ∧ rankIn (markedBy r A) (y 0) = i := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    refine ⟨x, ?_, hx.1, rankIn_first hx⟩
    rw [Nat.cast_one]
  | succ i hi ih =>
    intro hc
    obtain ⟨y, hreach, hy, hrk⟩ := ih (by omega)
    obtain ⟨z, hz⟩ := exists_isNextIn hy fun hl => by
      have := (rankIn_eq_ncard_iff hy).mpr hl
      omega
    exact ⟨![z], hreach.tail
        ((step_modSpec_iff r n acc e _ _ y ![z]).mpr ⟨Nat.cast_succ i, hz⟩),
      hz.1, (rankIn_next hz).trans (congrArg (· + 1) hrk)⟩

/-- **What the walk accepts**: nothing marked where `e` allows it, and otherwise
a number of marked elements whose residue `acc` accepts. -/
theorem accepts_modSpec_iff [Nonempty A] :
    (modSpec r n acc e).Accepts A ↔
      (e = true ∧ (markedBy r A).ncard = 0) ∨
        ((markedBy r A).ncard ≠ 0 ∧ acc ((markedBy r A).ncard : ZMod (n + 1)) = true) := by
  have hzero : (markedBy r A).ncard = 0 ↔ ¬(markedBy r A).Nonempty := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.not_nonempty_iff_eq_empty]
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    rcases (isSrc_modSpec_iff r n acc e u.1 u.2).mp hu with ⟨he, hemp⟩ | ⟨hu₁, hfirst⟩
    · exact Or.inl ⟨he, hzero.mpr hemp⟩
    rcases (isTgt_modSpec_iff r n acc e v.1 v.2).mp hv with ⟨he, hemp⟩ | ⟨hacc, hlast⟩
    · exact Or.inl ⟨he, hzero.mpr hemp⟩
    have huv' : (modSpec r n acc e).Reach ((1 : ZMod (n + 1)), u.2) v :=
      (Prod.ext hu₁ rfl : u = ((1 : ZMod (n + 1)), u.2)) ▸ huv
    obtain ⟨hmem, hrk⟩ := modAt_of_reach r n acc e hfirst v huv'
    rw [(rankIn_eq_ncard_iff hmem).mpr hlast] at hrk
    exact Or.inr ⟨fun h0 => hzero.mp h0 ⟨_, hmem⟩, hrk ▸ hacc⟩
  · rintro (⟨he, h0⟩ | ⟨hne, hacc⟩)
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨((0 : ZMod (n + 1)), fun _ => a), ((0 : ZMod (n + 1)), fun _ => a),
        (isSrc_modSpec_iff r n acc e _ _).mpr (Or.inl ⟨he, hzero.mp h0⟩),
        (isTgt_modSpec_iff r n acc e _ _).mpr (Or.inl ⟨he, hzero.mp h0⟩),
        Relation.ReflTransGen.refl⟩
    · have hpos : 1 ≤ (markedBy r A).ncard := Nat.one_le_iff_ne_zero.mpr hne
      obtain ⟨x₀, hx₀⟩ := exists_isFirstIn ((Set.ncard_pos (Set.toFinite _)).mp hpos)
      obtain ⟨y, hreach, hy, hrk⟩ := reach_modAt r n acc e (x := ![x₀]) hx₀ _ hpos le_rfl
      exact ⟨((1 : ZMod (n + 1)), ![x₀]), (_, y),
        (isSrc_modSpec_iff r n acc e _ _).mpr (Or.inr ⟨rfl, hx₀⟩),
        (isTgt_modSpec_iff r n acc e _ _).mpr
          (Or.inr ⟨hacc, (rankIn_eq_ncard_iff hy).mp hrk⟩), hreach⟩

end Mod

end DescriptiveComplexity
