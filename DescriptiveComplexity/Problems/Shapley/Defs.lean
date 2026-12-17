/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Vocabulary
public import DescriptiveComplexity.Numbers.BinRel
public import DescriptiveComplexity.Counting
import Mathlib.Algebra.BigOperators.Finprod
import all DescriptiveComplexity.Numbers.BinRel

/-!
# Weighted voting games and the Shapley–Shubik index: definition

A **weighted voting game** has players with natural weights and a quota: a
coalition wins when the total weight of its members reaches the quota. Its
**Shapley–Shubik index** ([Shapley and Shubik 1954][shapley1954method]) is the
Shapley value of the game: the fraction of the orderings of the players in
which a given player is *pivotal*, i.e., in which the players before it lose
and win once it joins them. Weights and quota are written in **binary**
(`DescriptiveComplexity.Numbers.BinRel`); in unary the index is computed by
dynamic programming.

## The vocabulary

`FirstOrder.Language.voting` carries

* `player i` and `posn p`, the players and the bit positions;
* `bit i p`, “the weight of `i` has bit 1 at position `p`”;
* `quota p`, the bits of the quota;
* `focus i`, the player whose index is asked for;
* `le`, a linear order fixing the place values, folded into the instances
  (`DescriptiveComplexity.IsLinOrd`) as everywhere in the binary encoding.

## The count

The index is a rational; the problem asks for the index times `n !`, `n` the
number of players, i.e., for the **number of orderings in which the focus is
pivotal** (`DescriptiveComplexity.SharpShapleyShubik`). An ordering is a
strict linear order on the players, as a relation on the universe that holds
only between players: on a finite universe it is the same thing as a
permutation, and a relation is what a `Σ₁` certificate guesses. The count is
`0` unless the order of the instance is linear and there is exactly one
focus, a player. That this count is `n !` times the Shapley value of the
game, as game theory defines it, is
`DescriptiveComplexity.sharpShapleyShubik_eq_shapleyValue`.
-/

@[expose] public section

/- The language of weighted voting games lives in Mathlib's
`FirstOrder.Language` namespace, next to `Language.graph` and
`Language.order`. -/
namespace FirstOrder

namespace Language

/-- The relational language of weighted voting games: players and bit
positions, the bits of each player's weight and of the quota, the focus
player, and a linear order. -/
fo_language voting with vt where
  /-- `player i`: `i` is a player. -/
  player : 1
  /-- `posn p`: `p` is a bit position. -/
  posn : 1
  /-- `bit i p`: the weight of `i` has bit 1 at position `p`. -/
  bit : 2
  /-- `quota p`: the quota has bit 1 at position `p`. -/
  quota : 1
  /-- `focus i`: `i` is the player whose index is asked for. -/
  focus : 1
  /-- `le a b`: the linear order carrying the place values. -/
  le : 2

end Language

end FirstOrder

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### The shorthands of the vocabulary -/

section Shorthands

variable {A : Type} [Language.voting.Structure A]

fo_predicates Language.voting vt

/-- The weight of a player, decoded. -/
noncomputable def VTWeight (i : A) : ℕ := binNum VTLe VTPosn (VTBit i)

end Shorthands

/-- The quota of a weighted voting game, decoded. -/
noncomputable def VTQuotaVal (A : Type) [Language.voting.Structure A] : ℕ :=
  binNum (VTLe (A := A)) VTPosn VTQuota

/-! ### Coalitions and orderings -/

section Game

variable {A : Type} [Language.voting.Structure A]

/-- The total weight of the players of a coalition. -/
noncomputable def VTSum (S : A → Prop) : ℕ :=
  ∑ᶠ i ∈ {i : A | VTPlayer i ∧ S i}, VTWeight i

/-- A coalition **wins** when its total weight reaches the quota. -/
def VTWins (S : A → Prop) : Prop :=
  VTQuotaVal A ≤ VTSum S

/-- An **ordering** of the players: a strict linear order on the players,
holding between players only. -/
def IsPlayerOrder (F : A → A → Prop) : Prop :=
  (∀ x y, F x y → VTPlayer x ∧ VTPlayer y) ∧ (∀ x, ¬F x x) ∧
    (∀ x y z, F x y → F y z → F x z) ∧
    ∀ x y, VTPlayer x → VTPlayer y → F x y ∨ F y x ∨ x = y

/-- The player `f` is **pivotal** in the ordering `F`: the players before it
lose, and win once it joins them. -/
def IsPivotal (F : A → A → Prop) (f : A) : Prop :=
  ¬VTWins (fun x => F x f) ∧ VTWins (fun x => F x f ∨ x = f)

/-- The instance is well formed: finite, with a linear order, and with
exactly one focus, a player. -/
def VTWellFormed (A : Type) [Language.voting.Structure A] : Prop :=
  Finite A ∧ IsLinOrd (VTLe (A := A)) ∧
    ∃ f : A, VTFocus f ∧ VTPlayer f ∧ ∀ g, VTFocus g → g = f

/-- An ordering counted by the problem: the instance is well formed, and the
focus is pivotal in the ordering. -/
def ShapleyOrder (A : Type) [Language.voting.Structure A] (F : A → A → Prop) : Prop :=
  VTWellFormed A ∧ IsPlayerOrder F ∧ ∀ f, VTFocus f → IsPivotal F f

end Game

section Iso

variable {A B : Type} [Language.voting.Structure A] [Language.voting.Structure B]

/-- The relation `F`, carried along a bijection. -/
def transportRel (e : A ≃ B) (F : A → A → Prop) : B → B → Prop :=
  fun b b' => F (e.symm b) (e.symm b')

theorem shapleyOrder_of_iso (e : A ≃[Language.voting] B) {F : A → A → Prop}
    (h : ShapleyOrder A F) : ShapleyOrder B (transportRel e.toEquiv F) := by
  obtain ⟨⟨hfin, hlin, f, hff, hfp, hfu⟩, ⟨hpl, hirr, htr, htot⟩, hpiv⟩ := h
  have hle : ∀ a a' : A, VTLe a a' ↔ VTLe (e a) (e a') := fun a a' =>
    relMap_equiv₂ e vtLe a a'
  have hposn : ∀ a : A, VTPosn a ↔ VTPosn (e a) := fun a => relMap_equiv₁ e vtPosn a
  have hplayer : ∀ a : A, VTPlayer a ↔ VTPlayer (e a) := fun a => relMap_equiv₁ e vtPlayer a
  have hfocus : ∀ a : A, VTFocus a ↔ VTFocus (e a) := fun a => relMap_equiv₁ e vtFocus a
  have hquota : ∀ a : A, VTQuota a ↔ VTQuota (e a) := fun a => relMap_equiv₁ e vtQuota a
  have hbit : ∀ a a' : A, VTBit a a' ↔ VTBit (e a) (e a') := fun a a' =>
    relMap_equiv₂ e vtBit a a'
  have hw : ∀ a : A, VTWeight a = VTWeight (e a) := fun a =>
    binNum_equiv e.toEquiv hle hposn (hbit a)
  have hq : VTQuotaVal A = VTQuotaVal B := binNum_equiv e.toEquiv hle hposn hquota
  have hsymm : ∀ b : B, e (e.toEquiv.symm b) = b := fun b => e.toEquiv.apply_symm_apply b
  have hsymm' : ∀ a : A, e.toEquiv.symm (e a) = a := fun a => e.toEquiv.symm_apply_apply a
  have hplayer' : ∀ b : B, VTPlayer b ↔ VTPlayer (e.toEquiv.symm b) := fun b => by
    rw [hplayer (e.toEquiv.symm b), hsymm b]
  have hfocus' : ∀ b : B, VTFocus b ↔ VTFocus (e.toEquiv.symm b) := fun b => by
    rw [hfocus (e.toEquiv.symm b), hsymm b]
  -- a total weight is carried along the equivalence
  have hsum : ∀ S : A → Prop, VTSum S = VTSum (fun b => S (e.toEquiv.symm b)) := by
    intro S
    refine finsum_mem_eq_of_bijOn e.toEquiv ?_ fun a _ => hw a
    refine ⟨fun a ha => ?_, e.toEquiv.injective.injOn,
      fun b hb => ⟨e.toEquiv.symm b, ⟨(hplayer' b).mp hb.1, hb.2⟩, hsymm b⟩⟩
    exact ⟨(hplayer a).mp ha.1, by simpa [hsymm'] using ha.2⟩
  have hwins : ∀ S : A → Prop, VTWins S ↔ VTWins (fun b => S (e.toEquiv.symm b)) := by
    intro S
    rw [VTWins, VTWins, hq, hsum]
  refine ⟨⟨e.toEquiv.finite_iff.mp hfin, IsLinOrd.of_equiv e.toEquiv hle hlin, e f,
    (hfocus f).mp hff, (hplayer f).mp hfp, fun g hg => ?_⟩, ⟨fun x y hxy => ?_,
    fun x => hirr _, fun x y z => htr _ _ _, fun x y hx hy => ?_⟩, fun g hg => ?_⟩
  · rw [← hfu _ ((hfocus' g).mp hg), hsymm g]
  · exact ⟨(hplayer' x).mpr (hpl _ _ hxy).1, (hplayer' y).mpr (hpl _ _ hxy).2⟩
  · rcases htot _ _ ((hplayer' x).mp hx) ((hplayer' y).mp hy) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (e.toEquiv.symm.injective h))
  · obtain ⟨h₁, h₂⟩ := hpiv _ ((hfocus' g).mp hg)
    refine ⟨fun h => h₁ ((hwins _).mpr h), ?_⟩
    refine (iff_of_eq (congrArg VTWins (funext fun x => ?_))).mp ((hwins _).mp h₂)
    simp only [transportRel, eq_iff_iff]
    exact or_congr Iff.rfl ⟨fun h => e.toEquiv.symm.injective h, fun h => by rw [h]⟩

/-- The orderings counted at `A` and at an isomorphic `B` correspond. -/
noncomputable def shapleyOrderEquiv (e : A ≃[Language.voting] B) :
    {F : A → A → Prop // ShapleyOrder A F} ≃ {F : B → B → Prop // ShapleyOrder B F} where
  toFun F := ⟨transportRel e.toEquiv F.val, shapleyOrder_of_iso e F.property⟩
  invFun F := ⟨transportRel e.symm.toEquiv F.val, shapleyOrder_of_iso e.symm F.property⟩
  left_inv F := Subtype.ext (funext fun a => funext fun a' => by
    change F.val (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv a')) = F.val a a'
    simp)
  right_inv F := Subtype.ext (funext fun b => funext fun b' => by
    change F.val (e.toEquiv (e.toEquiv.symm b)) (e.toEquiv (e.toEquiv.symm b')) = F.val b b'
    simp)

end Iso

/-- **#Shapley–Shubik**: the number of orderings of the players of a weighted
voting game in which the focus is pivotal, i.e., `n !` times its
Shapley–Shubik index. The weights and the quota are written in *binary*. -/
noncomputable def SharpShapleyShubik : CountingProblem Language.voting where
  Count := fun A inst => Nat.card {F : A → A → Prop // @ShapleyOrder A inst F}
  iso_invariant := fun e => Nat.card_congr (shapleyOrderEquiv e)

theorem sharpShapleyShubik_apply (A : Type) [Language.voting.Structure A] :
    SharpShapleyShubik A = Nat.card {F : A → A → Prop // ShapleyOrder A F} :=
  rfl

end DescriptiveComplexity
