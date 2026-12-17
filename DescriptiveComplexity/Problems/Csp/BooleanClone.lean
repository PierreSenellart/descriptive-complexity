/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Polymorphism

/-!
# Boolean templates without Schaefer's polymorphisms

Schaefer's six operations on `Bool` (`DescriptiveComplexity.SchaeferOp`): the
two constants, conjunction, disjunction, majority, and minority. A Boolean
template having none of them as a polymorphism
(`DescriptiveComplexity.SchaeferTractable` fails) has only projections and
negated projections as polymorphisms
(`DescriptiveComplexity.eq_proj_or_neg_of_not_schaeferTractable`), the part of
Post's classification of Boolean clones that Schaefer's theorem needs. The
proof follows [Chen 2006][chen2006rendezvous]; the finitely many arguments of
a polymorphism are an arbitrary finite type rather than an initial segment.

* The **diagonal** `b ↦ f(b, …, b)` of a polymorphism is a unary
  polymorphism, so it is not constant, and composing with it makes `f`
  idempotent.
* An idempotent polymorphism `h` is **self-dual**: its binary minor on a set
  `S` and its complement is idempotent, and is neither conjunction nor
  disjunction, so it is a projection.
* Its **ternary minors** are idempotent and self-dual, hence determined by
  their values at the three unit vectors; all three false is majority, all
  three true is minority, and two true give majority by one composition. So
  exactly one is true.
* That makes the sets on which `h` is true an ultrafilter, principal on a
  finite set: `h` is a projection.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Schaefer's six operations -/

namespace SchaeferOp

/-- The constant operation `b`, unary. -/
def const (b : Bool) : (Fin 1 → Bool) → Bool := fun _ => b

/-- Conjunction. -/
def and2 : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1

/-- Disjunction. -/
def or2 : (Fin 2 → Bool) → Bool := fun x => x 0 || x 1

/-- Majority. -/
def maj3 : (Fin 3 → Bool) → Bool := fun x => x 0 && x 1 || x 0 && x 2 || x 1 && x 2

/-- Minority, the sum modulo two. -/
def min3 : (Fin 3 → Bool) → Bool := fun x => xor (xor (x 0) (x 1)) (x 2)

end SchaeferOp

open SchaeferOp

variable {L : Language.{0, 0}} (B : L.Structure Bool)

/-- **Schaefer's tractability condition**: the Boolean template has one of the
six operations as a polymorphism. -/
def SchaeferTractable : Prop :=
  IsPolymorphism (L := L) Bool (const false) ∨ IsPolymorphism (L := L) Bool (const true) ∨
    IsPolymorphism (L := L) Bool and2 ∨ IsPolymorphism (L := L) Bool or2 ∨
    IsPolymorphism (L := L) Bool maj3 ∨ IsPolymorphism (L := L) Bool min3

namespace BoolClone

/-! ### Ternary idempotent self-dual operations -/

/-- The unit vector at `k`. -/
def unit {ι : Type} [DecidableEq ι] (k : ι) : ι → Bool := fun i => decide (i = k)

/-- The idempotent self-dual ternary operation with values `a` at the unit
vectors. -/
def tab (a : Fin 3 → Bool) (x : Fin 3 → Bool) : Bool :=
  if x 0 = x 1 ∧ x 1 = x 2 then x 0
  else
    let k : Fin 3 := if x 1 = x 2 then 0 else if x 0 = x 2 then 1 else 2
    xor (!x k) (a k)

theorem cases3 (x : Fin 3 → Bool) :
    x = (fun _ => x 0) ∨ ∃ k s, x = fun i => xor s (unit k i) := by
  revert x
  decide

theorem tab_const (a : Fin 3 → Bool) (b : Bool) : tab a (fun _ => b) = b := by
  simp [tab]

theorem tab_unit (a : Fin 3 → Bool) (k : Fin 3) (s : Bool) :
    tab a (fun i => xor s (unit k i)) = xor s (a k) := by
  revert a k s
  decide

/-- What a table can be: exactly one unit vector is true, or it is majority,
or minority, or it gives majority by substituting it into one of its own
arguments. -/
theorem tab_cases (a : Fin 3 → Bool) :
    (∃ k : Fin 3, ∀ k', a k' = decide (k' = k)) ∨ tab a = maj3 ∨ tab a = min3 ∨
      ∃ k₀ : Fin 3, ∀ x, tab a (fun k => if k = k₀ then tab a x else x k) = maj3 x := by
  revert a
  decide

variable {B}

theorem eq_tab {t : (Fin 3 → Bool) → Bool} (hid : ∀ b, t (fun _ => b) = b)
    (hsd : ∀ x, t (fun i => !x i) = !t x) : t = tab fun k => t (unit k) := by
  funext x
  rcases cases3 x with hx | ⟨k, s, rfl⟩
  · rw [hx, hid, tab_const]
  · rw [tab_unit]
    cases s
    · simp
    · have := hsd (unit k)
      simp only [Bool.true_xor] at this ⊢
      exact this

/-- An idempotent self-dual ternary polymorphism, when the template has
neither majority nor minority, is true at exactly one unit vector. -/
theorem exactlyOne {t : (Fin 3 → Bool) → Bool} (ht : IsPolymorphism (L := L) Bool t)
    (hid : ∀ b, t (fun _ => b) = b) (hsd : ∀ x, t (fun i => !x i) = !t x)
    (hmaj : ¬IsPolymorphism (L := L) Bool maj3) (hmin : ¬IsPolymorphism (L := L) Bool min3) :
    ∃ k : Fin 3, ∀ k', t (unit k') = decide (k' = k) := by
  have heq := eq_tab hid hsd
  rcases tab_cases fun k => t (unit k) with h | h | h | ⟨k₀, h⟩
  · exact h
  · exact absurd (h ▸ heq ▸ ht) hmaj
  · exact absurd (h ▸ heq ▸ ht) hmin
  · refine absurd ?_ hmaj
    have hc := ht.comp (g := fun k => if k = k₀ then t else fun x => x k) fun k => by
      by_cases hk : k = k₀
      · simpa [hk] using ht
      · simpa [hk] using isPolymorphism_proj (L := L) (B := Bool) k
    have : (fun x => t fun k => (if k = k₀ then t else fun x => x k) x) = maj3 := by
      funext x
      rw [← h x, ← heq]
      congr 1
      funext k
      split_ifs <;> rfl
    exact this ▸ hc

/-! ### Idempotent polymorphisms are projections -/

variable {ι : Type} [Finite ι] {h : (ι → Bool) → Bool}

omit [Finite ι] in
theorem selfDual (hand : ¬IsPolymorphism (L := L) Bool and2)
    (hor : ¬IsPolymorphism (L := L) Bool or2) (hh : IsPolymorphism (L := L) Bool h)
    (hid : ∀ b, h (fun _ => b) = b) (x : ι → Bool) : h (fun i => !x i) = !h x := by
  let p : ι → Fin 2 := fun i => if x i then 0 else 1
  have hb := hh.minor p
  have h10 : h ((![true, false] : Fin 2 → Bool) ∘ p) = h x := by
    congr 1; funext i; simp only [Function.comp, p]; cases x i <;> rfl
  have h01 : h ((![false, true] : Fin 2 → Bool) ∘ p) = h fun i => !x i := by
    congr 1; funext i; simp only [Function.comp, p]; cases x i <;> rfl
  have hcst : ∀ b, h ((fun _ => b : Fin 2 → Bool) ∘ p) = b := fun b => hid b
  have hv : ∀ v : Fin 2 → Bool, v = (fun _ => v 0) ∨ v = ![true, false] ∨ v = ![false, true] := by
    decide
  cases hx : h x <;> cases hnx : h fun i => !x i
  · refine absurd ?_ hand
    convert hb using 1
    funext v
    rcases hv v with e | e | e <;> rw [e]
    · rw [hcst]; simp [and2]
    · rw [h10, hx]; rfl
    · rw [h01, hnx]; rfl
  · rfl
  · rfl
  · refine absurd ?_ hor
    convert hb using 1
    funext v
    rcases hv v with e | e | e <;> rw [e]
    · rw [hcst]; simp [or2]
    · rw [h10, hx]; rfl
    · rw [h01, hnx]; rfl

omit [Finite ι] in
/-- The ternary minors of an idempotent polymorphism: for every map of the
arguments to three blocks, the polymorphism is true on exactly one block. -/
theorem exactlyOne_minor (hS : ¬SchaeferTractable B) (hh : IsPolymorphism (L := L) Bool h)
    (hid : ∀ b, h (fun _ => b) = b) (p : ι → Fin 3) :
    ∃ k : Fin 3, ∀ k', h (fun i => decide (p i = k')) = decide (k' = k) := by
  simp only [SchaeferTractable, not_or] at hS
  obtain ⟨-, -, hand, hor, hmaj, hmin⟩ := hS
  exact exactlyOne (hh.minor p) (fun b => hid b)
    (fun x => selfDual hand hor hh hid (x ∘ p)) hmaj hmin

omit [Finite ι] in
theorem true_of_unit (hS : ¬SchaeferTractable B) (hh : IsPolymorphism (L := L) Bool h)
    (hid : ∀ b, h (fun _ => b) = b) [DecidableEq ι] {i : ι} (hi : h (unit i) = true)
    {x : ι → Bool} (hx : x i = true) : h x = true := by
  have hS' := hS
  simp only [SchaeferTractable, not_or] at hS'
  obtain ⟨-, -, hand, hor, -, -⟩ := hS'
  let p : ι → Fin 3 := fun j => if j = i then 0 else if x j then 1 else 2
  obtain ⟨k, hk⟩ := exactlyOne_minor hS hh hid p
  have e0 : (fun j => decide (p j = 0)) = unit i := by
    funext j; by_cases hj : j = i <;> simp [p, unit, hj]; cases x j <;> simp
  have e2 : (fun j => decide (p j = 2)) = fun j => !x j := by
    funext j; by_cases hj : j = i
    · subst hj; simp [p, hx]
    · simp [p, hj]
  have hk0 := hk 0
  rw [e0, hi] at hk0
  have hk2 := hk 2
  rw [e2, selfDual hand hor hh hid] at hk2
  have : k = 0 := by simpa [eq_comm] using hk0
  subst this
  simpa using hk2

theorem exists_unit (hS : ¬SchaeferTractable B) (hh : IsPolymorphism (L := L) Bool h)
    (hid : ∀ b, h (fun _ => b) = b) [DecidableEq ι] :
    ∃ i, h (unit i) = true := by
  let := Fintype.ofFinite ι
  suffices ∀ (n : ℕ) (s : Finset ι), s.card = n → h (fun j => decide (j ∈ s)) = true →
      ∃ i, h (unit i) = true from
    this _ Finset.univ rfl (by simpa using hid true)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hsT
    obtain ⟨i₀, hi₀⟩ : s.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      simp [hid] at hsT
    let p : ι → Fin 3 := fun j => if j = i₀ then 0 else if j ∈ s then 1 else 2
    obtain ⟨k, hk⟩ := exactlyOne_minor hS hh hid p
    have e0 : (fun j => decide (p j = 0)) = unit i₀ := by
      funext j; by_cases hj : j = i₀ <;> simp [p, unit, hj]; split_ifs <;> simp
    have e1 : (fun j => decide (p j = 1)) = fun j => decide (j ∈ s.erase i₀) := by
      funext j; by_cases hj : j = i₀ <;> simp [p, hj]
    have e2 : (fun j => decide (p j = 2)) = fun j => !decide (j ∈ s) := by
      funext j; by_cases hj : j = i₀
      · subst hj; simp [p, hi₀]
      · simp [p, hj]
    have hS' := hS
    simp only [SchaeferTractable, not_or] at hS'
    obtain ⟨-, -, hand, hor, -, -⟩ := hS'
    have hk2 := hk 2
    rw [e2, selfDual hand hor hh hid, hsT] at hk2
    have key : ∀ k : Fin 3, (!true) = decide (2 = k) → k = 0 ∨ k = 1 := by decide
    obtain rfl | rfl := key k hk2
    · exact ⟨i₀, by simpa [e0] using hk 0⟩
    · have hk1 := hk 1
      rw [e1] at hk1
      exact ih _ (by rw [← hs]; exact Finset.card_erase_lt_of_mem hi₀) _ rfl (by simpa using hk1)

/-- **Idempotent polymorphisms are projections** when the Boolean template has
none of Schaefer's polymorphisms. -/
theorem eq_proj (hS : ¬SchaeferTractable B) (hh : IsPolymorphism (L := L) Bool h)
    (hid : ∀ b, h (fun _ => b) = b) : ∃ i, ∀ x, h x = x i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := exists_unit hS hh hid
  refine ⟨i, fun x => ?_⟩
  cases hx : x i
  · have hS' := hS
    simp only [SchaeferTractable, not_or] at hS'
    obtain ⟨-, -, hand, hor, -, -⟩ := hS'
    have := true_of_unit hS hh hid hi (x := fun j => !x j) (by simp [hx])
    rw [selfDual hand hor hh hid] at this
    simpa using this
  · exact true_of_unit hS hh hid hi hx

end BoolClone

open BoolClone in
/-- **A Boolean template with none of Schaefer's six polymorphisms has only
projections and negated projections as polymorphisms.** -/
theorem eq_proj_or_neg_of_not_schaeferTractable (hS : ¬SchaeferTractable B) {ι : Type}
    [Finite ι] {f : (ι → Bool) → Bool} (hf : IsPolymorphism (L := L) Bool f) :
    ∃ i, (∀ x, f x = x i) ∨ ∀ x, f x = !x i := by
  have hS' := hS
  simp only [SchaeferTractable, not_or] at hS'
  obtain ⟨h0, h1, -, -, -, -⟩ := hS'
  have hg := hf.minor fun _ : ι => (0 : Fin 1)
  have hu : f (fun _ => false) ≠ f (fun _ => true) := by
    intro hc
    cases hc' : f fun _ => false
    · exact h0 (by convert hg using 1; funext v; cases hv : v 0 <;> simp [const, ← hc, hc', hv,
        Function.comp_def])
    · exact h1 (by convert hg using 1; funext v; cases hv : v 0 <;> simp [const, ← hc, hc', hv,
        Function.comp_def])
  cases hf0 : f fun _ => false
  · have hf1 : f (fun _ => true) = true := by
      cases h : f fun _ => true
      · exact absurd (hf0.trans h.symm) hu
      · rfl
    obtain ⟨i, hi⟩ := eq_proj hS hf fun b => by cases b <;> assumption
    exact ⟨i, Or.inl hi⟩
  · have hf1 : f (fun _ => true) = false := by
      cases h : f fun _ => true
      · rfl
      · exact absurd (hf0.trans h.symm) hu
    have hc := hf.comp (g := fun _ : ι => f) fun _ => hf
    obtain ⟨i, hi⟩ := eq_proj hS hc fun b => by cases b <;> simp [hf0, hf1]
    refine ⟨i, Or.inr fun x => ?_⟩
    have := hi x
    cases hx : f x <;> simp_all

end DescriptiveComplexity
