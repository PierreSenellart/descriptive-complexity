/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.LinearExtensions.Count
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The star relation, and its linear extensions modulo a prime

The **star relation** of a relation `R` on `A`
(`DescriptiveComplexity.starRel`) has a *top* for every point of `A` and a
block of *lower* points for every point `x` of `A`, each of them below the top
of `x` and the tops of the `R`-successors of `x`. It has height two
(`DescriptiveComplexity.heightTwo_starRel`), and with blocks of `p - 1` points,
`p` a prime, it has `(p - 1) ^ n` times as many linear extensions as `R`
modulo `p`, where `n` is the number of points of `A`
(`DescriptiveComplexity.leCount_starRel_modEq`).

## The proof

When `R` has a loop neither relation has a linear extension. Otherwise the
linear extensions of the star relation are sorted by the linear order `μ` they
induce on the tops (`DescriptiveComplexity.leCount_eq_finsum_restrict`), and
the claim is that the number of those inducing `μ` is `(p - 1) ^ n` modulo `p`
when `μ` contains `R`, and `0` modulo `p` otherwise.

Once `μ` is fixed and the pairs it implies are added, the relation is
*layered* (`DescriptiveComplexity.Layered`): a strict partial order in which
only the tops have points below them, and whose tops are linearly ordered. The
count of such a relation is computed from the greatest top downward. The
greatest top `z` is above every point, so it can be removed
(`DescriptiveComplexity.leCountOn_eq_of_greatest`); the lower points that were
below `z` only are then isolated, and removing them divides the count by the
number of ways of inserting them one at a time
(`DescriptiveComplexity.leCountOn_eq_mul_prod_of_isolated`), a product of
consecutive integers. What is left is the set of the points below the next
top, of the same shape.

Write `q = p - 1`, and suppose that the number of lower points below a top is
a multiple of `q`, and at least `q` times the number of tops that are at most
it; the set is *exact* (`DescriptiveComplexity.LayeredExact`) when these lower
bounds are all attained. Then the count is `q ^ t` modulo `p` on an exact set
with `t` tops, and `0` on the others (`DescriptiveComplexity.Layered.leCountOn_modEq`).
Indeed, as long as the set that is left is exact it has `p * r` points, `r`
being its number of tops, and `q * c` isolated points are inserted in it with
`c ≥ 1`: for `c = 1` the product is `(p - 1)!` modulo `p`, which is `p - 1` by
Wilson's theorem, and for `c ≥ 2` it has the factor `p * r + p`.

In the star relation the lower bounds hold because the block of `x` is below
the top of `x`, and they are all attained exactly when no block is below a top
that `μ` does not put at or above its own, i.e., when `μ` contains `R`.
-/

@[expose] public section

namespace DescriptiveComplexity

/-! ### Linear extensions on a part -/

section Part

variable {T : Type}

/-- The number of linear extensions of the restriction of a relation to a set. -/
noncomputable def leCountOn (S : T → T → Prop) (P : Set T) : ℕ :=
  leCount fun a b : P => S a b

/-- A set with one of its points removed, plus a new point, is the set. -/
private noncomputable def optDiffEquiv (P : Set T) {b : T} (hb : b ∈ P) :
    Option ↥(P \ {b}) ≃ P where
  toFun
    | none => ⟨b, hb⟩
    | some a => ⟨a.val, a.property.1⟩
  invFun a := open Classical in if h : a.val = b then none else some ⟨a.val, a.property, h⟩
  left_inv := by
    rintro (_ | ⟨a, ha, hne⟩)
    · simp
    · have : a ≠ b := hne
      simp [this]
  right_inv := by
    rintro ⟨a, ha⟩
    by_cases h : a = b
    · subst h
      simp
    · simp [h]

/-- The number of linear extensions on the whole type. -/
theorem leCountOn_univ (S : T → T → Prop) : leCountOn S Set.univ = leCount S :=
  leCount_congr (Equiv.Set.univ T) fun _ _ => Iff.rfl

/-- The empty set has one linear extension. -/
theorem leCountOn_of_eq_empty (S : T → T → Prop) {P : Set T} (h : P = ∅) :
    leCountOn S P = 1 := by
  subst h
  have heq : (fun a b : (∅ : Set T) => S a b) = fun _ _ => False := by
    funext a
    exact a.property.elim
  rw [leCountOn, heq, leCount_false]
  simp

/-- **Removing an isolated point** divides the number of linear extensions by
the number of points. -/
theorem leCountOn_eq_mul_of_isolated [Finite T] (S : T → T → Prop) {P : Set T} {b : T}
    (hb : b ∈ P) (h : ∀ a ∈ P, ¬S a b ∧ ¬S b a) :
    leCountOn S P = P.ncard * leCountOn S (P \ {b}) := by
  have h₁ : leCount (optIsolated fun a c : ↥(P \ {b}) => S a c) = leCountOn S P := by
    refine leCount_congr (optDiffEquiv P hb) ?_
    rintro (_ | a) (_ | c)
    · exact ⟨fun h' => h'.elim, fun h' => (h b hb).1 h'⟩
    · exact ⟨fun h' => h'.elim, fun h' => (h c c.property.1).2 h'⟩
    · exact ⟨fun h' => h'.elim, fun h' => (h a a.property.1).1 h'⟩
    · exact Iff.rfl
  rw [← h₁, leCount_optIsolated, Nat.card_coe_set_eq,
    Set.ncard_sdiff_singleton_add_one hb, leCountOn]

/-- The relation `S` with a new point above every point. -/
private def optTop (S : T → T → Prop) : Option T → Option T → Prop
  | some a, some b => S a b
  | some _, none => True
  | none, _ => False

private theorem isLinExt_optTop {S F : T → T → Prop} (hF : IsLinExt S F) :
    IsLinExt (optTop S) (optTop F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | a)
    · exact id
    · exact hF.1 a
  · rintro (_ | a) (_ | b) (_ | c) h₁ h₂
    · exact h₁
    · exact h₁.elim
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · exact h₂.elim
    · exact trivial
    · exact hF.2.1 a b c h₁ h₂
  · rintro (_ | a) (_ | b)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl trivial)
    · exact Or.inl trivial
    · rcases hF.2.2.1 a b with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (congrArg some h))
  · rintro (_ | a) (_ | b) h
    · exact h
    · exact h.elim
    · exact trivial
    · exact hF.2.2.2 a b h

private theorem leCount_optTop (S : T → T → Prop) : leCount (optTop S) = leCount S := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun F : {F : T → T → Prop // IsLinExt S F} =>
      (⟨optTop F.val, isLinExt_optTop F.property⟩ : {G // IsLinExt (optTop S) G})) ⟨?_, ?_⟩)).symm
  · rintro ⟨F, hF⟩ ⟨F', hF'⟩ h
    refine Subtype.ext ?_
    funext a b
    exact congrFun (congrFun (Subtype.ext_iff.mp h) (some a)) (some b)
  · rintro ⟨G, hG⟩
    refine ⟨⟨fun a b => G (some a) (some b),
      hG.comap (Option.some_injective T) fun _ _ h => h⟩, Subtype.ext ?_⟩
    funext x y
    rcases x with _ | a <;> rcases y with _ | b
    · exact propext ⟨fun h => h.elim, fun h => hG.1 none h⟩
    · exact propext ⟨fun h => h.elim,
        fun h => hG.asymm h (hG.2.2.2 (some b) none trivial)⟩
    · exact propext ⟨fun _ => hG.2.2.2 (some a) none trivial, fun _ => trivial⟩
    · rfl

/-- **Removing a greatest point** does not change the number of linear
extensions. -/
theorem leCountOn_eq_of_greatest (S : T → T → Prop) {P : Set T} {z : T} (hz : z ∈ P)
    (h₁ : ∀ a ∈ P, a ≠ z → S a z) (h₂ : ∀ a ∈ P, ¬S z a) :
    leCountOn S P = leCountOn S (P \ {z}) := by
  rw [leCountOn, leCountOn, ← leCount_optTop fun a b : ↥(P \ {z}) => S a b]
  refine (leCount_congr (optDiffEquiv P hz) ?_).symm
  rintro (_ | a) (_ | c)
  · exact ⟨fun h' => h'.elim, fun h' => h₂ z hz h'⟩
  · exact ⟨fun h' => h'.elim, fun h' => h₂ c c.property.1 h'⟩
  · exact ⟨fun _ => h₁ a a.property.1 a.property.2, fun _ => trivial⟩
  · exact Iff.rfl

/-- **Removing a set of isolated points** divides the number of linear
extensions by the number of ways of inserting them one at a time. -/
theorem leCountOn_eq_mul_prod_of_isolated [Finite T] (S : T → T → Prop) {P I : Set T}
    (hI : I ⊆ P) (h : ∀ b ∈ I, ∀ a ∈ P, ¬S a b ∧ ¬S b a) :
    leCountOn S P =
      leCountOn S (P \ I) * ∏ j ∈ Finset.range I.ncard, ((P \ I).ncard + j + 1) := by
  classical
  have key : ∀ (J : Finset T) (P : Set T), (J : Set T) ⊆ P →
      (∀ b ∈ J, ∀ a ∈ P, ¬S a b ∧ ¬S b a) → leCountOn S P =
        leCountOn S (P \ J) * ∏ j ∈ Finset.range J.card, ((P \ (J : Set T)).ncard + j + 1) := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro P _ _; simp
    | insert b J hb ih =>
      intro P hJ hiso
      have hbP : b ∈ P := hJ (by simp)
      have hsub : (J : Set T) ⊆ P \ {b} := fun a ha =>
        ⟨hJ (by simp [Finset.mem_coe.mp ha]), fun hab => hb (hab ▸ Finset.mem_coe.mp ha)⟩
      have hset : (P \ {b}) \ (J : Set T) = P \ ((insert b J : Finset T) : Set T) := by
        rw [Set.sdiff_sdiff, Finset.coe_insert, Set.singleton_union]
      have hcard : P.ncard = (P \ ((insert b J : Finset T) : Set T)).ncard + J.card + 1 := by
        rw [← Set.ncard_sdiff_add_ncard_of_subset hJ, Set.ncard_coe_finset,
          Finset.card_insert_of_notMem hb]
        rfl
      rw [leCountOn_eq_mul_of_isolated S hbP (hiso b (by simp)),
        ih (P \ {b}) hsub fun c hc a ha => hiso c (by simp [hc]) a ha.1, hset,
        Finset.card_insert_of_notMem hb, Finset.prod_range_succ, hcard]
      ring
  have := key I.toFinite.toFinset P (by simpa using hI) (by simpa using h)
  rwa [Set.Finite.coe_toFinset, ← Set.ncard_eq_toFinset_card I] at this

end Part

/-! ### Layered relations -/

section Layered

variable {T : Type} {S : T → T → Prop} {Top : T → Prop}

/-- A relation is **layered** over a set of *tops* when it is a strict partial
order in which only tops have points below them, and which orders the tops
linearly. -/
structure Layered (S : T → T → Prop) (Top : T → Prop) : Prop where
  /-- Only tops have points below them. -/
  top : ∀ a b, S a b → Top b
  /-- The relation is irreflexive. -/
  irrefl : ∀ a, ¬S a a
  /-- The relation is transitive. -/
  trans : ∀ a b c, S a b → S b c → S a c
  /-- The tops are linearly ordered. -/
  total : ∀ a b, Top a → Top b → S a b ∨ S b a ∨ a = b

/-- The tops below a point. -/
def topsBelow (S : T → T → Prop) (Top : T → Prop) (k : T) : Set T :=
  {a | Top a ∧ S a k}

/-- The lower points, i.e., those that are not tops, below a point. -/
def lowBelow (S : T → T → Prop) (Top : T → Prop) (k : T) : Set T :=
  {a | ¬Top a ∧ S a k}

/-- A set is **exact** for `q` when every top in it has exactly `q` lower points
below it for each top that is at most it. -/
def LayeredExact (S : T → T → Prop) (Top : T → Prop) (q : ℕ) (P : Set T) : Prop :=
  ∀ k ∈ P, Top k → (lowBelow S Top k).ncard = q * ((topsBelow S Top k).ncard + 1)

private theorem Layered.exists_greatest [Finite T] (L : Layered S Top) {P : Set T}
    (h : ∃ k ∈ P, Top k) : ∃ z ∈ P, Top z ∧ ∀ k ∈ P, Top k → k = z ∨ S k z := by
  have : IsTrans T fun a b => S b a := ⟨fun a b c h₁ h₂ => L.trans c b a h₂ h₁⟩
  have : Std.Irrefl fun a b : T => S b a := ⟨L.irrefl⟩
  obtain ⟨k, hk⟩ := h
  obtain ⟨z, hz, hmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl fun a b => S b a).has_min {k | k ∈ P ∧ Top k}
      ⟨k, hk⟩
  refine ⟨z, hz.1, hz.2, fun k hk hk' => ?_⟩
  rcases L.total k z hk' hz.2 with h | h | h
  · exact Or.inr h
  · exact absurd h (hmin k ⟨hk, hk'⟩)
  · exact Or.inl h

private theorem tops_eq_insert {P : Set T}
    (hD : ∀ a k, k ∈ P → S a k → a ∈ P) {z : T} (hz : z ∈ P) (hzt : Top z)
    (hmax : ∀ k ∈ P, Top k → k = z ∨ S k z) :
    {k | k ∈ P ∧ Top k} = insert z (topsBelow S Top z) := by
  ext a
  constructor
  · rintro ⟨ha, ht⟩
    exact (hmax a ha ht).imp_right fun h => ⟨ht, h⟩
  · rintro (h | ⟨ht, h⟩)
    · rw [h]
      exact ⟨hz, hzt⟩
    · exact ⟨hD a z hz h, ht⟩

private theorem Layered.lows_eq (L : Layered S Top) {P : Set T}
    (hD : ∀ a k, k ∈ P → S a k → a ∈ P) (hE : ∀ b ∈ P, ¬Top b → ∃ k ∈ P, S b k) {z : T}
    (hz : z ∈ P) (hmax : ∀ k ∈ P, Top k → k = z ∨ S k z) :
    {b | b ∈ P ∧ ¬Top b} = lowBelow S Top z := by
  ext b
  constructor
  · rintro ⟨hb, hnt⟩
    obtain ⟨k, hk, hbk⟩ := hE b hb hnt
    refine ⟨hnt, ?_⟩
    rcases hmax k hk (L.top _ _ hbk) with h | h
    · rw [← h]
      exact hbk
    · exact L.trans _ _ _ hbk h
  · rintro ⟨hnt, h⟩
    exact ⟨hD b z hz h, hnt⟩

private theorem Layered.ncard_lows [Finite T] (L : Layered S Top) {q : ℕ} {P : Set T}
    (hD : ∀ a k, k ∈ P → S a k → a ∈ P) (hE : ∀ b ∈ P, ¬Top b → ∃ k ∈ P, S b k)
    (hex : LayeredExact S Top q P) :
    {b | b ∈ P ∧ ¬Top b}.ncard = q * {k | k ∈ P ∧ Top k}.ncard := by
  by_cases h : ∃ k ∈ P, Top k
  · obtain ⟨z, hz, hzt, hmax⟩ := L.exists_greatest h
    rw [L.lows_eq hD hE hz hmax, tops_eq_insert hD hz hzt hmax,
      Set.ncard_insert_of_notMem fun h : z ∈ topsBelow S Top z => L.irrefl z h.2, hex z hz hzt]
  · have h₁ : {b | b ∈ P ∧ ¬Top b} = ∅ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hb, hnt⟩
      obtain ⟨k, hk, hbk⟩ := hE b hb hnt
      exact h ⟨k, hk, L.top _ _ hbk⟩
    have h₂ : {k | k ∈ P ∧ Top k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hk => h ⟨k, hk⟩
    rw [h₁, h₂]
    simp

private theorem factorial_modEq {q : ℕ} (hq : (q + 1).Prime) :
    q.factorial ≡ q [MOD q + 1] := by
  have : Fact (q + 1).Prime := ⟨hq⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have h₁ := ZMod.wilsons_lemma (p := q + 1)
  rw [Nat.add_sub_cancel] at h₁
  have h₂ : ((q : ℕ) : ZMod (q + 1)) + 1 = 0 := by
    have := ZMod.natCast_self (q + 1)
    push_cast at this
    exact this
  rw [h₁]
  exact (eq_neg_of_add_eq_zero_left h₂).symm

private theorem prod_modEq {q : ℕ} (hq : (q + 1).Prime) (r d : ℕ) :
    (d = 0 → ∏ j ∈ Finset.range (q + q * d), ((q + 1) * r + j + 1) ≡ q [MOD q + 1]) ∧
      (d ≠ 0 → ∏ j ∈ Finset.range (q + q * d), ((q + 1) * r + j + 1) ≡ 0 [MOD q + 1]) := by
  constructor
  · intro hd
    subst hd
    simp only [mul_zero, add_zero]
    refine (Nat.ModEq.prod (g := fun j => j + 1) fun j _ => ?_).trans ?_
    · rw [Nat.ModEq, add_assoc, Nat.mul_add_mod]
    · rw [Finset.prod_range_add_one_eq_factorial]
      exact factorial_modEq hq
  · intro hd
    have hq0 : 0 < q := by
      have := hq.two_le
      omega
    have hlt : q < q + q * d := Nat.lt_add_of_pos_right (Nat.mul_pos hq0 (Nat.pos_of_ne_zero hd))
    exact (Nat.modEq_zero_iff_dvd).2
      (dvd_trans ⟨r + 1, by ring⟩ (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hlt)))

/-- **The linear extensions of a layered relation, modulo a prime.** Let `S` be
layered, and let every top have below it a multiple of `q` lower points, at
least `q` for each top that is at most it. On a set `P` that is closed
downward and in which every lower point is below a top, with `n` tops, the
number of linear extensions of `S` is `q ^ n` modulo the prime `q + 1` when
`P` is exact, and `0` otherwise. -/
theorem Layered.leCountOn_modEq [Finite T] (L : Layered S Top) {q : ℕ} (hq : (q + 1).Prime)
    (hH : ∀ k, Top k → q * ((topsBelow S Top k).ncard + 1) ≤ (lowBelow S Top k).ncard)
    (hDv : ∀ k, Top k → q ∣ (lowBelow S Top k).ncard) :
    ∀ (n : ℕ) (P : Set T), {k | k ∈ P ∧ Top k}.ncard = n → (∀ a k, k ∈ P → S a k → a ∈ P) →
      (∀ b ∈ P, ¬Top b → ∃ k ∈ P, S b k) →
      (LayeredExact S Top q P → leCountOn S P ≡ q ^ n [MOD q + 1]) ∧
        (¬LayeredExact S Top q P → leCountOn S P ≡ 0 [MOD q + 1]) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hD hE
  by_cases h : ∃ k ∈ P, Top k
  swap
  · have hP : P = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      by_cases hat : Top a
      · exact h ⟨a, ha, hat⟩
      · obtain ⟨k, hk, hak⟩ := hE a ha hat
        exact h ⟨k, hk, L.top _ _ hak⟩
    have hn0 : n = 0 := by
      rw [← hn, hP]
      simp
    rw [leCountOn_of_eq_empty S hP, hn0]
    refine ⟨fun _ => by rw [pow_zero], fun hne => (hne ?_).elim⟩
    intro k hk
    rw [hP] at hk
    exact hk.elim
  obtain ⟨z, hz, hzt, hmax⟩ := L.exists_greatest h
  have hbelow : ∀ a ∈ P, a ≠ z → S a z := by
    intro a ha hne
    by_cases hat : Top a
    · exact (hmax a ha hat).resolve_left hne
    · obtain ⟨k, hk, hak⟩ := hE a ha hat
      rcases hmax k hk (L.top _ _ hak) with h' | h'
      · rw [← h']
        exact hak
      · exact L.trans _ _ _ hak h'
  have habove : ∀ a ∈ P, ¬S z a := by
    intro a ha hza
    by_cases hne : a = z
    · rw [hne] at hza
      exact L.irrefl z hza
    · exact L.irrefl z (L.trans _ _ _ hza (hbelow a ha hne))
  obtain ⟨I, hI⟩ : ∃ I : Set T, I = {b | ¬Top b ∧ S b z ∧ ∀ k, S b k → ¬S k z} := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Set T, P' = (P \ {z}) \ I := ⟨_, rfl⟩
  have hmem : ∀ a, a ∈ P' ↔ S a z ∧ (Top a ∨ ∃ k, S a k ∧ S k z) := by
    intro a
    rw [hP', hI]
    constructor
    · rintro ⟨⟨ha, hne⟩, hnI⟩
      have haz := hbelow a ha hne
      refine ⟨haz, ?_⟩
      by_contra hcon
      rw [not_or, not_exists] at hcon
      exact hnI ⟨hcon.1, haz, fun k hak hkz => hcon.2 k ⟨hak, hkz⟩⟩
    · rintro ⟨haz, hor⟩
      refine ⟨⟨hD a z hz haz, fun hne => ?_⟩, fun hin => ?_⟩
      · rw [Set.mem_singleton_iff.mp hne] at haz
        exact L.irrefl z haz
      · rcases hor with hat | ⟨k, hak, hkz⟩
        · exact hin.1 hat
        · exact hin.2.2 k hak hkz
  have hD' : ∀ a k, k ∈ P' → S a k → a ∈ P' := by
    intro a k hk hak
    have hkz := ((hmem k).1 hk).1
    exact (hmem a).2 ⟨L.trans _ _ _ hak hkz, Or.inr ⟨k, hak, hkz⟩⟩
  have hE' : ∀ b ∈ P', ¬Top b → ∃ k ∈ P', S b k := by
    intro b hb hbt
    obtain ⟨k, hbk, hkz⟩ := ((hmem b).1 hb).2.resolve_left hbt
    exact ⟨k, (hmem k).2 ⟨hkz, Or.inl (L.top _ _ hbk)⟩, hbk⟩
  have htops' : {k | k ∈ P' ∧ Top k} = topsBelow S Top z := by
    ext a
    exact ⟨fun ha => ⟨ha.2, ((hmem a).1 ha.1).1⟩,
      fun ha => ⟨(hmem a).2 ⟨ha.2, Or.inl ha.1⟩, ha.1⟩⟩
  have hn' : n = (topsBelow S Top z).ncard + 1 := by
    rw [← hn, tops_eq_insert hD hz hzt hmax,
      Set.ncard_insert_of_notMem fun h : z ∈ topsBelow S Top z => L.irrefl z h.2]
  have hlows : (lowBelow S Top z).ncard = {b | b ∈ P' ∧ ¬Top b}.ncard + I.ncard := by
    rw [← Set.ncard_union_eq]
    · congr 1
      ext b
      constructor
      · rintro ⟨hbt, hbz⟩
        by_cases hb : ∃ k, S b k ∧ S k z
        · exact Or.inl ⟨(hmem b).2 ⟨hbz, Or.inr hb⟩, hbt⟩
        · refine Or.inr ?_
          rw [hI]
          exact ⟨hbt, hbz, fun k hbk hkz => hb ⟨k, hbk, hkz⟩⟩
      · rintro (⟨hb, hbt⟩ | hb)
        · exact ⟨hbt, ((hmem b).1 hb).1⟩
        · rw [hI] at hb
          exact ⟨hb.1, hb.2.1⟩
    · rw [Set.disjoint_left]
      intro b hb hbI
      have := hb.1
      rw [hP'] at this
      exact this.2 hbI
  have hcard' : P'.ncard = (topsBelow S Top z).ncard + {b | b ∈ P' ∧ ¬Top b}.ncard := by
    rw [← htops', ← Set.ncard_union_eq]
    · congr 1
      ext a
      constructor
      · intro ha
        by_cases hat : Top a
        · exact Or.inl ⟨ha, hat⟩
        · exact Or.inr ⟨ha, hat⟩
      · rintro (ha | ha) <;> exact ha.1
    · rw [Set.disjoint_left]
      exact fun a ha ha' => ha'.2 ha.2
  have hpeel : leCountOn S P =
      leCountOn S P' * ∏ j ∈ Finset.range I.ncard, (P'.ncard + j + 1) := by
    rw [leCountOn_eq_of_greatest S hz hbelow habove, hP']
    refine leCountOn_eq_mul_prod_of_isolated S ?_ ?_
    · rw [hI]
      rintro b ⟨hbt, hbz, -⟩
      refine ⟨hD b z hz hbz, fun hne => hbt ?_⟩
      rw [Set.mem_singleton_iff.mp hne]
      exact hzt
    · rw [hI]
      rintro b ⟨hbt, hbz, hb⟩ a ⟨ha, hne⟩
      exact ⟨fun hab => hbt (L.top _ _ hab), fun hba => hb a hba (hbelow a ha hne)⟩
  have hex : LayeredExact S Top q P ↔ LayeredExact S Top q P' ∧
      (lowBelow S Top z).ncard = q * ((topsBelow S Top z).ncard + 1) := by
    constructor
    · refine fun hx => ⟨fun k hk hkt => hx k ?_ hkt, hx z hz hzt⟩
      rw [hP'] at hk
      exact hk.1.1
    · rintro ⟨hx, hxz⟩ k hk hkt
      rcases hmax k hk hkt with h' | h'
      · rw [h']
        exact hxz
      · exact hx k ((hmem k).2 ⟨h', Or.inl hkt⟩) hkt
  have hq0 : 0 < q := by
    have := hq.two_le
    omega
  obtain ⟨ih₁, ih₂⟩ :=
    ih (topsBelow S Top z).ncard (by omega) P' (by rw [htops']) hD' hE'
  by_cases hx' : LayeredExact S Top q P'
  swap
  · have h0 : leCountOn S P ≡ 0 [MOD q + 1] := by
      rw [hpeel]
      simpa using (ih₂ hx').mul_right _
    exact ⟨fun hx => absurd (hex.1 hx).1 hx', fun _ => h0⟩
  have hm := L.ncard_lows hD' hE' hx'
  rw [htops'] at hm
  obtain ⟨c, hc⟩ := hDv z hzt
  have hHz := hH z hzt
  obtain ⟨r, hr⟩ : ∃ r, r = (topsBelow S Top z).ncard := ⟨_, rfl⟩
  rw [← hr] at hm hHz hex hn' hcard' ih₁
  have hcr : r + 1 ≤ c := by
    rw [hc] at hHz
    exact Nat.le_of_mul_le_mul_left hHz hq0
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcr
  subst hd
  have hIc : I.ncard = q + q * d := by
    have : q * (r + 1 + d) = q * r + (q + q * d) := by ring
    omega
  have hPc : P'.ncard = (q + 1) * r := by
    rw [hcard', hm]
    ring
  rw [hpeel, hIc, hPc, hn']
  obtain ⟨hp₁, hp₂⟩ := prod_modEq hq r d
  constructor
  · intro hx
    have hd : d = 0 := by
      have h₁ := (hex.1 hx).2
      rw [hc] at h₁
      have := Nat.eq_of_mul_eq_mul_left hq0 h₁
      omega
    rw [pow_succ]
    exact (ih₁ hx').mul (hp₁ hd)
  · intro hx
    have hd : d ≠ 0 := by
      intro hd
      subst hd
      exact hx (hex.2 ⟨hx', by rw [hc, add_zero]⟩)
    simpa using Nat.ModEq.mul_left _ (hp₂ hd)

end Layered

/-! ### The star relation -/

section Star

variable {A Λ : Type}

/-- The **star relation** of `R`: over two sorts, a *top* `inl y` for every point `y`, and a
block of *lower* points `inr (x, l)` for every point `x`, each lower point of `x` being below
the top of `x` and the tops of the `R`-successors of `x`. When `R` has a loop every top is
moreover below every lower point, which leaves no linear extension. -/
def starRel (R : A → A → Prop) : A ⊕ A × Λ → A ⊕ A × Λ → Prop
  | .inr (x, _), .inl y => x = y ∨ R x y
  | .inl _, .inr _ => ∃ w, R w w
  | _, _ => False

/-- The star relation of a relation without loop has height two. -/
theorem heightTwo_starRel {R : A → A → Prop} (h : ∀ w, ¬R w w) :
    HeightTwo (starRel (Λ := Λ) R) := by
  rintro (k | ⟨x, l⟩) (k' | ⟨y, l'⟩) (k'' | ⟨z, l''⟩) h₁ h₂ <;>
    first
    | exact h₁.elim
    | exact h₂.elim
    | exact h _ h₁.choose_spec
    | exact h _ h₂.choose_spec

/-- The star relation of `R`, with the tops ordered by `μ` and each lower
point below every top above one of its own. -/
private def starClosure (R μ : A → A → Prop) : A ⊕ A × Λ → A ⊕ A × Λ → Prop
  | .inl k, .inl k' => μ k k'
  | .inr (x, _), .inl k => ∃ y, (x = y ∨ R x y) ∧ (y = k ∨ μ y k)
  | _, _ => False

/-- The tops of the star relation. -/
private def IsStarTop : A ⊕ A × Λ → Prop
  | .inl _ => True
  | .inr _ => False

/-- The points whose block is below the top of `k`. -/
private def starUp (R μ : A → A → Prop) (k : A) : Set A :=
  {x | ∃ y, (x = y ∨ R x y) ∧ (y = k ∨ μ y k)}

private theorem layered_starClosure {R μ : A → A → Prop}
    (hμ : IsLinExt (fun _ _ => False) μ) :
    Layered (starClosure (Λ := Λ) R μ) IsStarTop where
  top := by
    rintro (k | ⟨x, l⟩) (k' | ⟨y, l'⟩) h <;> first | exact trivial | exact h.elim
  irrefl := by
    rintro (k | ⟨x, l⟩) h
    · exact hμ.1 k h
    · exact h
  trans := by
    rintro (k | ⟨x, l⟩) (k' | ⟨y, l'⟩) (k'' | ⟨z, l''⟩) h₁ h₂
    · exact hμ.2.1 _ _ _ h₁ h₂
    · exact h₂.elim
    · exact h₁.elim
    · exact h₁.elim
    · obtain ⟨y, hy, hyk⟩ := h₁
      refine ⟨y, hy, Or.inr ?_⟩
      rcases hyk with hyk | hyk
      · rw [hyk]
        exact h₂
      · exact hμ.2.1 _ _ _ hyk h₂
    · exact h₂.elim
    · exact h₁.elim
    · exact h₁.elim
  total := by
    rintro (k | ⟨x, l⟩) (k' | ⟨y, l'⟩) ha hb
    · rcases hμ.2.2.1 k k' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (congrArg Sum.inl h))
    · exact hb.elim
    · exact ha.elim
    · exact ha.elim

private theorem ncard_topsBelow_starClosure (R μ : A → A → Prop) (k : A) :
    (topsBelow (starClosure (Λ := Λ) R μ) IsStarTop (.inl k)).ncard = {k' | μ k' k}.ncard := by
  have h : topsBelow (starClosure (Λ := Λ) R μ) IsStarTop (.inl k) =
      Sum.inl '' {k' | μ k' k} := by
    ext (k' | ⟨x, l⟩)
    · simp [topsBelow, starClosure, IsStarTop]
    · simp [topsBelow, IsStarTop]
  rw [h, Set.ncard_image_of_injective _ Sum.inl_injective]

private theorem ncard_lowBelow_starClosure (R μ : A → A → Prop) (k : A) :
    (lowBelow (starClosure (Λ := Λ) R μ) IsStarTop (.inl k)).ncard =
      (starUp R μ k).ncard * Nat.card Λ := by
  have h : lowBelow (starClosure (Λ := Λ) R μ) IsStarTop (.inl k) =
      Sum.inr '' starUp R μ k ×ˢ (Set.univ : Set Λ) := by
    ext (k' | ⟨x, l⟩)
    · simp [lowBelow, IsStarTop]
    · simp [lowBelow, starClosure, IsStarTop, starUp]
  rw [h, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_prod, Set.ncard_univ]

private theorem insert_subset_starUp (R μ : A → A → Prop) (k : A) :
    insert k {x | μ x k} ⊆ starUp R μ k := by
  rintro x (h | h)
  · exact ⟨x, Or.inl rfl, Or.inl h⟩
  · exact ⟨x, Or.inl rfl, Or.inr h⟩

private theorem ncard_insert_lt {μ : A → A → Prop} [Finite A]
    (hμ : IsLinExt (fun _ _ => False) μ) (k : A) :
    (insert k {x | μ x k}).ncard = {x | μ x k}.ncard + 1 :=
  Set.ncard_insert_of_notMem fun h : k ∈ {x | μ x k} => hμ.1 k h

private theorem starUp_eq_of_isLinExt {R μ : A → A → Prop} (hμ : IsLinExt R μ) (k : A) :
    starUp R μ k = insert k {x | μ x k} := by
  refine Set.Subset.antisymm ?_ (insert_subset_starUp R μ k)
  rintro x ⟨y, hxy, hyk⟩
  rcases hxy with hxy | hxy
  · rw [hxy]
    exact hyk
  · refine Or.inr ?_
    rcases hyk with hyk | hyk
    · rw [← hyk]
      exact hμ.2.2.2 _ _ hxy
    · exact hμ.2.1 _ _ _ (hμ.2.2.2 _ _ hxy) hyk

/-- The linear extensions of the closed star relation, modulo a prime: they
are counted by `q ^ n` when the order of the tops contains `R`, and by `0`
otherwise. -/
private theorem leCount_starClosure_modEq [Finite A] [Finite Λ] (R : A → A → Prop)
    {μ : A → A → Prop} (hμ : IsLinExt (fun _ _ => False) μ) (hR : ∀ w, ¬R w w) {q : ℕ}
    (hq : (q + 1).Prime) (hΛ : Nat.card Λ = q) :
    (IsLinExt R μ → leCount (starClosure (Λ := Λ) R μ) ≡ q ^ Nat.card A [MOD q + 1]) ∧
      (¬IsLinExt R μ → leCount (starClosure (Λ := Λ) R μ) ≡ 0 [MOD q + 1]) := by
  have L := layered_starClosure (Λ := Λ) (R := R) hμ
  have hH : ∀ k, IsStarTop k →
      q * ((topsBelow (starClosure (Λ := Λ) R μ) IsStarTop k).ncard + 1) ≤
        (lowBelow (starClosure (Λ := Λ) R μ) IsStarTop k).ncard := by
    rintro (k | ⟨x, l⟩) hk
    · rw [ncard_topsBelow_starClosure, ncard_lowBelow_starClosure, hΛ, ← ncard_insert_lt hμ,
        Nat.mul_comm]
      exact Nat.mul_le_mul_right q (Set.ncard_le_ncard (insert_subset_starUp R μ k))
    · exact hk.elim
  have hDv : ∀ k, IsStarTop k →
      q ∣ (lowBelow (starClosure (Λ := Λ) R μ) IsStarTop k).ncard := by
    rintro (k | ⟨x, l⟩) hk
    · rw [ncard_lowBelow_starClosure, hΛ]
      exact Dvd.intro_left _ rfl
    · exact hk.elim
  have htops : {k : A ⊕ A × Λ | k ∈ Set.univ ∧ IsStarTop k}.ncard = Nat.card A := by
    have h : {k : A ⊕ A × Λ | k ∈ Set.univ ∧ IsStarTop k} = Sum.inl '' Set.univ := by
      ext (k | ⟨x, l⟩) <;> simp [IsStarTop]
    rw [h, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]
  have main := L.leCountOn_modEq hq hH hDv (Nat.card A) Set.univ htops
    (fun _ _ _ _ => trivial) (by
      rintro (k | ⟨x, l⟩) - hb
      · exact (hb trivial).elim
      · exact ⟨.inl x, trivial, x, Or.inl rfl, Or.inl rfl⟩)
  rw [leCountOn_univ] at main
  have hex : LayeredExact (starClosure (Λ := Λ) R μ) IsStarTop q Set.univ ↔ IsLinExt R μ := by
    constructor
    · intro hx
      refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, fun x y hxy => ?_⟩
      have h₁ := hx (.inl y) trivial trivial
      rw [ncard_topsBelow_starClosure, ncard_lowBelow_starClosure, hΛ, ← ncard_insert_lt hμ,
        Nat.mul_comm] at h₁
      have hq0 : 0 < q := by
        have := hq.two_le
        omega
      have h₂ := Set.eq_of_subset_of_ncard_le (insert_subset_starUp R μ y)
        (Nat.eq_of_mul_eq_mul_left hq0 h₁).le
      have h₃ : x ∈ insert y {x | μ x y} := by
        rw [h₂]
        exact ⟨y, Or.inr hxy, Or.inl rfl⟩
      rcases h₃ with h₃ | h₃
      · rw [h₃] at hxy
        exact (hR y hxy).elim
      · exact h₃
    · rintro hRμ (k | ⟨x, l⟩) - hk
      · rw [ncard_topsBelow_starClosure, ncard_lowBelow_starClosure, hΛ,
          starUp_eq_of_isLinExt hRμ, ncard_insert_lt hμ, Nat.mul_comm]
      · exact hk.elim
  exact ⟨fun h => main.1 (hex.2 h), fun h => main.2 fun h' => h (hex.1 h')⟩

/-- With blocks of `p - 1` points, the star relation has `(p - 1) ^ n` times as many linear
extensions as `R`, modulo the prime `p`. -/
theorem leCount_starRel_modEq [Finite A] [Finite Λ] (R : A → A → Prop) {p : ℕ}
    (hp : p.Prime) (hΛ : Nat.card Λ = p - 1) :
    leCount (starRel (Λ := Λ) R) ≡ (p - 1) ^ Nat.card A * leCount R [MOD p] := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [Nat.add_sub_cancel] at hΛ ⊢
  by_cases hloop : ∃ w, R w w
  · obtain ⟨w, hw⟩ := hloop
    have h₁ : leCount R = 0 := by
      have : IsEmpty {F // IsLinExt R F} := ⟨fun F => F.property.1 w (F.property.2.2.2 w w hw)⟩
      exact Nat.card_of_isEmpty
    have hne : Nonempty Λ := by
      rw [← Finite.card_pos_iff, hΛ]
      have := hp.two_le
      omega
    obtain ⟨l⟩ := hne
    have h₂ : leCount (starRel (Λ := Λ) R) = 0 := by
      have : IsEmpty {F // IsLinExt (starRel (Λ := Λ) R) F} :=
        ⟨fun F => F.property.asymm (F.property.2.2.2 (.inr (w, l)) (.inl w) (Or.inl rfl))
          (F.property.2.2.2 (.inl w) (.inr (w, l)) ⟨w, hw⟩)⟩
      exact Nat.card_of_isEmpty
    rw [h₁, h₂, mul_zero]
  have hR : ∀ w, ¬R w w := fun w hw => hloop ⟨w, hw⟩
  rw [leCount_eq_finsum_restrict]
  let _ := Fintype.ofFinite {μ : A → A → Prop // IsLinExt (fun _ _ => False) μ}
  rw [finsum_eq_sum_of_fintype]
  classical
  have hterm : ∀ μ : {μ : A → A → Prop // IsLinExt (fun _ _ => False) μ},
      leCount (fun a b => starRel (Λ := Λ) R a b ∨ Sum.LiftRel μ.val (fun _ _ => False) a b) ≡
        (if IsLinExt R μ.val then q ^ Nat.card A else 0) [MOD q + 1] := by
    intro μ
    have hcl : leCount (fun a b =>
          starRel (Λ := Λ) R a b ∨ Sum.LiftRel μ.val (fun _ _ => False) a b) =
        leCount (starClosure (Λ := Λ) R μ.val) := by
      refine leCount_eq_of_transGen ?_ ?_
      · rintro (k | ⟨x, l⟩) (k' | ⟨y, l'⟩) (h | h)
        · exact h.elim
        · cases h with
          | inl h => exact h
        · exact (hR _ h.choose_spec).elim
        · nomatch h
        · exact ⟨k', h, Or.inl rfl⟩
        · nomatch h
        · exact h.elim
        · cases h with
          | inr h => exact h
      · rintro (k | ⟨x, l⟩) (k' | ⟨y, l'⟩) h
        · exact .single (Or.inr (Sum.LiftRel.inl h))
        · exact h.elim
        · obtain ⟨y, hxy, hyk⟩ := h
          rcases hyk with hyk | hyk
          · rw [← hyk]
            exact .single (Or.inl hxy)
          · refine .tail (b := .inl y) (.single (Or.inl ?_)) (Or.inr (Sum.LiftRel.inl hyk))
            exact hxy
        · exact h.elim
    rw [hcl]
    obtain ⟨h₁, h₂⟩ := leCount_starClosure_modEq (Λ := Λ) R μ.property hR hp hΛ
    split_ifs with h
    · exact h₁ h
    · exact h₂ h
  refine (Nat.ModEq.sum fun μ _ => hterm μ).trans ?_
  have hcard : (Finset.univ.filter
      fun μ : {μ : A → A → Prop // IsLinExt (fun _ _ => False) μ} => IsLinExt R μ.val).card =
      leCount R := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun F => ⟨⟨F.val, F.property.mono fun _ _ h => h.elim⟩, F.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hcard,
    mul_comm]

end Star

end DescriptiveComplexity
