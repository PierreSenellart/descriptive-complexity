/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Distances from a vertex, and graphs with unique shortest paths

The graph theory behind the unambiguous machine of
[Reinhardt and Allender 2000][reinhardt2000making]: walks of an exact length
out of a fixed vertex `s` (`DescriptiveComplexity.MinUnique.Steps`), the distance
they define (`DescriptiveComplexity.MinUnique.dist`), the balls and spheres
around `s`, and the condition the machine relies on.

A graph is **min-unique** from `s` when every vertex reachable from `s` has
exactly one shortest path from `s`. The condition is stated here through the
last edge of a shortest path: a *shortest-path predecessor* of `y`
(`DescriptiveComplexity.MinUnique.SP`) is a reachable in-neighbor one step
closer to `s`, and the graph is min-unique from `s` when no vertex has two
(`DescriptiveComplexity.MinUnique.MinUniqueFrom`). By induction on the distance
this is the same thing – a shortest path is a shortest path to a predecessor
followed by one edge (`DescriptiveComplexity.MinUnique.minUniqueFrom_iff_walk`)
– and it is the form in which the machine checks the condition, one sphere at
a time
(`DescriptiveComplexity.MinUnique.MinUniqueUpTo`).

Everything is about an arbitrary relation on an arbitrary type; finiteness
enters only for counting.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

variable {V : Type} (E : V → V → Prop) (s : V)

/-! ### Walks of an exact length -/

/-- `Steps E n a b`: there is a walk of exactly `n` edges from `a` to `b`. -/
def Steps : ℕ → V → V → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, E a c ∧ Steps n c b

variable {E s}

theorem Steps.tail {n : ℕ} {a b c : V} (h : Steps E n a b) (hbc : E b c) :
    Steps E (n + 1) a c := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := h
    exact ⟨c, hbc, rfl⟩
  | succ n ih =>
    obtain ⟨d, had, hdb⟩ := h
    exact ⟨d, had, ih hdb⟩

theorem Steps.exists_last {n : ℕ} {a c : V} (h : Steps E (n + 1) a c) :
    ∃ b, Steps E n a b ∧ E b c := by
  induction n generalizing a with
  | zero =>
    obtain ⟨d, had, hdc⟩ := h
    obtain rfl : d = c := hdc
    exact ⟨a, rfl, had⟩
  | succ n ih =>
    obtain ⟨d, had, hdc⟩ := h
    obtain ⟨b, hdb, hbc⟩ := ih hdc
    exact ⟨b, ⟨d, had, hdb⟩, hbc⟩

theorem Steps.trans {m n : ℕ} {a b c : V} (h : Steps E m a b) (h' : Steps E n b c) :
    Steps E (m + n) a c := by
  induction m generalizing a with
  | zero =>
    obtain rfl : a = b := h
    rwa [Nat.zero_add]
  | succ m ih =>
    obtain ⟨d, had, hdb⟩ := h
    rw [Nat.succ_add]
    exact ⟨d, had, ih hdb⟩

theorem Steps.reflTransGen {n : ℕ} {a b : V} (h : Steps E n a b) :
    Relation.ReflTransGen E a b := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    obtain ⟨d, had, hdb⟩ := h
    exact Relation.ReflTransGen.head had (ih hdb)

theorem exists_steps_of_reflTransGen {a b : V} (h : Relation.ReflTransGen E a b) :
    ∃ n, Steps E n a b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn.tail hbc⟩

/-! ### Reachability and distance -/

variable (E s)

/-- The vertex `y` is reachable from `s`. -/
def Reach (y : V) : Prop := ∃ n, Steps E n s y

/-- The distance from `s`: the length of a shortest walk (and `0` for a vertex
that is not reachable). -/
noncomputable def dist (y : V) : ℕ := sInf {n | Steps E n s y}

variable {E s}

theorem reach_iff_reflTransGen {y : V} : Reach E s y ↔ Relation.ReflTransGen E s y :=
  ⟨fun ⟨_, h⟩ => h.reflTransGen, exists_steps_of_reflTransGen⟩

theorem Steps.dist_le {n : ℕ} {y : V} (h : Steps E n s y) : dist E s y ≤ n :=
  Nat.sInf_le h

theorem Steps.reach {n : ℕ} {y : V} (h : Steps E n s y) : Reach E s y := ⟨n, h⟩

theorem Reach.steps {y : V} (h : Reach E s y) : Steps E (dist E s y) s y :=
  Nat.sInf_mem (s := {n | Steps E n s y}) h

theorem reach_self : Reach E s s := ⟨0, rfl⟩

@[simp] theorem dist_self : dist E s s = 0 :=
  Nat.le_zero.mp (Steps.dist_le (n := 0) rfl)

theorem Reach.eq_of_dist_eq_zero {y : V} (h : Reach E s y) (h0 : dist E s y = 0) : y = s := by
  have h1 := h.steps
  rw [h0] at h1
  exact h1.symm

theorem Reach.of_steps {i : ℕ} {w x : V} (h : Reach E s w) (h' : Steps E i w x) :
    Reach E s x :=
  ⟨_, h.steps.trans h'⟩

theorem Reach.tail {u y : V} (h : Reach E s u) (e : E u y) : Reach E s y :=
  ⟨_, h.steps.tail e⟩

theorem Reach.dist_le_add {i : ℕ} {w x : V} (h : Reach E s w) (h' : Steps E i w x) :
    dist E s x ≤ dist E s w + i :=
  (h.steps.trans h').dist_le

theorem Reach.dist_le_succ {u y : V} (h : Reach E s u) (e : E u y) :
    dist E s y ≤ dist E s u + 1 :=
  (h.steps.tail e).dist_le

/-! ### Shortest-path predecessors -/

variable (E s)

/-- `u` is a **shortest-path predecessor** of `y`: a reachable in-neighbor of
`y` that is one step closer to `s`, i.e., the last vertex before `y` on some
shortest path from `s`. -/
def SP (u y : V) : Prop := E u y ∧ Reach E s u ∧ dist E s u + 1 = dist E s y

variable {E s}

theorem SP.reach {u y : V} (h : SP E s u y) : Reach E s y := h.2.1.tail h.1

/-- A reachable vertex other than `s` has a shortest-path predecessor. -/
theorem Reach.exists_sp {y : V} (h : Reach E s y) (hd : dist E s y ≠ 0) : ∃ u, SP E s u y := by
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hs := h.steps
  rw [hd'] at hs
  obtain ⟨u, hsu, huy⟩ := hs.exists_last
  have h1 := hsu.dist_le
  have h2 := hsu.reach.dist_le_succ huy
  exact ⟨u, huy, hsu.reach, by omega⟩

/-! ### Balls and spheres -/

variable (E s)

/-- The vertices at distance at most `k` from `s`. -/
def ball (k : ℕ) : Set V := {y | Reach E s y ∧ dist E s y ≤ k}

/-- The vertices at distance exactly `k` from `s`. -/
def sphere (k : ℕ) : Set V := {y | Reach E s y ∧ dist E s y = k}

variable {E s}

theorem Steps.mem_ball {i k : ℕ} {y : V} (h : Steps E i s y) (hi : i ≤ k) : y ∈ ball E s k :=
  ⟨h.reach, h.dist_le.trans hi⟩

theorem self_mem_ball (k : ℕ) : s ∈ ball E s k := Steps.mem_ball (i := 0) rfl (Nat.zero_le k)

theorem ball_zero : ball E s 0 = {s} := by
  ext y
  constructor
  · rintro ⟨hr, hd⟩
    exact hr.eq_of_dist_eq_zero (Nat.le_zero.mp hd)
  · rintro rfl
    exact self_mem_ball 0

theorem ball_mono {k k' : ℕ} (h : k ≤ k') : ball E s k ⊆ ball E s k' :=
  fun _ hy => ⟨hy.1, hy.2.trans h⟩

theorem sphere_subset_ball (k : ℕ) : sphere E s k ⊆ ball E s k :=
  fun _ hy => ⟨hy.1, hy.2.le⟩

theorem ball_succ (k : ℕ) : ball E s (k + 1) = ball E s k ∪ sphere E s (k + 1) := by
  ext y
  simp only [ball, sphere, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, hd⟩
    rcases Nat.lt_or_ge (dist E s y) (k + 1) with h | h
    · exact Or.inl ⟨hr, Nat.lt_succ_iff.mp h⟩
    · exact Or.inr ⟨hr, Nat.le_antisymm hd h⟩
  · rintro (⟨hr, hd⟩ | ⟨hr, hd⟩)
    · exact ⟨hr, hd.trans (Nat.le_succ k)⟩
    · exact ⟨hr, hd.le⟩

theorem notMem_ball_of_mem_sphere {k : ℕ} {y : V} (h : y ∈ sphere E s (k + 1)) :
    y ∉ ball E s k :=
  fun hb => absurd hb.2 (by rw [h.2]; omega)

/-- Outside the ball of radius `k`, the next sphere is made of the vertices
with an in-neighbor on the sphere of radius `k`. -/
theorem mem_sphere_succ_iff {k : ℕ} {v : V} (hv : v ∉ ball E s k) :
    v ∈ sphere E s (k + 1) ↔ ∃ u ∈ sphere E s k, E u v := by
  constructor
  · rintro ⟨hr, hd⟩
    obtain ⟨u, hu⟩ := hr.exists_sp (by omega)
    exact ⟨u, ⟨hu.2.1, by have := hu.2.2; omega⟩, hu.1⟩
  · rintro ⟨u, ⟨hur, hud⟩, huv⟩
    have h1 := hur.dist_le_succ huv
    have h2 : ¬dist E s v ≤ k := fun h => hv ⟨hur.tail huv, h⟩
    exact ⟨hur.tail huv, by omega⟩

/-- The shortest-path predecessors of a vertex of a sphere are its
in-neighbors on the previous sphere. -/
theorem sp_iff_of_mem_sphere {k : ℕ} {u v : V} (hv : v ∈ sphere E s (k + 1)) :
    SP E s u v ↔ u ∈ sphere E s k ∧ E u v := by
  constructor
  · rintro ⟨huv, hur, hd⟩
    exact ⟨⟨hur, by have := hv.2; omega⟩, huv⟩
  · rintro ⟨⟨hur, hud⟩, huv⟩
    exact ⟨huv, hur, by rw [hud, hv.2]⟩

/-- Every distance up to that of a reachable vertex is realized. -/
theorem Reach.sphere_nonempty {y : V} (h : Reach E s y) {i : ℕ} (hi : i ≤ dist E s y) :
    (sphere E s i).Nonempty := by
  obtain ⟨d, hd⟩ : ∃ d, dist E s y = d := ⟨_, rfl⟩
  induction d generalizing y with
  | zero => exact ⟨y, h, by omega⟩
  | succ d ih =>
    rcases Nat.lt_or_ge i (d + 1) with hlt | hge
    · obtain ⟨u, hu⟩ := h.exists_sp (by omega)
      have := hu.2.2
      exact ih hu.2.1 (by omega) (by omega)
    · exact ⟨y, h, by omega⟩

/-- When a sphere is empty, the ball before it is everything `s` reaches. -/
theorem Reach.mem_ball_of_sphere_eq_empty {k : ℕ} (hk : sphere E s (k + 1) = ∅) {y : V}
    (h : Reach E s y) : y ∈ ball E s k := by
  refine ⟨h, ?_⟩
  by_contra hd
  have := h.sphere_nonempty (i := k + 1) (by omega)
  rw [hk] at this
  exact Set.not_nonempty_empty this

/-- A ball that reaches distance `k` has at least `k + 1` vertices. -/
theorem succ_le_ncard_ball [Finite V] {k : ℕ} (h : (sphere E s k).Nonempty) :
    k + 1 ≤ (ball E s k).ncard := by
  induction k with
  | zero => rw [ball_zero, Set.ncard_singleton]
  | succ k ih =>
    obtain ⟨y, hy⟩ := h
    have h1 := ih (hy.1.sphere_nonempty (i := k) (by rw [hy.2]; omega))
    have h2 : insert y (ball E s k) ⊆ ball E s (k + 1) :=
      Set.insert_subset (sphere_subset_ball _ hy) (ball_mono (Nat.le_succ k))
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (notMem_ball_of_mem_sphere hy) (Set.toFinite _)] at h3
    omega

/-! ### Unique shortest paths -/

variable (E s)

/-- No vertex at distance at most `k` has two shortest-path predecessors: the
shortest paths from `s` are unique up to distance `k`. -/
def MinUniqueUpTo (k : ℕ) : Prop :=
  ∀ y u u', dist E s y ≤ k → SP E s u y → SP E s u' y → u = u'

/-- **The graph is min-unique from `s`**: no vertex has two shortest-path
predecessors, i.e., every vertex reachable from `s` has exactly one shortest
path from `s` (`DescriptiveComplexity.MinUnique.minUniqueFrom_iff_walk`). -/
def MinUniqueFrom : Prop := ∀ y u u', SP E s u y → SP E s u' y → u = u'

variable {E s}

theorem minUniqueUpTo_zero : MinUniqueUpTo E s 0 := by
  intro y u u' hy hu _
  have := hu.2.2
  omega

theorem MinUniqueFrom.upTo (h : MinUniqueFrom E s) (k : ℕ) : MinUniqueUpTo E s k :=
  fun y u u' _ hu hu' => h y u u' hu hu'

theorem MinUniqueUpTo.succ {k : ℕ} (h : MinUniqueUpTo E s k)
    (h' : ∀ y ∈ sphere E s (k + 1), ∀ u u', SP E s u y → SP E s u' y → u = u') :
    MinUniqueUpTo E s (k + 1) := by
  intro y u u' hy hu hu'
  rcases Nat.lt_or_ge (dist E s y) (k + 1) with hlt | hge
  · exact h y u u' (Nat.lt_succ_iff.mp hlt) hu hu'
  · exact h' y ⟨hu.reach, Nat.le_antisymm hy hge⟩ u u' hu hu'

/-- Uniqueness up to the last nonempty sphere is uniqueness everywhere. -/
theorem MinUniqueUpTo.minUniqueFrom {k : ℕ} (h : MinUniqueUpTo E s k)
    (hk : sphere E s (k + 1) = ∅) : MinUniqueFrom E s :=
  fun y u u' hu hu' => h y u u' (hu.reach.mem_ball_of_sphere_eq_empty hk).2 hu hu'

/-! ### Sums over a set of vertices -/

section Sums

variable [Finite V]

omit [Finite V] in
/-- The sum of a function over a set of vertices. -/
theorem sum_insert {f : V → ℕ} {U : Set V} {y : V} (hy : y ∉ U) (hU : U.Finite) :
    ∑ᶠ z ∈ insert y U, f z = f y + ∑ᶠ z ∈ U, f z :=
  finsum_mem_insert f hy hU

/-- Two sums over the same set that agree, one termwise below the other, agree
termwise. -/
theorem eq_of_sum_eq {f g : V → ℕ} {U : Set V} (hle : ∀ y ∈ U, f y ≤ g y)
    (h : ∑ᶠ y ∈ U, g y ≤ ∑ᶠ y ∈ U, f y) : ∀ y ∈ U, g y = f y := by
  have hU : U.Finite := Set.toFinite U
  rw [finsum_mem_eq_finite_toFinset_sum _ hU, finsum_mem_eq_finite_toFinset_sum _ hU] at h
  have hle' : ∀ y ∈ hU.toFinset, f y ≤ g y := fun y hy => hle y (hU.mem_toFinset.mp hy)
  intro y hy
  have := (Finset.sum_eq_sum_iff_of_le hle').mp
    (Nat.le_antisymm (Finset.sum_le_sum hle') h) y (hU.mem_toFinset.mpr hy)
  exact this.symm

theorem sum_le_sum {f g : V → ℕ} {U : Set V} (hle : ∀ y ∈ U, f y ≤ g y) :
    ∑ᶠ y ∈ U, f y ≤ ∑ᶠ y ∈ U, g y := by
  have hU : U.Finite := Set.toFinite U
  rw [finsum_mem_eq_finite_toFinset_sum _ hU, finsum_mem_eq_finite_toFinset_sum _ hU]
  exact Finset.sum_le_sum fun y hy => hle y (hU.mem_toFinset.mp hy)

/-- A sum of terms bounded by `b` is at most `b` times the number of terms. -/
theorem sum_le_mul {f : V → ℕ} {U : Set V} {b : ℕ} (hle : ∀ y ∈ U, f y ≤ b) :
    ∑ᶠ y ∈ U, f y ≤ b * U.ncard := by
  have hU : U.Finite := Set.toFinite U
  rw [finsum_mem_eq_finite_toFinset_sum _ hU, Set.ncard_eq_toFinset_card U hU, mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ fun y hy => hle y (hU.mem_toFinset.mp hy)

/-- **A count and a sum that leave no room.** Two disjoint parts of a finite
set `B` whose sizes add up to the size of `B` cover it; and if, on the first
part, numbers `l y` that are at least `d y` add up, together with a slack `e`
and the `d y` of the second part, to no more than the `d y` of `B`, then the
slack is zero and `l` is `d` on the first part. -/
theorem split_exact {B C C' : Set V} {l d : V → ℕ} {e : ℕ} (hC : C ⊆ B) (hC' : C' ⊆ B)
    (hdisj : Disjoint C C') (hcard : B.ncard = C.ncard + C'.ncard) (hl : ∀ y ∈ C, d y ≤ l y)
    (hsum : ∑ᶠ y ∈ C, l y + e + ∑ᶠ y ∈ C', d y ≤ ∑ᶠ y ∈ B, d y) :
    C ∪ C' = B ∧ e = 0 ∧ ∀ y ∈ C, l y = d y := by
  have hU : C ∪ C' = B := Set.eq_of_subset_of_ncard_le (Set.union_subset hC hC')
    (by rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard]) (Set.toFinite _)
  rw [← hU, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)] at hsum
  have h1 := sum_le_sum hl
  exact ⟨hU, by omega, eq_of_sum_eq hl (by omega)⟩

omit [Finite V] in
/-- A part of a cover that lies in `U`, the other part lying outside, is the
trace of `U`. -/
theorem eq_inter_of_union {B C C' U : Set V} (hU : C ∪ C' = B) (hCU : C ⊆ U)
    (hC'U : ∀ y ∈ C', y ∉ U) : C = B ∩ U := by
  ext y
  constructor
  · exact fun hy => ⟨hU ▸ Or.inl hy, hCU hy⟩
  · rintro ⟨hy, hyU⟩
    rw [← hU] at hy
    exact hy.elim id fun h => absurd hyU (hC'U y h)

end Sums

variable (E s)

/-- The sum of the distances of a set of vertices. -/
noncomputable def sumd (U : Set V) : ℕ := ∑ᶠ y ∈ U, dist E s y

variable {E s}

theorem sumd_ball_zero : sumd E s (ball E s 0) = 0 := by
  rw [sumd, ball_zero, finsum_mem_singleton, dist_self]

theorem ncard_ball_succ [Finite V] (k : ℕ) :
    (ball E s (k + 1)).ncard = (ball E s k).ncard + (sphere E s (k + 1)).ncard := by
  rw [ball_succ]
  exact Set.ncard_union_eq
    (Set.disjoint_left.mpr fun y hb hs => notMem_ball_of_mem_sphere hs hb) (Set.toFinite _)
    (Set.toFinite _)

theorem sumd_ball_succ [Finite V] (k : ℕ) :
    sumd E s (ball E s (k + 1)) =
      sumd E s (ball E s k) + (k + 1) * (sphere E s (k + 1)).ncard := by
  have hS : (sphere E s (k + 1)).Finite := Set.toFinite _
  rw [sumd, ball_succ, finsum_mem_union
    (Set.disjoint_left.mpr fun y hb hs => notMem_ball_of_mem_sphere hs hb) (Set.toFinite _) hS]
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, Set.ncard_eq_toFinset_card _ hS,
    Finset.sum_congr rfl fun y hy => (hS.mem_toFinset.mp hy).2, Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- The distances of a ball add up to at most its radius times its size. -/
theorem sumd_ball_le [Finite V] (k : ℕ) : sumd E s (ball E s k) ≤ k * (ball E s k).ncard :=
  sum_le_mul fun _ hy => hy.2

/-! ### Renaming the vertices -/

section Transport

variable {V W : Type} (e : V ≃ W) {E : V → V → Prop} {E' : W → W → Prop}

theorem steps_map (hE : ∀ a b, E a b ↔ E' (e a) (e b)) {n : ℕ} {a b : V} :
    Steps E' n (e a) (e b) ↔ Steps E n a b := by
  induction n generalizing a with
  | zero => exact e.apply_eq_iff_eq
  | succ n ih =>
    constructor
    · rintro ⟨c, hc, hcb⟩
      rw [← e.apply_symm_apply c] at hc hcb
      exact ⟨e.symm c, (hE _ _).mpr hc, ih.mp hcb⟩
    · rintro ⟨c, hc, hcb⟩
      exact ⟨e c, (hE _ _).mp hc, ih.mpr hcb⟩

theorem reach_map (hE : ∀ a b, E a b ↔ E' (e a) (e b)) {s y : V} :
    Reach E' (e s) (e y) ↔ Reach E s y :=
  exists_congr fun _ => steps_map e hE

theorem dist_map (hE : ∀ a b, E a b ↔ E' (e a) (e b)) (s y : V) :
    dist E' (e s) (e y) = dist E s y :=
  congrArg sInf (Set.ext fun _ => steps_map e hE)

theorem sp_map (hE : ∀ a b, E a b ↔ E' (e a) (e b)) {s u y : V} :
    SP E' (e s) (e u) (e y) ↔ SP E s u y := by
  rw [SP, SP, ← hE, reach_map e hE, dist_map e hE, dist_map e hE]

theorem minUniqueFrom_map (hE : ∀ a b, E a b ↔ E' (e a) (e b)) {s : V} :
    MinUniqueFrom E' (e s) ↔ MinUniqueFrom E s := by
  constructor
  · intro h y u u' hu hu'
    exact e.injective (h (e y) (e u) (e u') ((sp_map e hE).mpr hu) ((sp_map e hE).mpr hu'))
  · intro h y u u' hu hu'
    rw [← e.apply_symm_apply y, ← e.apply_symm_apply u] at hu
    rw [← e.apply_symm_apply y, ← e.apply_symm_apply u'] at hu'
    have := h _ _ _ ((sp_map e hE).mp hu) ((sp_map e hE).mp hu')
    rw [← e.apply_symm_apply u, this, e.apply_symm_apply]

end Transport

/-! ### Transport along a map onto the reachable part

The graph `E'` may have vertices the map `f` does not reach, and `f` need only
be injective on a set `P` of vertices closed under the edges of `E`: what is
asked is that the out-neighbors of `f u` are exactly the images of those of
`u`. -/

section Simulation

variable {V W : Type} {E : V → V → Prop} {E' : W → W → Prop} {f : V → W} {P : V → Prop}

theorem steps_sim (hP : ∀ u y, P u → E u y → P y)
    (hout : ∀ u, P u → ∀ w, E' (f u) w ↔ ∃ y, E u y ∧ w = f y) {s : V} (hs : P s) {n : ℕ}
    {w : W} : Steps E' n (f s) w ↔ ∃ y, P y ∧ Steps E n s y ∧ w = f y := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h
      exact ⟨s, hs, rfl, (h : f s = w).symm⟩
    · rintro ⟨y, -, h, rfl⟩
      exact congrArg f (h : s = y)
  | succ n ih =>
    constructor
    · rintro ⟨c, hc, hcw⟩
      obtain ⟨y, hsy, rfl⟩ := (hout s hs c).mp hc
      obtain ⟨z, hz, hyz, rfl⟩ := (ih (hP s y hs hsy)).mp hcw
      exact ⟨z, hz, ⟨y, hsy, hyz⟩, rfl⟩
    · rintro ⟨z, hz, ⟨y, hsy, hyz⟩, rfl⟩
      exact ⟨f y, (hout s hs _).mpr ⟨y, hsy, rfl⟩, (ih (hP s y hs hsy)).mpr ⟨z, hz, hyz, rfl⟩⟩

theorem reach_sim (hP : ∀ u y, P u → E u y → P y)
    (hout : ∀ u, P u → ∀ w, E' (f u) w ↔ ∃ y, E u y ∧ w = f y) {s : V} (hs : P s) {w : W} :
    Reach E' (f s) w ↔ ∃ y, P y ∧ Reach E s y ∧ w = f y :=
  ⟨fun ⟨n, h⟩ => by
      obtain ⟨y, hy, hsy, rfl⟩ := (steps_sim hP hout hs).mp h
      exact ⟨y, hy, ⟨n, hsy⟩, rfl⟩,
    fun ⟨y, hy, ⟨n, hsy⟩, hw⟩ => ⟨n, (steps_sim hP hout hs).mpr ⟨y, hy, hsy, hw⟩⟩⟩

theorem dist_sim (hP : ∀ u y, P u → E u y → P y)
    (hout : ∀ u, P u → ∀ w, E' (f u) w ↔ ∃ y, E u y ∧ w = f y)
    (hinj : ∀ u y, P u → P y → f u = f y → u = y) {s : V} (hs : P s) {y : V} (hy : P y) :
    dist E' (f s) (f y) = dist E s y := by
  refine congrArg sInf (Set.ext fun n => ?_)
  constructor
  · intro h
    obtain ⟨y', hy', hsy, he⟩ := (steps_sim hP hout hs).mp h
    rw [hinj y y' hy hy' he]
    exact hsy
  · intro h
    exact (steps_sim hP hout hs).mpr ⟨y, hy, h, rfl⟩

/-- **Min-uniqueness passes to a graph that simulates another** on the part
reachable from the source. -/
theorem minUniqueFrom_sim (hP : ∀ u y, P u → E u y → P y)
    (hout : ∀ u, P u → ∀ w, E' (f u) w ↔ ∃ y, E u y ∧ w = f y)
    (hinj : ∀ u y, P u → P y → f u = f y → u = y) {s : V} (hs : P s)
    (h : MinUniqueFrom E s) : MinUniqueFrom E' (f s) := by
  have key : ∀ u' w, SP E' (f s) u' w → ∃ u y, P u ∧ P y ∧ u' = f u ∧ w = f y ∧ SP E s u y := by
    rintro u' w ⟨he, hr, hd⟩
    obtain ⟨u, hu, hsu, rfl⟩ := (reach_sim hP hout hs).mp hr
    obtain ⟨y, huy, rfl⟩ := (hout u hu w).mp he
    have hy := hP u y hu huy
    rw [dist_sim hP hout hinj hs hu, dist_sim hP hout hinj hs hy] at hd
    exact ⟨u, y, hu, hy, rfl, rfl, huy, hsu, hd⟩
  intro w u₁ u₂ h₁ h₂
  obtain ⟨u, y, -, hy, rfl, rfl, hsp⟩ := key _ _ h₁
  obtain ⟨u', y', -, hy', rfl, he, hsp'⟩ := key _ _ h₂
  rw [← hinj y y' hy hy' he] at hsp'
  rw [h y u u' hsp hsp']

end Simulation

/-! ### Min-uniqueness, in terms of paths -/

section Paths

variable {V : Type} (E : V → V → Prop)

/-- `IsWalk E p n a b`: the first `n + 1` values of `p` are a walk of `n`
edges from `a` to `b`. -/
def IsWalk (p : ℕ → V) (n : ℕ) (a b : V) : Prop :=
  p 0 = a ∧ p n = b ∧ ∀ k, k < n → E (p k) (p (k + 1))

variable {E} {s : V}

theorem IsWalk.steps {p : ℕ → V} {n : ℕ} {a b : V} (h : IsWalk E p n a b) {k : ℕ}
    (hk : k ≤ n) : Steps E k a (p k) := by
  induction k with
  | zero => exact h.1.symm
  | succ k ih => exact (ih (by omega)).tail (h.2.2 k (by omega))

theorem exists_isWalk {n : ℕ} {a b : V} (h : Steps E n a b) : ∃ p, IsWalk E p n a b := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => a, rfl, h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨c, hac, hcb⟩ := h
    obtain ⟨p, hp0, hpn, hp⟩ := ih hcb
    refine ⟨fun k => Nat.casesOn k a fun k => p k, rfl, hpn, fun k hk => ?_⟩
    cases k with
    | zero => exact (show E a (p 0) from hp0.symm ▸ hac)
    | succ k => exact hp k (by omega)

/-- **Min-uniqueness is uniqueness of shortest paths**: no vertex has two
shortest-path predecessors exactly when two walks from `s` to a vertex, of as
many edges as its distance, go through the same vertices. -/
theorem minUniqueFrom_iff_walk :
    MinUniqueFrom E s ↔ ∀ (y : V) (p q : ℕ → V), IsWalk E p (dist E s y) s y →
      IsWalk E q (dist E s y) s y → ∀ k, k ≤ dist E s y → p k = q k := by
  constructor
  · intro hmu
    have key : ∀ (d : ℕ) (y : V) (p q : ℕ → V), dist E s y = d → IsWalk E p d s y →
        IsWalk E q d s y → ∀ k, k ≤ d → p k = q k := by
      intro d
      induction d with
      | zero =>
        intro y p q _ hp hq k hk
        obtain rfl : k = 0 := by omega
        exact hp.1.trans hq.1.symm
      | succ d ih =>
        intro y p q hd hp hq k hk
        have hsp : ∀ r : ℕ → V, IsWalk E r (d + 1) s y → SP E s (r d) y := by
          intro r hr
          have hst := hr.steps (le_of_lt (Nat.lt_succ_self d))
          have he : E (r d) y := hr.2.1 ▸ hr.2.2 d (Nat.lt_succ_self d)
          have h1 := hst.dist_le
          have h2 := hst.reach.dist_le_succ he
          exact ⟨he, hst.reach, by omega⟩
        have heq : p d = q d := hmu y _ _ (hsp p hp) (hsp q hq)
        rcases Nat.lt_or_ge k (d + 1) with hlt | hge
        · have hdu : dist E s (p d) = d := by
            have := (hsp p hp).2.2
            omega
          exact ih (p d) p q hdu ⟨hp.1, rfl, fun j hj => hp.2.2 j (by omega)⟩
            ⟨hq.1, heq.symm, fun j hj => hq.2.2 j (by omega)⟩ k (by omega)
        · obtain rfl : k = d + 1 := by omega
          exact hp.2.1.trans hq.2.1.symm
    exact fun y p q hp hq k hk => key _ y p q rfl hp hq k hk
  · intro h y u u' hu hu'
    have ext : ∀ w : V, SP E s w y → ∃ p, IsWalk E p (dist E s y) s y ∧
        p (dist E s y - 1) = w := by
      intro w hw
      obtain ⟨p, hp0, hpn, hp⟩ := exists_isWalk hw.2.1.steps
      refine ⟨fun k => if k ≤ dist E s w then p k else y, ?_, ?_⟩
      · refine ⟨by simp only [Nat.zero_le, ↓reduceIte]; exact hp0, ?_, fun k hk => ?_⟩
        · have : ¬dist E s y ≤ dist E s w := by have := hw.2.2; omega
          simp only [this, ↓reduceIte]
        · rcases Nat.lt_or_ge k (dist E s w) with hlt | hge
          · have h1 : k ≤ dist E s w := by omega
            have h2 : k + 1 ≤ dist E s w := by omega
            simp only [h1, h2, ↓reduceIte]
            exact hp k hlt
          · have hk' : k = dist E s w := by have := hw.2.2; omega
            have h2 : ¬dist E s w + 1 ≤ dist E s w := by omega
            simp only [hk', le_refl, h2, ↓reduceIte, hpn]
            exact hw.1
      · have h1 : dist E s y - 1 = dist E s w := by have := hw.2.2; omega
        simp only [h1, le_refl, ↓reduceIte]
        exact hpn
    obtain ⟨p, hp, hpu⟩ := ext u hu
    obtain ⟨q, hq, hqu⟩ := ext u' hu'
    rw [← hpu, ← hqu]
    exact h y p q hp hq _ (Nat.sub_le _ _)

end Paths

end MinUnique

end DescriptiveComplexity
