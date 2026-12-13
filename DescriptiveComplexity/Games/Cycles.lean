/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Games.Hanf
public import DescriptiveComplexity.Problems.Reachability
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# One long cycle against two short ones

The standard application of Hanf's theorem
([Ebbinghaus–Flum 1995][ebbinghaus1995finite], Ex. 2.4.3): a directed cycle of
length `2 m` and two disjoint cycles of length `m` look the same around every
point once `m` is large against the radius, so first-order logic cannot tell
them apart, although the first is connected and the second is not.

Both are built on the same points, two copies of `ZMod m`
(`DescriptiveComplexity.Cycles.Long` and `DescriptiveComplexity.Cycles.Short`),
with `m = 4 w + 4` for a radius `w`. In the short structure an edge stays in
its copy; in the long one, the edge leaving the last point of a copy enters
the other copy, so the two copies make a single cycle. A source is marked in
the middle of the first copy and a target in the middle of the second, over
the vocabulary `FirstOrder.Language.stGraph`: the target is reachable in the
long structure (`DescriptiveComplexity.Cycles.reachable_long`) and not in the
short one (`DescriptiveComplexity.Cycles.not_reachable_short`).

Around a point away from the cut, the identity is an isomorphism of the
neighborhoods; around a point near it, exchanging the two copies on the lower
half of the cycle is (`DescriptiveComplexity.Cycles.flip`). Both maps are their
own inverses, and together they define the bijection Hanf's theorem asks for
(`DescriptiveComplexity.Cycles.efEquiv`). So REACH is not first-order
definable without an order (`DescriptiveComplexity.reach_not_foDefinableFree`,
in `DescriptiveComplexity.Problems.Reachability.NotFirstOrder`), and neither,
forgetting or rewiring the marks, are connectivity and acyclicity.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

/-! ### Distances along a cycle -/

/-- In a structure whose Gaifman edges move a coordinate in `ZMod m` by at
most one, points at distance `r` have coordinates at most `r` apart. -/
theorem near_proj {L : Language.{0, 0}} {M : Type} [L.Structure M] {m : ℕ} (p : M → ZMod m)
    (hadj : ∀ u v, GAdj L u v → ∃ e : ℤ, |e| ≤ 1 ∧ p v = p u + e) :
    ∀ {r : ℕ} {u v : M}, Near L r u v → ∃ k : ℤ, |k| ≤ r ∧ p v = p u + k
  | 0, _, _, h => ⟨0, by simp, by rw [near_zero.mp h]; simp⟩
  | r + 1, _, _, Or.inl h => by
    obtain ⟨k, hk, e⟩ := near_proj p hadj h
    exact ⟨k, by push_cast; linarith, e⟩
  | r + 1, _, _, Or.inr ⟨z, hz, hzv⟩ => by
    obtain ⟨k, hk, e⟩ := near_proj p hadj hz
    obtain ⟨d, hd, e'⟩ := hadj _ _ hzv
    refine ⟨k + d, ?_, by rw [e', e]; push_cast; ring⟩
    push_cast
    exact (abs_add_le k d).trans (by linarith)

/-- The value of a shifted element of `ZMod m`. -/
theorem zmod_val_add_int {m : ℕ} [NeZero m] (y : ZMod m) (k : ℤ) :
    ((y + k).val : ℤ) = (y.val + k) % m := by
  rw [← ZMod.val_intCast]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- Reduction modulo `m` of an integer in `[-m, 2 m)`. -/
theorem emod_cases {a m : ℤ} (h1 : -m ≤ a) (h2 : a < 2 * m) :
    a % m = a ∨ a % m = a + m ∨ a % m = a - m := by
  rcases lt_or_ge a 0 with ha | ha
  · right; left
    rw [← Int.add_mul_emod_self_right a 1 m, one_mul]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rcases lt_or_ge a m with hb | hb
  · exact Or.inl (Int.emod_eq_of_lt ha hb)
  · right; right
    rw [show a = a - m + 1 * m by ring, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring

namespace Cycles

variable {w : ℕ}

instance (w : ℕ) : NeZero (4 * w + 4) := ⟨by omega⟩

/-- The points of the long cycle: two copies of `ZMod (4 w + 4)`. -/
@[ext]
structure Long (w : ℕ) : Type where
  /-- The copy. -/
  b : Bool
  /-- The position in the copy. -/
  y : ZMod (4 * w + 4)

/-- The points of the two short cycles. -/
@[ext]
structure Short (w : ℕ) : Type where
  /-- The cycle. -/
  b : Bool
  /-- The position on the cycle. -/
  y : ZMod (4 * w + 4)

instance : Finite (Long w) :=
  Finite.of_injective (fun u : Long w => (u.b, u.y)) fun u v h => by
    simp only [Prod.mk.injEq] at h
    exact Long.ext h.1 h.2

instance : Finite (Short w) :=
  Finite.of_injective (fun u : Short w => (u.b, u.y)) fun u v h => by
    simp only [Prod.mk.injEq] at h
    exact Short.ext h.1 h.2

instance : Nonempty (Long w) := ⟨⟨false, 0⟩⟩

instance : Nonempty (Short w) := ⟨⟨false, 0⟩⟩

/-- The position of the marks, half-way along a copy. -/
def mark (w : ℕ) : ZMod (4 * w + 4) := ((2 * w + 2 : ℕ) : ZMod (4 * w + 4))

theorem mark_val : (mark w).val = 2 * w + 2 := by
  rw [mark, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by omega)

/-- The successor on the long cycle: leaving the last point of a copy enters
the other copy. -/
def lnext (u : Long w) : Long w :=
  ⟨xor u.b (decide (u.y.val = 4 * w + 3)), u.y + 1⟩

/-- The successor on the short cycles. -/
def snext (u : Short w) : Short w :=
  ⟨u.b, u.y + 1⟩

instance longStr : Language.stGraph.Structure (Long w) where
  funMap f := isEmptyElim f
  RelMap {n} R :=
    match n, R with
    | _, .edge => fun x => x 1 = lnext (x 0)
    | _, .source => fun x => x 0 = ⟨false, mark w⟩
    | _, .target => fun x => x 0 = ⟨true, mark w⟩

instance shortStr : Language.stGraph.Structure (Short w) where
  funMap f := isEmptyElim f
  RelMap {n} R :=
    match n, R with
    | _, .edge => fun x => x 1 = snext (x 0)
    | _, .source => fun x => x 0 = ⟨false, mark w⟩
    | _, .target => fun x => x 0 = ⟨true, mark w⟩

/-! ### Distances -/

theorem gAdj_long {u v : Long w} (h : GAdj Language.stGraph u v) :
    ∃ e : ℤ, |e| ≤ 1 ∧ v.y = u.y + e := by
  obtain ⟨l, R, t, hR, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h
  cases R with
  | edge =>
    change t 1 = lnext (t 0) at hR
    have h1 : (t 1).y = (t 0).y + 1 := by rw [hR]; rfl
    fin_cases p <;> fin_cases q
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simpa using h1⟩
    · exact ⟨-1, by simp, by simp [h1]⟩
    · exact ⟨0, by simp, by simp⟩
  | source => exact ⟨0, by simp, by simp [Subsingleton.elim p q]⟩
  | target => exact ⟨0, by simp, by simp [Subsingleton.elim p q]⟩

theorem gAdj_short {u v : Short w} (h : GAdj Language.stGraph u v) :
    ∃ e : ℤ, |e| ≤ 1 ∧ v.y = u.y + e := by
  obtain ⟨l, R, t, hR, ⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h
  cases R with
  | edge =>
    change t 1 = snext (t 0) at hR
    have h1 : (t 1).y = (t 0).y + 1 := by rw [hR]; rfl
    fin_cases p <;> fin_cases q
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simpa using h1⟩
    · exact ⟨-1, by simp, by simp [h1]⟩
    · exact ⟨0, by simp, by simp⟩
  | source => exact ⟨0, by simp, by simp [Subsingleton.elim p q]⟩
  | target => exact ⟨0, by simp, by simp [Subsingleton.elim p q]⟩

/-! ### The local isomorphisms -/

/-- Where the local isomorphisms leave the edges alone: a point that is not
half-way along a copy, if the lower half is exchanged (`c = true`), and a
point that is not the last of a copy otherwise. -/
def Zone (c : Bool) (y : ZMod (4 * w + 4)) : Prop :=
  (c = true → y.val ≠ 2 * w + 1) ∧ (c = false → y.val ≠ 4 * w + 3)

/-- Exchange the two copies on the lower half of the cycle when `c` holds:
the long structure seen as the short one. -/
def flip (c : Bool) (u : Long w) : Short w :=
  ⟨xor u.b (c && decide (u.y.val < 2 * w + 2)), u.y⟩

/-- The same exchange, from the short structure to the long one. -/
def flipS (c : Bool) (u : Short w) : Long w :=
  ⟨xor u.b (c && decide (u.y.val < 2 * w + 2)), u.y⟩

theorem flipS_flip (c : Bool) (u : Long w) : flipS c (flip c u) = u := by
  obtain ⟨b, y⟩ := u
  cases b <;> cases c <;> cases hd : decide (y.val < 2 * w + 2) <;> simp_all [flip, flipS]

theorem flip_flipS (c : Bool) (u : Short w) : flip c (flipS c u) = u := by
  obtain ⟨b, y⟩ := u
  cases b <;> cases c <;> cases hd : decide (y.val < 2 * w + 2) <;> simp_all [flip, flipS]

theorem val_succ (y : ZMod (4 * w + 4)) :
    (y + 1).val = if y.val = 4 * w + 3 then 0 else y.val + 1 := by
  have h := zmod_val_add_int y 1
  have hy := ZMod.val_lt y
  push_cast at h
  split_ifs with hv
  · rw [hv] at h
    have e : ((4 * w + 3 : ℕ) : ℤ) + 1 = (4 * w + 4 : ℕ) := by push_cast; ring
    have e' : ((4 * w + 4 : ℕ) : ℤ) % (4 * (w : ℤ) + 4) = 0 := by push_cast; exact Int.emod_self
    rw [e, e'] at h
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega

/-- The marks are on the upper half, so the exchange fixes them. -/
theorem flip_eq_mark (c b : Bool) (u : Long w) : flip c u = ⟨b, mark w⟩ ↔ u = ⟨b, mark w⟩ := by
  have hm := mark_val (w := w)
  constructor
  · intro h
    have hy : u.y = mark w := congrArg Short.y h
    have hb := congrArg Short.b h
    simp only [flip, hy, hm, lt_self_iff_false, decide_false, Bool.and_false,
      Bool.xor_false] at hb
    exact Long.ext hb hy
  · rintro rfl
    simp [flip, hm]

/-- **The local isomorphisms preserve the relations** on tuples of their
zone. -/
theorem rel_flip (c : Bool) {l : ℕ} (R : Language.stGraph.Relations l) (t : Fin l → Long w)
    (ht : ∀ p, Zone c (t p).y) : RelMap R t ↔ RelMap R (flip c ∘ t) := by
  cases R with
  | edge =>
    change t 1 = lnext (t 0) ↔ flip c (t 1) = snext (flip c (t 0))
    obtain ⟨hz1, hz2⟩ := ht 0
    generalize t 0 = u at hz1 hz2
    generalize t 1 = v
    obtain ⟨ub, uy⟩ := u
    obtain ⟨vb, vy⟩ := v
    simp only [lnext, flip, snext, Long.mk.injEq, Short.mk.injEq] at hz1 hz2 ⊢
    by_cases hy : vy = uy + 1
    · simp only [hy, and_true, val_succ]
      cases c
      · simp only [Bool.false_and, Bool.xor_false]
        simp [show uy.val ≠ 4 * w + 3 from hz2 rfl]
      · have := hz1 rfl
        by_cases hl : uy.val = 4 * w + 3
        · simp only [hl, ↓reduceIte]
          cases ub <;> cases vb <;> simp <;> omega
        · simp only [hl, ↓reduceIte]
          have e : decide (uy.val + 1 < 2 * w + 2) = decide (uy.val < 2 * w + 2) := by
            simp only [decide_eq_decide]
            omega
          rw [e]
          cases ub <;> cases vb <;> simp
    · simp [hy]
  | source =>
    change t 0 = ⟨false, mark w⟩ ↔ flip c (t 0) = ⟨false, mark w⟩
    exact (flip_eq_mark c false (t 0)).symm
  | target =>
    change t 0 = ⟨true, mark w⟩ ↔ flip c (t 0) = ⟨true, mark w⟩
    exact (flip_eq_mark c true (t 0)).symm

/-- Whether the exchange is the local isomorphism at a point: the point is
near the cut. -/
def cutNear (y : ZMod (4 * w + 4)) : Bool :=
  decide (y.val < w + 1 ∨ 3 * w + 3 ≤ y.val)

/-- Every point of the neighborhood of radius `w` of a point is in the zone
of that point's local isomorphism. -/
theorem zone_of_shift (y₀ : ZMod (4 * w + 4)) {k : ℤ} (hk : |k| ≤ w) :
    Zone (cutNear y₀) (y₀ + (k : ZMod (4 * w + 4))) := by
  have h := zmod_val_add_int y₀ k
  have hy := ZMod.val_lt y₀
  obtain ⟨hk1, hk2⟩ := abs_le.mp hk
  have hcases := emod_cases (a := (y₀.val : ℤ) + k) (m := ((4 * w + 4 : ℕ) : ℤ))
    (by push_cast; omega) (by push_cast; omega)
  unfold Zone cutNear
  constructor
  · intro hc
    simp only [decide_eq_true_eq] at hc
    push_cast at h hcases
    omega
  · intro hc
    simp only [decide_eq_false_iff_not, not_or, not_lt, not_le] at hc
    push_cast at h hcases
    omega

/-- **The bijection of Hanf's theorem**: exchange the two copies just after
the cut. -/
def piEquiv : Long w ≃ Short w where
  toFun u := ⟨xor u.b (decide (u.y.val < w + 1)), u.y⟩
  invFun u := ⟨xor u.b (decide (u.y.val < w + 1)), u.y⟩
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

theorem flip_cutNear (x : Long w) : flip (cutNear x.y) x = piEquiv x := by
  ext
  · simp only [flip, cutNear, piEquiv, Equiv.coe_fn_mk]
    congr 1
    by_cases h1 : x.y.val < w + 1
    · simp [h1, show x.y.val < 2 * w + 2 by omega]
    · by_cases h2 : 3 * w + 3 ≤ x.y.val
      · simp [h1, h2, show ¬x.y.val < 2 * w + 2 by omega]
      · simp [h1, h2]
  · rfl

/-- **Every point has the neighborhood of its image** under
`DescriptiveComplexity.Cycles.piEquiv`, up to radius `w`. -/
theorem locSim (x : Long w) : LocSim Language.stGraph w x (piEquiv x) := by
  set c := cutNear x.y
  have hzoneL : ∀ u : Long w, InBall Language.stGraph w ![x] u → Zone c u.y := fun u hu => by
    obtain ⟨k, hk, e⟩ := near_proj Long.y (fun _ _ h => gAdj_long h) (inBall_single.mp hu)
    rw [e]
    exact zone_of_shift x.y (by exact_mod_cast hk)
  have hzoneS : ∀ u : Short w, InBall Language.stGraph w ![piEquiv x] u → Zone c u.y :=
    fun u hu => by
      obtain ⟨k, hk, e⟩ :=
        near_proj Short.y (fun _ _ h => gAdj_short h) (inBall_single.mp hu)
      rw [e]
      exact zone_of_shift x.y (by exact_mod_cast hk)
  refine ⟨flip c, flipS c, BallIso.of_rel (fun i => ?_) (fun u _ => flipS_flip c u)
    (fun u _ => flip_flipS c u) (fun l R t ht => rel_flip c R t fun p => hzoneL _ (ht p))
    (fun l R t ht => ?_)⟩
  · rw [Fin.fin_one_eq_zero i]
    exact flip_cutNear x
  · have := rel_flip c R (flipS c ∘ t) fun p => hzoneS _ (ht p)
    have e : flip c ∘ (flipS c ∘ t) = t := funext fun p => flip_flipS c (t p)
    rw [e] at this
    exact this.symm

/-- **The long cycle and the two short ones are `n`-round equivalent** at
radius `3 ^ n`. -/
theorem efEquiv (n : ℕ) : EFEquiv Language.stGraph (Long (3 ^ n)) (Short (3 ^ n)) n :=
  efEquiv_of_locSim piEquiv n locSim

/-! ### Reachability -/

theorem lnext_iterate {k : ℕ} (hk : k ≤ (4 * w + 4)) :
    lnext^[k] (⟨false, mark w⟩ : Long w) =
      ⟨decide ((4 * w + 4) ≤ 2 * w + 2 + k), ((2 * w + 2 + k : ℕ) : ZMod (4 * w + 4))⟩ := by
  induction k with
  | zero => simp [mark]; omega
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp only [lnext, ZMod.val_natCast, Long.mk.injEq]
    refine ⟨?_, by push_cast; ring⟩
    rcases lt_or_ge (2 * w + 2 + k) (4 * w + 4) with h | h
    · rw [Nat.mod_eq_of_lt h]
      by_cases h' : 2 * w + 2 + k = 4 * w + 3 <;> simp [h'] <;> omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      simp [show 4 * w + 4 ≤ 2 * w + 2 + k from h, show 4 * w + 4 ≤ 2 * w + 2 + (k + 1) by omega,
        show 2 * w + 2 + k - (4 * w + 4) ≠ 4 * w + 3 by omega]

/-- The target is reachable from the source on the long cycle. -/
theorem reachable_long : Reachable (Long w) := by
  refine ⟨⟨false, mark w⟩, ⟨true, mark w⟩, rfl, rfl, ?_⟩
  have hstep : ∀ u : Long w, SGEdge u (lnext u) := fun _ => rfl
  have key : ∀ k, Relation.ReflTransGen SGEdge (⟨false, mark w⟩ : Long w)
      (lnext^[k] ⟨false, mark w⟩) := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail (hstep _)
  have e : lnext^[(4 * w + 4)] (⟨false, mark w⟩ : Long w) = ⟨true, mark w⟩ := by
    rw [lnext_iterate le_rfl]
    simp only [Long.mk.injEq]
    refine ⟨by simp, ?_⟩
    rw [mark, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [← e]
  exact key _

/-- The target is not reachable from the source on the two short cycles:
edges stay on their cycle. -/
theorem not_reachable_short : ¬Reachable (Short w) := by
  rintro ⟨s, t, hs, ht, hst⟩
  have hs : s = ⟨false, mark w⟩ := hs
  have ht : t = ⟨true, mark w⟩ := ht
  have key : ∀ v, Relation.ReflTransGen SGEdge s v → v.b = s.b := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hbc : c = snext b := hbc
      rw [hbc]
      exact ih
  have := key t hst
  rw [hs, ht] at this
  exact Bool.noConfusion this

end Cycles

end DescriptiveComplexity
