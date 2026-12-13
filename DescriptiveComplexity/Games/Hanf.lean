/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.FirstOrderDefinable
public import DescriptiveComplexity.Games.Gaifman

/-!
# Hanf's theorem

**Hanf's locality theorem** ([Hanf 1965][hanf1965model];
[Ebbinghaus–Flum 1995][ebbinghaus1995finite], Thm 2.4.1): two finite
structures are `n`-round equivalent as soon as some bijection between them
sends every element to one whose neighborhood of radius `3 ^ n` is isomorphic
to its own (`DescriptiveComplexity.efEquiv_of_locSim`). First-order logic, in
other words, sees a structure only through the multiset of its local pictures.

This is a strategy for the Ehrenfeucht–Fraïssé game of
`DescriptiveComplexity.Games.Ehrenfeucht` written once for every structure,
and what makes graph properties such as connectivity or reachability
inexpressible without a strategy of their own: one long cycle and two short
ones have the same local pictures (`DescriptiveComplexity.Games.Cycles`).

## The strategy

The duplicator keeps the neighborhoods of the two positions isomorphic
(`DescriptiveComplexity.BallIso`), at a radius `hanfRad k` shrinking with the
number `k` of rounds left, `hanfRad (k + 1) = 3 * hanfRad k + 1`. When the
spoiler picks `c`:

* if `c` is within `2 r + 1` of the position, `r = hanfRad k`, the new ball of
  radius `r` lies inside the old one of radius `3 r + 1`, and the duplicator
  answers with the image of `c` (`DescriptiveComplexity.BallIso.recenter`);
* otherwise the ball around `c` is disjoint from, and unconnected to, the
  ball around the position. The bijection says the two structures have as
  many points as `c`'s neighborhood, and the isomorphism of the old balls
  that they have as many such points near the position; so some such point
  `d` lies far from the position on the other side, and the duplicator glues
  the two isomorphisms (`DescriptiveComplexity.BallIso.glue`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

variable {L : Language.{0, 0}} {M N P : Type} [L.Structure M] [L.Structure N] [L.Structure P]

/-! ### The radii -/

/-- The radius the duplicator keeps with `k` rounds left. -/
def hanfRad : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 * hanfRad k + 1

theorem hanfRad_mono {k n : ℕ} (h : k ≤ n) : hanfRad k ≤ hanfRad n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h | h
    · have := ih (Nat.lt_succ_iff.mp h)
      simp only [hanfRad]
      omega
    · rw [h]

theorem hanfRad_lt (n : ℕ) : hanfRad n < 3 ^ n := by
  induction n with
  | zero => simp [hanfRad]
  | succ n ih =>
    simp only [hanfRad, pow_succ]
    generalize 3 ^ n = m at *
    omega

/-! ### Far apart -/

section Far

variable {r j : ℕ} {a : Fin j → M} {c : M}

/-- The ball around a point far from a tuple misses the ball around the
tuple. -/
theorem not_inBall_of_far (hfar : ∀ i, ¬Near L (2 * r + 1) (a i) c) {x : M}
    (hx : Near L r c x) : ¬InBall L r a x :=
  fun ⟨i, hi⟩ => hfar i ((hi.trans hx.symm).mono (by omega))

/-- No tuple of a relation meets both the ball around a tuple and the ball
around a point far from it. -/
theorem not_gAdj_of_far (hfar : ∀ i, ¬Near L (2 * r + 1) (a i) c) {u v : M}
    (hu : InBall L r a u) (hv : Near L r c v) : ¬GAdj L u v :=
  fun hadj =>
    let ⟨i, hi⟩ := hu
    hfar i (((hi.tail hadj).trans hv.symm).mono (by omega))

end Far

/-! ### Gluing two isomorphisms -/

open Classical in
/-- The map `f` on the ball around `a`, and `f₁` elsewhere. -/
noncomputable def glue (L : Language.{0, 0}) {M N : Type} [L.Structure M] (r : ℕ) {j : ℕ}
    (a : Fin j → M) (f f₁ : M → N) (x : M) : N :=
  if InBall L r a x then f x else f₁ x

section Glue

variable {r j : ℕ} {a : Fin j → M} {b : Fin j → N} {c : M} {d : N} {f f₁ : M → N}
  {g g₁ : N → M}

/-- Half of the glued isomorphism: the glued map sends the new ball into the
new ball, and the other glued map undoes it there. -/
theorem glue_half (h₀ : BallIso L r a b f g) (h₁ : BallIso L r ![c] ![d] f₁ g₁)
    (hfarA : ∀ i, ¬Near L (2 * r + 1) (a i) c) (hfarB : ∀ i, ¬Near L (2 * r + 1) (b i) d)
    (x : M) (hx : InBall L r (Fin.snoc a c : Fin (j + 1) → M) x) :
    InBall L r (Fin.snoc b d : Fin (j + 1) → N) (glue L r a f f₁ x) ∧
      glue L r b g g₁ (glue L r a f f₁ x) = x := by
  rcases inBall_snoc.mp hx with hxa | hxc
  · have hfx := h₀.maps_to x hxa
    simp only [glue, hxa, hfx, ↓reduceIte]
    exact ⟨inBall_snoc.mpr (Or.inl hfx), h₀.left_inv x hxa⟩
  · have hfx : Near L r d (f₁ x) := inBall_single.mp (h₁.maps_to x (inBall_single.mpr hxc))
    simp only [glue, not_inBall_of_far hfarA hxc, not_inBall_of_far hfarB hfx, ↓reduceIte]
    exact ⟨inBall_snoc.mpr (Or.inr hfx), h₁.left_inv x (inBall_single.mpr hxc)⟩

/-- **Gluing**: an isomorphism of the balls around two tuples and one of the
balls around two points far from them make an isomorphism of the balls around
the extended tuples. -/
theorem BallIso.glue (h₀ : BallIso L r a b f g) (h₁ : BallIso L r ![c] ![d] f₁ g₁)
    (hfarA : ∀ i, ¬Near L (2 * r + 1) (a i) c) (hfarB : ∀ i, ¬Near L (2 * r + 1) (b i) d) :
    BallIso L r (Fin.snoc a c : Fin (j + 1) → M) (Fin.snoc b d : Fin (j + 1) → N)
      (DescriptiveComplexity.glue L r a f f₁) (DescriptiveComplexity.glue L r b g g₁) where
  map_a i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      simp only [DescriptiveComplexity.glue, not_inBall_of_far hfarA (near_refl r c),
        ↓reduceIte]
      simpa using h₁.map_a 0
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      simp only [DescriptiveComplexity.glue, inBall_self a i, ↓reduceIte]
      exact h₀.map_a i
  maps_to x hx := (glue_half h₀ h₁ hfarA hfarB x hx).1
  maps_from y hy := (glue_half h₀.symm h₁.symm hfarB hfarA y hy).1
  left_inv x hx := (glue_half h₀ h₁ hfarA hfarB x hx).2
  right_inv y hy := (glue_half h₀.symm h₁.symm hfarB hfarA y hy).2
  rel l R t ht := by
    by_cases hall : ∀ q, InBall L r a (t q)
    · have e : DescriptiveComplexity.glue L r a f f₁ ∘ t = f ∘ t :=
        funext fun q => by simp [DescriptiveComplexity.glue, hall q]
      rw [e]
      exact h₀.rel l R t hall
    by_cases hnone : ∀ q, ¬InBall L r a (t q)
    · have hc : ∀ q, Near L r c (t q) := fun q =>
        (inBall_snoc.mp (ht q)).resolve_left (hnone q)
      have e : DescriptiveComplexity.glue L r a f f₁ ∘ t = f₁ ∘ t :=
        funext fun q => by simp [DescriptiveComplexity.glue, hnone q]
      rw [e]
      exact h₁.rel l R t fun q => inBall_single.mpr (hc q)
    push Not at hall hnone
    obtain ⟨p₀, hp₀⟩ := hall
    obtain ⟨q₀, hq₀⟩ := hnone
    have hpc : Near L r c (t p₀) := (inBall_snoc.mp (ht p₀)).resolve_left hp₀
    refine iff_of_false
      (fun hR => not_gAdj_of_far hfarA hq₀ hpc ⟨l, R, t, hR, ⟨q₀, rfl⟩, ⟨p₀, rfl⟩⟩)
      (fun hR => ?_)
    have h1 : DescriptiveComplexity.glue L r a f f₁ (t q₀) = f (t q₀) := by
      simp [DescriptiveComplexity.glue, hq₀]
    have h2 : DescriptiveComplexity.glue L r a f f₁ (t p₀) = f₁ (t p₀) := by
      simp [DescriptiveComplexity.glue, hp₀]
    exact not_gAdj_of_far hfarB (h₀.maps_to _ hq₀)
      (inBall_single.mp (h₁.maps_to _ (inBall_single.mpr hpc)))
      ⟨l, R, _, hR, ⟨q₀, h1⟩, ⟨p₀, h2⟩⟩

end Glue

/-! ### One round -/

/-- A point near the centers of an isomorphism of `(3 r + 1)`-balls has the
same `r`-neighborhood as its image, which is as near the corresponding
center. -/
theorem BallIso.locSim_map {r j : ℕ} {a : Fin j → M} {b : Fin j → N} {f : M → N}
    {g : N → M} (h : BallIso L (3 * r + 1) a b f g) {c : P} {x : M} (hx : LocSim L r c x)
    {i : Fin j} (hi : Near L (2 * r + 1) (a i) x) :
    LocSim L r c (f x) ∧ Near L (2 * r + 1) (b i) (f x) := by
  refine ⟨hx.trans ⟨f, g, h.recenter ![x] ![f x] (fun _ => by simp) (p := 2 * r + 1)
    (fun _ => ⟨i, by simpa using hi⟩) (by omega)⟩, ?_⟩
  rw [← h.map_a i]
  exact h.near_map (near_refl 0 _) hi (by omega)

/-- **The duplicator's answer.** From isomorphic neighborhoods of radius
`hanfRad (k + 1)`, any point the spoiler appends on the left is answered so
that the neighborhoods of radius `hanfRad k` are isomorphic. -/
theorem hanf_forth [Finite M] [Finite N] (π : M ≃ N) {k : ℕ}
    (hπ : ∀ x, LocSim L (hanfRad k) x (π x)) {j : ℕ} {a : Fin j → M} {b : Fin j → N}
    {f : M → N} {g : N → M} (h : BallIso L (hanfRad (k + 1)) a b f g) (c : M) :
    ∃ (d : N) (f' : M → N) (g' : N → M),
      BallIso L (hanfRad k) (Fin.snoc a c : Fin (j + 1) → M)
        (Fin.snoc b d : Fin (j + 1) → N) f' g' := by
  classical
  set r := hanfRad k with hr
  have hR : hanfRad (k + 1) = 3 * r + 1 := rfl
  rw [hR] at h
  by_cases hnear : ∃ i, Near L (2 * r + 1) (a i) c
  · obtain ⟨i₀, hi₀⟩ := hnear
    refine ⟨f c, f, g, h.recenter _ _ (fun i => ?_) (p := 2 * r + 1) (fun i => ?_) (by omega)⟩
    · induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [h.map_a]
    · induction i using Fin.lastCases with
      | last => exact ⟨i₀, by simpa using hi₀⟩
      | cast i => exact ⟨i, by simpa using (near_refl 0 (a i)).mono (Nat.zero_le (2 * r + 1))⟩
  push Not at hnear
  let TM : Set M := {x | LocSim L r c x}
  let TN : Set N := {y | LocSim L r c y}
  let AM : Set M := {x | LocSim L r c x ∧ ∃ i, Near L (2 * r + 1) (a i) x}
  let AN : Set N := {y | LocSim L r c y ∧ ∃ i, Near L (2 * r + 1) (b i) y}
  have hT : TN = π '' TM := by
    ext y
    constructor
    · intro hy
      have hy : LocSim L r c y := hy
      exact ⟨π.symm y, hy.trans (by simpa using (hπ (π.symm y)).symm), by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact (show LocSim L r c x from hx).trans (hπ x)
  have hA : AN = f '' AM := by
    ext y
    constructor
    · rintro ⟨hy, i, hi⟩
      have := h.symm.locSim_map hy hi
      exact ⟨g y, ⟨this.1, i, this.2⟩, h.right_inv y ⟨i, hi.mono (by omega)⟩⟩
    · rintro ⟨x, ⟨hx, i, hi⟩, rfl⟩
      have := h.locSim_map hx hi
      exact ⟨this.1, i, this.2⟩
  have hinj : Set.InjOn f AM := fun x ⟨_, i, hi⟩ x' ⟨_, i', hi'⟩ e => by
    rw [← h.left_inv x ⟨i, hi.mono (by omega)⟩, ← h.left_inv x' ⟨i', hi'.mono (by omega)⟩, e]
  have hcard : (TN \ AN).ncard = (TM \ AM).ncard := by
    rw [Set.ncard_sdiff (s := AN) (t := TN) (fun y hy => hy.1),
      Set.ncard_sdiff (s := AM) (t := TM) (fun x hx => hx.1), hT, hA,
      Set.ncard_image_of_injective _ π.injective, hinj.ncard_image]
  have hc : c ∈ TM \ AM := ⟨LocSim.refl r c, fun ⟨_, i, hi⟩ => hnear i hi⟩
  obtain ⟨d, hd, hdfar⟩ : (TN \ AN).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hcard]
    exact ((Set.ncard_pos).mpr ⟨c, hc⟩).ne'
  have hfarB : ∀ i, ¬Near L (2 * r + 1) (b i) d := fun i hi => hdfar ⟨hd, i, hi⟩
  obtain ⟨f₁, g₁, h₁⟩ := (hd : LocSim L r c d)
  exact ⟨d, _, _, BallIso.glue (h.mono (by omega)) h₁ hnear hfarB⟩

/-! ### The theorem -/

/-- **The duplicator survives** `k` rounds from isomorphic neighborhoods of
radius `hanfRad k`, when some bijection matches the points of the two
structures with points of isomorphic neighborhoods. -/
theorem efStage_of_ballIso [Finite M] [Finite N] (π : M ≃ N) {n : ℕ}
    (hπ : ∀ x, LocSim L (hanfRad n) x (π x)) :
    ∀ k ≤ n, ∀ {j : ℕ} {a : Fin j → M} {b : Fin j → N} {f : M → N} {g : N → M},
      BallIso L (hanfRad k) a b f g → efStage L k a b := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ h; exact h.partialIso
  | succ k ih =>
    intro hk j a b f g h
    have hπk : ∀ x, LocSim L (hanfRad k) x (π x) := fun x =>
      (hπ x).mono (hanfRad_mono (by omega))
    refine ⟨h.partialIso, fun c => ?_, fun d => ?_⟩
    · obtain ⟨d, f', g', h'⟩ := hanf_forth π hπk h c
      exact ⟨d, ih (by omega) h'⟩
    · obtain ⟨c, g', f', h'⟩ :=
        hanf_forth π.symm (fun y => by simpa using (hπk (π.symm y)).symm) h.symm d
      exact ⟨c, ih (by omega) h'.symm⟩

/-- **Hanf's theorem**: two finite structures are `n`-round equivalent as soon
as some bijection between them sends every element to one with an isomorphic
neighborhood of radius `3 ^ n`. -/
theorem efEquiv_of_locSim [Finite M] [Finite N] [Nonempty M] (π : M ≃ N) (n : ℕ)
    (hπ : ∀ x, LocSim L (3 ^ n) x (π x)) : EFEquiv L M N n := by
  have hπ' : ∀ x, LocSim L (hanfRad n) x (π x) := fun x => (hπ x).mono (hanfRad_lt n).le
  refine efStage_of_ballIso π hπ' n le_rfl (f := π) (g := π.symm)
    ⟨fun i => i.elim0, fun _ ⟨i, _⟩ => i.elim0, fun _ ⟨i, _⟩ => i.elim0,
      fun _ ⟨i, _⟩ => i.elim0, fun _ ⟨i, _⟩ => i.elim0, fun l R t ht => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨f, g, hx⟩ := hπ' x
    have := hx.rel 0 R t fun q => q.elim0
    rwa [Subsingleton.elim (f ∘ t) (π ∘ t)] at this
  · obtain ⟨i, _⟩ := ht ⟨0, hl⟩
    exact i.elim0

/-- **The inexpressibility method**: a problem with, for every `n`, a
yes-instance and a no-instance that are `n`-round equivalent is not
first-order definable. -/
theorem not_foDefinableFree_of_efEquiv [L.IsRelational] {Q : DecisionProblem L}
    (h : ∀ n : ℕ, ∃ (A B : Type) (_ : L.Structure A) (_ : L.Structure B),
      Finite A ∧ Finite B ∧ Nonempty A ∧ Nonempty B ∧ Q A ∧ ¬Q B ∧ EFEquiv L A B n) :
    ¬FODefinableFree Q := by
  rintro ⟨φ, hφ⟩
  obtain ⟨A, B, _, _, _, _, _, _, hA, hB, hEF⟩ := h (qdepth φ)
  exact hB ((hφ B).mpr ((realize_sentence_of_efEquiv hEF φ le_rfl).mp ((hφ A).mp hA)))

end DescriptiveComplexity
