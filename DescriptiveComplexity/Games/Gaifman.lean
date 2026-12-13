/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Games.Ehrenfeucht

/-!
# Gaifman distance, balls, and isomorphisms of balls

The local vocabulary of a relational structure
([Ebbinghaus–Flum 1995][ebbinghaus1995finite], §2.4): two elements are
*adjacent in the Gaifman graph* (`DescriptiveComplexity.GAdj`) when they occur
together in some tuple of some relation, `DescriptiveComplexity.Near L r x y`
says that they are at distance at most `r` there, and the ball of radius `r`
around a tuple (`DescriptiveComplexity.InBall`) is what lies at distance at
most `r` from one of its entries.

Two tuples, in two structures, have **isomorphic `r`-neighborhoods**
(`DescriptiveComplexity.BallIso`) when some pair of maps restricts to mutually
inverse bijections between their balls, sends each entry to the
corresponding one, and preserves every relation on tuples lying in the ball.
The maps are total functions between the two universes – only their values on
the balls matter – which keeps gluing two of them a matter of an `if`.

The one fact with content is that such an isomorphism **preserves distances**
as long as everything stays inside the ball
(`DescriptiveComplexity.BallIso.near_map`): a path whose steps are tuples of
the ball is carried step by step. From it, an isomorphism of `R`-balls
restricts to one of `s`-balls around any tuple whose entries lie at distance
at most `p` from the old centers, as soon as `p + s ≤ R`
(`DescriptiveComplexity.BallIso.recenter`). That is what the duplicator of
Hanf's game spends rounds on (`DescriptiveComplexity.Games.Hanf`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

variable {L : Language.{0, 0}} {M N P : Type} [L.Structure M] [L.Structure N] [L.Structure P]

/-! ### Distance in the Gaifman graph -/

/-- **Adjacency in the Gaifman graph**: `x` and `y` occur together in some
tuple of some relation. -/
def GAdj (L : Language.{0, 0}) {M : Type} [L.Structure M] (x y : M) : Prop :=
  ∃ (l : ℕ) (R : L.Relations l) (t : Fin l → M), RelMap R t ∧ (∃ p, t p = x) ∧ ∃ q, t q = y

theorem GAdj.symm {x y : M} (h : GAdj L x y) : GAdj L y x := by
  obtain ⟨l, R, t, hR, hx, hy⟩ := h
  exact ⟨l, R, t, hR, hy, hx⟩

/-- **Distance at most `r`** in the Gaifman graph. -/
def Near (L : Language.{0, 0}) {M : Type} [L.Structure M] : ℕ → M → M → Prop
  | 0, x, y => x = y
  | r + 1, x, y => Near L r x y ∨ ∃ z, Near L r x z ∧ GAdj L z y

theorem near_zero {x y : M} : Near L 0 x y ↔ x = y :=
  Iff.rfl

theorem near_refl : ∀ (r : ℕ) (x : M), Near L r x x
  | 0, _ => rfl
  | r + 1, x => Or.inl (near_refl r x)

theorem Near.tail {r : ℕ} {x z y : M} (h : Near L r x z) (hzy : GAdj L z y) :
    Near L (r + 1) x y :=
  Or.inr ⟨z, h, hzy⟩

theorem Near.mono {r s : ℕ} {x y : M} (h : Near L r x y) (hrs : r ≤ s) : Near L s x y := by
  induction s with
  | zero => rwa [Nat.le_zero.mp hrs] at h
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hrs) with hlt | heq
    · exact Or.inl (ih (Nat.lt_succ_iff.mp hlt))
    · exact heq ▸ h

theorem Near.trans {p q : ℕ} {x y z : M} (h : Near L p x y) (h' : Near L q y z) :
    Near L (p + q) x z := by
  induction q generalizing z with
  | zero =>
    rw [near_zero] at h'
    exact h' ▸ h
  | succ q ih =>
    rcases h' with h' | ⟨w, hw, hwz⟩
    · exact Or.inl (ih h')
    · exact (ih hw).tail hwz

theorem Near.symm : ∀ {r : ℕ} {x y : M}, Near L r x y → Near L r y x
  | 0, _, _, h => (near_zero.mp h).symm
  | r + 1, _, _, Or.inl h => Or.inl h.symm
  | r + 1, _, _, Or.inr ⟨_, hz, hzy⟩ => by
    have := ((near_refl 0 _).tail hzy.symm).trans hz.symm
    rwa [Nat.zero_add, Nat.add_comm] at this

/-! ### Balls around a tuple -/

/-- **The ball of radius `r`** around a tuple: what lies at distance at most
`r` from one of its entries. -/
def InBall (L : Language.{0, 0}) {M : Type} [L.Structure M] (r : ℕ) {j : ℕ} (a : Fin j → M)
    (x : M) : Prop :=
  ∃ i, Near L r (a i) x

theorem inBall_self {r j : ℕ} (a : Fin j → M) (i : Fin j) : InBall L r a (a i) :=
  ⟨i, near_refl r _⟩

theorem inBall_single {r : ℕ} {c x : M} : InBall L r ![c] x ↔ Near L r c x :=
  ⟨fun ⟨i, h⟩ => by rwa [Fin.fin_one_eq_zero i] at h, fun h => ⟨0, h⟩⟩

theorem inBall_snoc {r j : ℕ} {a : Fin j → M} {c x : M} :
    InBall L r (Fin.snoc a c : Fin (j + 1) → M) x ↔ InBall L r a x ∨ Near L r c x := by
  constructor
  · rintro ⟨i, h⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last] at h; exact Or.inr h
    | cast i => rw [Fin.snoc_castSucc] at h; exact Or.inl ⟨i, h⟩
  · rintro (⟨i, h⟩ | h)
    · exact ⟨i.castSucc, by rwa [Fin.snoc_castSucc]⟩
    · exact ⟨Fin.last j, by rwa [Fin.snoc_last]⟩

theorem InBall.mono {r s j : ℕ} {a : Fin j → M} {x : M} (h : InBall L r a x) (hrs : r ≤ s) :
    InBall L s a x :=
  let ⟨i, hi⟩ := h
  ⟨i, hi.mono hrs⟩

/-! ### Isomorphisms of balls -/

/-- **Isomorphic `r`-neighborhoods**: the maps `f` and `g` restrict to mutually
inverse bijections between the balls of radius `r` around `a` and `b`, `f`
sends each entry of `a` to the corresponding entry of `b`, and `f` preserves
every relation on tuples of the ball. Nothing is asked of `f` and `g` outside
the balls. -/
structure BallIso (L : Language.{0, 0}) {M N : Type} [L.Structure M] [L.Structure N] (r : ℕ)
    {j : ℕ} (a : Fin j → M) (b : Fin j → N) (f : M → N) (g : N → M) : Prop where
  map_a : ∀ i, f (a i) = b i
  maps_to : ∀ x, InBall L r a x → InBall L r b (f x)
  maps_from : ∀ y, InBall L r b y → InBall L r a (g y)
  left_inv : ∀ x, InBall L r a x → g (f x) = x
  right_inv : ∀ y, InBall L r b y → f (g y) = y
  rel : ∀ (l : ℕ) (R : L.Relations l) (t : Fin l → M), (∀ p, InBall L r a (t p)) →
    (RelMap R t ↔ RelMap R (f ∘ t))

/-- **A map preserving the relations of a ball preserves distances inside
it**: a path whose steps are tuples of the ball is carried step by step. -/
theorem near_map_of_rel {R j : ℕ} {a : Fin j → M} {f : M → N}
    (hrel : ∀ (l : ℕ) (Rl : L.Relations l) (t : Fin l → M), (∀ p, InBall L R a (t p)) →
      RelMap Rl t → RelMap Rl (f ∘ t))
    {i : Fin j} {p s : ℕ} {u y : M} (hu : Near L p (a i) u) (hy : Near L s u y)
    (hps : p + s ≤ R) : Near L s (f u) (f y) := by
  induction s generalizing y with
  | zero =>
    rw [near_zero] at hy
    exact hy ▸ near_refl 0 _
  | succ s ih =>
    rcases hy with hy | ⟨z, hz, hzy⟩
    · exact Or.inl (ih hy (by omega))
    · obtain ⟨l, Rl, t, hR, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩⟩ := hzy
      have hball : ∀ e, InBall L R a (t e) := fun e =>
        ⟨i, ((hu.trans hz).tail ⟨l, Rl, t, hR, ⟨p₀, hp₀⟩, ⟨e, rfl⟩⟩).mono (by omega)⟩
      refine (ih hz (by omega)).tail ⟨l, Rl, f ∘ t, hrel l Rl t hball hR, ⟨p₀, ?_⟩, ⟨q₀, ?_⟩⟩
      · simp [hp₀]
      · simp [hq₀]

namespace BallIso

variable {r R j : ℕ} {a : Fin j → M} {b : Fin j → N} {f : M → N} {g : N → M}

theorem map_b (h : BallIso L r a b f g) (i : Fin j) : g (b i) = a i := by
  rw [← h.map_a i, h.left_inv _ (inBall_self a i)]

/-- The inverse map preserves the relations on tuples of the other ball. -/
theorem rel_symm (h : BallIso L r a b f g) (l : ℕ) (Rl : L.Relations l) (t : Fin l → N)
    (ht : ∀ p, InBall L r b (t p)) : RelMap Rl t ↔ RelMap Rl (g ∘ t) := by
  have := h.rel l Rl (g ∘ t) fun p => h.maps_from _ (ht p)
  have e : f ∘ (g ∘ t) = t := funext fun p => h.right_inv _ (ht p)
  rw [e] at this
  exact this.symm

/-- An isomorphism of balls, read from the other side. -/
theorem symm (h : BallIso L r a b f g) : BallIso L r b a g f :=
  ⟨h.map_b, h.maps_from, h.maps_to, h.right_inv, h.left_inv, h.rel_symm⟩

theorem refl (r : ℕ) (a : Fin j → M) : BallIso L r a a id id :=
  ⟨fun _ => rfl, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => Iff.rfl⟩

theorem trans {c : Fin j → P} {f' : N → P} {g' : P → N} (h : BallIso L r a b f g)
    (h' : BallIso L r b c f' g') : BallIso L r a c (f' ∘ f) (g ∘ g') where
  map_a i := by simp [h.map_a, h'.map_a]
  maps_to x hx := h'.maps_to _ (h.maps_to x hx)
  maps_from y hy := h.maps_from _ (h'.maps_from y hy)
  left_inv x hx := by
    simp only [Function.comp_apply]
    rw [h'.left_inv _ (h.maps_to x hx), h.left_inv x hx]
  right_inv y hy := by
    simp only [Function.comp_apply]
    rw [h.right_inv _ (h'.maps_from y hy), h'.right_inv y hy]
  rel l Rl t ht := (h.rel l Rl t ht).trans (h'.rel l Rl (f ∘ t) fun p => h.maps_to _ (ht p))

/-- **An isomorphism of balls preserves distances inside the ball**: a point
at distance `s` from a point at distance `p` from the centers is carried to
one at distance `s` from its image, as long as `p + s` fits in the radius. -/
theorem near_map (h : BallIso L R a b f g) {i : Fin j} {p s : ℕ} {u y : M}
    (hu : Near L p (a i) u) (hy : Near L s u y) (hps : p + s ≤ R) : Near L s (f u) (f y) :=
  near_map_of_rel (fun l Rl t ht => (h.rel l Rl t ht).mp) hu hy hps

/-- **Recentering**: an isomorphism of `R`-balls restricts to one of `s`-balls
around any tuple whose entries lie at distance at most `p` from the centers,
when `p + s ≤ R`. -/
theorem recenter (h : BallIso L R a b f g) {k : ℕ} (a' : Fin k → M) (b' : Fin k → N)
    (hb' : ∀ i, b' i = f (a' i)) {p s : ℕ} (hc : ∀ i', ∃ i, Near L p (a i) (a' i'))
    (hps : p + s ≤ R) : BallIso L s a' b' f g := by
  have hin : ∀ x, InBall L s a' x → InBall L R a x := fun x ⟨i', hx⟩ =>
    let ⟨i, hi⟩ := hc i'
    ⟨i, (hi.trans hx).mono hps⟩
  have hc' : ∀ i', ∃ i, Near L p (b i) (b' i') := fun i' => by
    obtain ⟨i, hi⟩ := hc i'
    refine ⟨i, ?_⟩
    rw [hb', ← h.map_a i]
    exact h.near_map (near_refl 0 _) hi (by omega)
  have hinb : ∀ y, InBall L s b' y → InBall L R b y := fun y ⟨i', hy⟩ =>
    let ⟨i, hi⟩ := hc' i'
    ⟨i, (hi.trans hy).mono hps⟩
  refine ⟨fun i => (hb' i).symm, fun x ⟨i', hx⟩ => ?_, fun y ⟨i', hy⟩ => ?_,
    fun x hx => h.left_inv x (hin x hx), fun y hy => h.right_inv y (hinb y hy),
    fun l Rl t ht => h.rel l Rl t fun q => hin _ (ht q)⟩
  · obtain ⟨i, hi⟩ := hc i'
    exact ⟨i', by rw [hb']; exact h.near_map hi hx hps⟩
  · obtain ⟨i, hi⟩ := hc' i'
    refine ⟨i', ?_⟩
    have := h.symm.near_map hi hy hps
    rwa [hb', h.left_inv _ (hin _ (inBall_self a' i'))] at this

/-- An isomorphism of balls restricts to smaller balls around the same
centers. -/
theorem mono (h : BallIso L R a b f g) {s : ℕ} (hs : s ≤ R) : BallIso L s a b f g :=
  h.recenter a b (fun i => (h.map_a i).symm) (p := 0) (fun i => ⟨i, near_refl 0 _⟩)
    (by omega)

/-- **Isomorphic neighborhoods make a legal position** of the
Ehrenfeucht–Fraïssé game: the centers are in the ball, where the maps are
injective and preserve every relation. -/
theorem partialIso (h : BallIso L r a b f g) : PartialIso L a b := by
  refine ⟨fun i i' => ⟨fun e => by rw [← h.map_a, ← h.map_a, e], fun e => ?_⟩,
    fun l Rl s => ?_⟩
  · rw [← h.left_inv _ (inBall_self a i), ← h.left_inv _ (inBall_self a i'), h.map_a,
      h.map_a, e]
  · have := h.rel l Rl (fun q => a (s q)) fun q => inBall_self a (s q)
    have e : (f ∘ fun q => a (s q)) = fun q => b (s q) := funext fun q => h.map_a (s q)
    rwa [e] at this

/-- **Building an isomorphism of balls** from maps inverse to each other on
the balls and preserving the relations on tuples of them, both ways: that
they map ball into ball follows. -/
theorem of_rel (map_a : ∀ i, f (a i) = b i) (hgf : ∀ x, InBall L r a x → g (f x) = x)
    (hfg : ∀ y, InBall L r b y → f (g y) = y)
    (relf : ∀ (l : ℕ) (Rl : L.Relations l) (t : Fin l → M), (∀ p, InBall L r a (t p)) →
      (RelMap Rl t ↔ RelMap Rl (f ∘ t)))
    (relg : ∀ (l : ℕ) (Rl : L.Relations l) (t : Fin l → N), (∀ p, InBall L r b (t p)) →
      (RelMap Rl t ↔ RelMap Rl (g ∘ t))) : BallIso L r a b f g := by
  have map_b : ∀ i, g (b i) = a i := fun i => by
    rw [← map_a i, hgf _ (inBall_self a i)]
  refine ⟨map_a, fun x ⟨i, hx⟩ => ⟨i, ?_⟩, fun y ⟨i, hy⟩ => ⟨i, ?_⟩, hgf, hfg, relf⟩
  · rw [← map_a i]
    exact near_map_of_rel (fun l Rl t ht => (relf l Rl t ht).mp) (near_refl 0 _) hx (by omega)
  · rw [← map_b i]
    exact near_map_of_rel (fun l Rl t ht => (relg l Rl t ht).mp) (near_refl 0 _) hy (by omega)

end BallIso

/-! ### Isomorphic neighborhoods of single points -/

/-- Two points, in two structures, have **isomorphic `r`-neighborhoods**. -/
def LocSim (L : Language.{0, 0}) {M N : Type} [L.Structure M] [L.Structure N] (r : ℕ) (x : M)
    (y : N) : Prop :=
  ∃ f g, BallIso L r ![x] ![y] f g

theorem LocSim.refl (r : ℕ) (x : M) : LocSim L r x x :=
  ⟨id, id, BallIso.refl r _⟩

theorem LocSim.symm {r : ℕ} {x : M} {y : N} (h : LocSim L r x y) : LocSim L r y x :=
  let ⟨f, g, h⟩ := h
  ⟨g, f, h.symm⟩

theorem LocSim.trans {r : ℕ} {x : M} {y : N} {z : P} (h : LocSim L r x y) (h' : LocSim L r y z) :
    LocSim L r x z :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, h'⟩ := h'
  ⟨_, _, h.trans h'⟩

theorem LocSim.mono {r s : ℕ} {x : M} {y : N} (h : LocSim L r x y) (hs : s ≤ r) :
    LocSim L s x y :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, h.mono hs⟩

end DescriptiveComplexity
