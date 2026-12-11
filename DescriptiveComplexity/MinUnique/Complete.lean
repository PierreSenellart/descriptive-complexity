/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Sound
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Preorder.Finite

/-!
# Completeness of the Reinhardt–Allender machine

If some marked source is such that the graph is min-unique from it and it
reaches a target, the machine of `DescriptiveComplexity.MinUnique.MStep`
accepts (`DescriptiveComplexity.MinUnique.complete`).

The accepting run is built loop by loop, innermost first: the certifying walk
along a shortest path (`DescriptiveComplexity.MinUnique.run_walk`), one vertex
of a scan, a scan, one vertex of the outer loop with its two possible
outcomes, the outer loop, a stage, a source, and the loop over the sources.
What a loop needs to know about the state it starts from is, for the
semantics, the invariant of soundness, which every reachable state satisfies;
for the numbers to fit, that the state is bounded; and for the scan, that it
is on the *canonical* run, the one that certifies exactly the vertices of the
ball, each by a shortest walk (`DescriptiveComplexity.MinUnique.Canon`).

A source that is not the right one is left behind in one of two ways, both
detected by the machine and both with a single run: some vertex has two
shortest paths, or the ball stops growing without a target in it.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

section Complete

variable {V : Type} [LinearOrder V] [Finite V] (E : V → V → Prop) (S T : V → Prop)

/-- The scan is on the canonical run: having scanned `U`, it has certified the
vertices of the ball in `U`, each by a walk of the length of its distance. -/
def Canon (m : MS V) (U : Set V) : Prop :=
  ScanI E T m (ball E m.s m.k ∩ U) (dist E m.s) U m.rsv

/-- What the machine is asked to find: a marked source from which the graph is
min-unique and which reaches a target. -/
def Good (s : V) : Prop := S s ∧ MinUniqueFrom E s ∧ ∃ t, T t ∧ Reach E s t

variable {E S T}

/-! ### Order and size -/

omit [LinearOrder V] in
theorem exists_bot [Nonempty V] [LinearOrder V] : ∃ b : V, ∀ z, b ≤ z :=
  Finite.exists_min (id : V → V)

theorem exists_covBy_of_not_top {x : V} (h : ¬∀ z, z ≤ x) : ∃ x', x ⋖ x' := by
  refine exists_covBy_of_wellFoundedLT fun hmax => h fun z => ?_
  rcases le_total z x with hz | hz
  · exact hz
  · exact hmax hz

omit [LinearOrder V] in
theorem le_bound {a n : ℕ} (h : a ≤ n * n) : a ≤ n * (n + 1) + n := by
  rw [Nat.mul_succ]
  omega

omit [LinearOrder V] in
/-- The distances of a part of the ball add up to at most `n²`. -/
theorem sumd_inter_le {s : V} {k : ℕ} (hk : k ≤ Nat.card V) (U : Set V) :
    sumd E s (ball E s k ∩ U) ≤ Nat.card V * Nat.card V := by
  have h1 : sumd E s (ball E s k ∩ U) ≤ k * (ball E s k ∩ U).ncard :=
    sum_le_mul (f := dist E s) fun y (hy : y ∈ ball E s k ∩ U) => hy.1.2
  exact h1.trans (Nat.mul_le_mul hk (Set.ncard_le_card _))

omit [Finite V] in
/-- A scan that starts is on the canonical run. -/
theorem canon_start {m : MS V} (hx : ∀ z, m.x ≤ z) (h1 : m.cnt = 0) (h2 : m.fv = false)
    (h3 : m.nin = 0) (h4 : m.ft = false) (hr : m.rsv = 0) : Canon E T m (Set.Iio m.x) := by
  rw [Canon, Iio_eq_empty hx, Set.inter_empty]
  exact scanI_empty _ h1 h2 h3 h4 hr

/-! ### The certifying walk -/

omit [Finite V] in
/-- From a walk state standing at distance `i` from the source, with a budget
of at least `i`, the machine follows a shortest path back to the source. -/
theorem run_walk : ∀ (i : ℕ) (m : MS V), m.phase = .walk → Reach E m.s m.w →
    dist E m.s m.w = i → i ≤ m.j → m.rl ≤ Nat.card V →
    m.rsv + i ≤ Nat.card V * (Nat.card V + 1) + Nat.card V →
    ∃ h l, h * (Nat.card V + 1) + l = m.rsv + i ∧ l ≤ Nat.card V ∧
      MReach E S T m { m with phase := .certDone, w := m.s, j := m.j - i, rh := h, rl := l } := by
  intro i
  induction i with
  | zero =>
    intro m hp hr hd _ hl _
    have hw : m.w = m.s := hr.eq_of_dist_eq_zero hd
    refine ⟨m.rh, m.rl, rfl, hl, ?_⟩
    have e : ({ m with phase := .certDone, w := m.s, j := m.j - 0, rh := m.rh, rl := m.rl } :
        MS V) = { m with phase := .certDone } := by
      ext <;> simp [hw]
    rw [e]
    exact Relation.ReflTransGen.single (MStep.arrive m hp hw)
  | succ i ih =>
    intro m hp hr hd hj hl hv
    obtain ⟨w', he, hr', hd'⟩ := hr.exists_sp (by omega)
    obtain ⟨j', hj'⟩ : ∃ j', m.j = j' + 1 := ⟨m.j - 1, by omega⟩
    rw [MS.rsv] at hv
    obtain ⟨h₁, l₁, hinc⟩ := exists_sInc (h := m.rh) hl (by omega)
    have hval₁ := hinc.val
    have hstep := MStep.back (E := E) (S := S) (T := T) m w' j' h₁ l₁ hp he hj' hinc
    obtain ⟨h, l, hval, hl', hreach⟩ := ih { m with w := w', j := j', rh := h₁, rl := l₁ } hp hr'
      (show dist E m.s w' = i by omega) (show i ≤ j' by omega) hinc.low_le
      (show h₁ * (Nat.card V + 1) + l₁ + i ≤ Nat.card V * (Nat.card V + 1) + Nat.card V by
        omega)
    change h * (Nat.card V + 1) + l = h₁ * (Nat.card V + 1) + l₁ + i at hval
    refine ⟨h, l, ?_, hl', ?_⟩
    · rw [MS.rsv]
      omega
    · have e : m.j - (i + 1) = j' - i := by omega
      rw [e]
      exact Relation.ReflTransGen.head hstep hreach

/-! ### One vertex of a scan -/

/-- The canonical scan deals with its vertex: it skips it if it is outside the
ball, and certifies it by a shortest walk otherwise. -/
theorem run_x {m : MS V} (hp : m.phase = .inner) (hb : m.Bounded)
    (hc : Canon E T m (Set.Iio m.x)) :
    ∃ m', MReach E S T m m' ∧ m'.phase = .adv ∧ m'.s = m.s ∧ m'.k = m.k ∧ m'.v = m.v ∧
      m'.x = m.x ∧ Canon E T m' (Set.Iic m.x) := by
  by_cases hx : m.x ∈ ball E m.s m.k
  · -- certify
    have hnot : m.x ∉ ball E m.s m.k ∩ Set.Iio m.x := fun h => lt_irrefl _ h.2
    have hcard : (ball E m.s m.k ∩ Set.Iic m.x).ncard =
        (ball E m.s m.k ∩ Set.Iio m.x).ncard + 1 := by
      rw [inter_Iic_of_mem hx, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    have hsum : sumd E m.s (ball E m.s m.k ∩ Set.Iic m.x) =
        dist E m.s m.x + sumd E m.s (ball E m.s m.k ∩ Set.Iio m.x) := by
      rw [sumd, sumd, inter_Iic_of_mem hx, finsum_mem_insert _ hnot (Set.toFinite _)]
    have hrs : m.rsv = sumd E m.s (ball E m.s m.k ∩ Set.Iio m.x) := hc.2.2.2.1
    have hcn : m.cnt = (ball E m.s m.k ∩ Set.Iio m.x).ncard := hc.2.2.1
    have hle1 := le_bound (sumd_inter_le (E := E) (s := m.s) hb.k (Set.Iic m.x))
    have hle2 := Set.ncard_le_card (ball E m.s m.k ∩ Set.Iic m.x)
    obtain ⟨h, l, hval, hl, hreach⟩ := run_walk (E := E) (S := S) (T := T) (dist E m.s m.x)
      { m with phase := .walk, w := m.x, j := m.k } rfl hx.1 rfl hx.2 hb.rl
      (show m.rsv + dist E m.s m.x ≤ _ by omega)
    have hstep := MStep.cert (E := E) (S := S) (T := T)
      { m with phase := .certDone, w := m.s, j := m.k - dist E m.s m.x, rh := h, rl := l } rfl
      (show m.cnt + 1 ≤ Nat.card V by omega)
    refine ⟨_, ((Relation.ReflTransGen.single (MStep.enter m hp)).trans hreach).tail hstep,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hc' : ScanI E T
        { m with phase := .certDone, w := m.s, j := m.k - dist E m.s m.x, rh := h, rl := l }
        (ball E m.s m.k ∩ Set.Iio m.x) (dist E m.s) (Set.Iio m.x) m.rsv := hc
    have h1 := hc'.cert hx.1.steps (show dist E m.s m.x + (m.k - dist E m.s m.x) = m.k by
      have := hx.2
      omega)
    rw [Function.update_eq_self] at h1
    change ScanI E T _ (insert m.x (ball E m.s m.k ∩ Set.Iio m.x)) (dist E m.s) (Set.Iic m.x)
      (m.rsv + dist E m.s m.x) at h1
    rw [← inter_Iic_of_mem hx] at h1
    change ScanI E T _ (ball E m.s m.k ∩ Set.Iic m.x) (dist E m.s) (Set.Iic m.x)
      (h * (Nat.card V + 1) + l)
    rw [hval]
    exact h1
  · -- skip
    refine ⟨_, Relation.ReflTransGen.single (MStep.skip m hp), rfl, rfl, rfl, rfl, rfl, ?_⟩
    change ScanI E T _ (ball E m.s m.k ∩ Set.Iic m.x) (dist E m.s) (Set.Iic m.x) m.rsv
    rw [inter_Iic_of_notMem hx]
    exact ⟨Set.inter_subset_right.trans Set.Iio_subset_Iic_self, hc.2⟩

/-! ### A scan -/

/-- The canonical scan runs to its end. -/
theorem run_scan : ∀ (x : V) (m : MS V), m.x = x → m.phase = .inner → F E S T m → m.Bounded →
    Canon E T m (Set.Iio m.x) →
    ∃ m', MReach E S T m m' ∧ m'.phase = .check ∧ m'.s = m.s ∧ m'.k = m.k ∧ m'.v = m.v ∧
      Canon E T m' Set.univ := by
  intro x
  refine wellFounded_gt.induction (C := fun x => ∀ m : MS V, m.x = x → m.phase = .inner →
    F E S T m → m.Bounded → Canon E T m (Set.Iio m.x) →
    ∃ m', MReach E S T m m' ∧ m'.phase = .check ∧ m'.s = m.s ∧ m'.k = m.k ∧ m'.v = m.v ∧
      Canon E T m' Set.univ) x ?_
  intro x ih m hmx hp hF hb hc
  obtain ⟨m₁, hr₁, hp₁, hs₁, hk₁, hv₁, hx₁, hc₁⟩ := run_x (S := S) hp hb hc
  by_cases htop : ∀ z, z ≤ m.x
  · refine ⟨{ m₁ with phase := .check }, hr₁.tail (MStep.advLast m₁ hp₁ (hx₁ ▸ htop)), rfl, hs₁,
      hk₁, hv₁, ?_⟩
    have h1 : Canon E T m₁ Set.univ := by
      rw [← Set.eq_univ_of_forall (s := Set.Iic m.x) htop]
      exact hc₁
    exact h1
  · obtain ⟨x', hx'⟩ := exists_covBy_of_not_top htop
    have hstep := MStep.advNext (E := E) (S := S) (T := T) m₁ x' hp₁ (hx₁ ▸ hx')
    have hr₂ := hr₁.tail hstep
    have hc₂ : Canon E T m₁ (Set.Iio x') := by
      rw [hx'.Iio_eq]
      exact hc₁
    obtain ⟨m', hr', hp', hs', hk', hv', hc'⟩ := ih x' (hmx ▸ hx'.lt)
      { m₁ with phase := .inner, x := x' } rfl rfl (hF.reach hr₂) (MReach.bounded hr₂ hb) hc₂
    exact ⟨m', hr₂.trans hr', hp', hs'.trans hs₁, hk'.trans hk₁, hv'.trans hv₁, hc'⟩

/-! ### One vertex of the outer loop -/

omit [Finite V] in
/-- The countdown that adds `k + 1` to the next sum. -/
theorem run_addK : ∀ (j : ℕ) (m : MS V), m.phase = .addK → m.j = j → m.tl ≤ Nat.card V →
    m.sig2v + j + 1 ≤ Nat.card V * (Nat.card V + 1) + Nat.card V → m.c2 + 1 ≤ Nat.card V →
    ∃ m', MReach E S T m m' ∧ m'.phase = .nextV ∧ m'.s = m.s ∧ m'.k = m.k ∧ m'.v = m.v := by
  intro j
  induction j with
  | zero =>
    intro m hp hj hl hv hc
    rw [MS.sig2v] at hv
    obtain ⟨h₁, l₁, hinc⟩ := exists_sInc (h := m.th) hl (by omega)
    exact ⟨_, Relation.ReflTransGen.single (MStep.addEnd m h₁ l₁ hp hj hinc hc), rfl, rfl, rfl,
      rfl⟩
  | succ j ih =>
    intro m hp hj hl hv hc
    rw [MS.sig2v] at hv
    obtain ⟨h₁, l₁, hinc⟩ := exists_sInc (h := m.th) hl (by omega)
    have hval := hinc.val
    obtain ⟨m', hr', hp', hs', hk', hv'⟩ := ih { m with j := j, th := h₁, tl := l₁ } hp rfl
      hinc.low_le (show h₁ * (Nat.card V + 1) + l₁ + j + 1 ≤ _ by omega) hc
    exact ⟨m', Relation.ReflTransGen.head (MStep.addLoop m j h₁ l₁ hp hj hinc) hr', hp', hs',
      hk', hv'⟩

/-- The canonical scan of one vertex `v` of the outer loop, and what follows:
either the outer loop is ready to move on, or `v` has two shortest paths and
the machine gives up on the source. -/
theorem run_v {m : MS V} (hp : m.phase = .inner) (hF : F E S T m) (hb : m.Bounded)
    (hc : Canon E T m (Set.Iio m.x)) :
    (∃ m', MReach E S T m m' ∧ m'.phase = .nextV ∧ m'.s = m.s ∧ m'.k = m.k ∧ m'.v = m.v) ∨
      (¬MinUniqueFrom E m.s ∧
        ∀ s', m.s ⋖ s' → ∃ m', MReach E S T m m' ∧ m'.phase = .pick ∧ m'.s = s') := by
  obtain ⟨m₁, hr₁, hp₁, hs₁, hk₁, hv₁, hc₁⟩ := run_scan m.x m rfl hp hF hb hc
  have hF₁ : FAt E S T .check m₁ := by rw [← hp₁]; exact hF.reach hr₁
  have hb₁ := MReach.bounded hr₁ hb
  obtain ⟨hst, hvi, -⟩ := hF₁
  rw [Canon, Set.inter_univ] at hc₁
  have hcnt : m₁.cnt = m₁.c := by rw [hc₁.2.2.1, hst.2.1]
  have hrs : m₁.rsv = m₁.sigv := by rw [hc₁.2.2.2.1, hst.2.2.1, sumd]
  obtain ⟨hh, hl⟩ := sv_inj hb₁.rl hb₁.sl hrs
  obtain ⟨hfv, hnin, hft⟩ := hc₁.flags hst hcnt hrs
  have hcases : m₁.fv = true ∨ m₁.nin = 0 ∨ (m₁.fv = false ∧ m₁.nin = 1) ∨
      (m₁.fv = false ∧ m₁.nin = 2) := by
    generalize m₁.fv = a
    generalize m₁.nin = c
    revert a c
    decide
  rcases hcases with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨_, hr₁.tail (MStep.checkOld m₁ hp₁ hcnt hh hl (Or.inl h)), rfl, hs₁, hk₁, hv₁⟩
  · exact Or.inl ⟨_, hr₁.tail (MStep.checkOld m₁ hp₁ hcnt hh hl (Or.inr h)), rfl, hs₁, hk₁, hv₁⟩
  · -- the vertex enters the next ball
    have hstep := MStep.checkNew (E := E) (S := S) (T := T) m₁ hp₁ hcnt hh hl h h'
    have hr₂ := hr₁.tail hstep
    obtain ⟨hst₂, hvc, -, -, hvs, -, i, hij, hsig⟩ :
        FAt E S T .addK { m₁ with phase := .addK, j := m₁.k } := hF.reach hr₂
    change i + m₁.k = m₁.k at hij
    change m₁.sig2v = m₁.sigv +
      (m₁.k + 1) * (sphere E m₁.s (m₁.k + 1) ∩ Set.Iio m₁.v).ncard + i at hsig
    change m₁.c2 = m₁.c + (sphere E m₁.s (m₁.k + 1) ∩ Set.Iio m₁.v).ncard at hvc
    have hsub : insert m₁.v (sphere E m₁.s (m₁.k + 1) ∩ Set.Iio m₁.v) ⊆
        sphere E m₁.s (m₁.k + 1) := Set.insert_subset hvs Set.inter_subset_left
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hnot : m₁.v ∉ sphere E m₁.s (m₁.k + 1) ∩ Set.Iio m₁.v := fun h => lt_irrefl _ h.2
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)] at h1
    have h2 := ncard_ball_succ (E := E) (s := m₁.s) m₁.k
    have h3 := Set.ncard_le_card (ball E m₁.s (m₁.k + 1))
    have h4 := succ_le_ncard_ball (E := E) (s := m₁.s) (k := m₁.k + 1) ⟨_, hvs⟩
    have h5 := sumd_ball_succ (E := E) (s := m₁.s) m₁.k
    have h6 : (m₁.k + 1) * ((sphere E m₁.s (m₁.k + 1) ∩ Set.Iio m₁.v).ncard + 1) ≤
        (m₁.k + 1) * (sphere E m₁.s (m₁.k + 1)).ncard := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add_one] at h6
    have h7 := sumd_ball_le (E := E) (s := m₁.s) (m₁.k + 1)
    have h8 : (m₁.k + 1) * (ball E m₁.s (m₁.k + 1)).ncard ≤ Nat.card V * Nat.card V :=
      Nat.mul_le_mul (by omega) h3
    have h9 := hst.2.1
    have h10 := hst.2.2.1
    obtain ⟨m', hr', hp', hs', hk', hv'⟩ := run_addK (E := E) (S := S) (T := T) m₁.k
      { m₁ with phase := .addK, j := m₁.k } rfl rfl hb₁.tl
      (le_bound (show m₁.sig2v + m₁.k + 1 ≤ _ by omega)) (show m₁.c2 + 1 ≤ _ by omega)
    exact Or.inl ⟨m', hr₂.trans hr', hp', hs'.trans hs₁, hk'.trans hk₁, hv'.trans hv₁⟩
  · -- two shortest paths
    refine Or.inr ⟨?_, fun s' hs' => ?_⟩
    · intro hmu
      rw [h'] at hnin
      have h2 : 1 < {u | u ∈ sphere E m₁.s m₁.k ∧ E u m₁.v}.ncard := by
        have : (2 : ℕ) = min 2 {u | u ∈ sphere E m₁.s m₁.k ∧ E u m₁.v}.ncard := hnin
        omega
      obtain ⟨u, u', hu, hu', hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h2
      have hnb : m₁.v ∉ ball E m₁.s m₁.k := fun hmem => by
        rw [hfv.mpr hmem] at h
        exact absurd h (by simp)
      have hsph : m₁.v ∈ sphere E m₁.s (m₁.k + 1) :=
        (mem_sphere_succ_iff hnb).mpr ⟨u, hu.1, hu.2⟩
      rw [← hs₁] at hmu
      exact hne (hmu m₁.v u u' ((sp_iff_of_mem_sphere hsph).mpr hu)
        ((sp_iff_of_mem_sphere hsph).mpr hu'))
    · exact ⟨_, hr₁.tail (MStep.checkRej m₁ s' hp₁ hcnt hh hl h h' (hs₁ ▸ hs')), rfl, rfl⟩

/-! ### The outer loop -/

/-- The outer loop runs to the end of the stage, unless some vertex has two
shortest paths. -/
theorem run_vloop : ∀ (v : V) (m : MS V), m.v = v → m.phase = .inner → F E S T m → m.Bounded →
    (∀ z, m.x ≤ z) → Canon E T m (Set.Iio m.x) →
    (∃ m', MReach E S T m m' ∧ m'.phase = .stageEnd ∧ m'.s = m.s ∧ m'.k = m.k) ∨
      (¬MinUniqueFrom E m.s ∧
        ∀ s', m.s ⋖ s' → ∃ m', MReach E S T m m' ∧ m'.phase = .pick ∧ m'.s = s') := by
  intro v
  refine wellFounded_gt.induction (C := fun v => ∀ m : MS V, m.v = v → m.phase = .inner →
    F E S T m → m.Bounded → (∀ z, m.x ≤ z) → Canon E T m (Set.Iio m.x) →
    (∃ m', MReach E S T m m' ∧ m'.phase = .stageEnd ∧ m'.s = m.s ∧ m'.k = m.k) ∨
      (¬MinUniqueFrom E m.s ∧
        ∀ s', m.s ⋖ s' → ∃ m', MReach E S T m m' ∧ m'.phase = .pick ∧ m'.s = s')) v ?_
  intro v ih m hmv hp hF hb hx hc
  rcases run_v hp hF hb hc with ⟨m₁, hr₁, hp₁, hs₁, hk₁, hv₁⟩ | h
  · by_cases htop : ∀ z, z ≤ m.v
    · exact Or.inl ⟨_, hr₁.tail (MStep.lastV m₁ hp₁ (hv₁ ▸ htop)), rfl, hs₁, hk₁⟩
    · obtain ⟨v', hv'⟩ := exists_covBy_of_not_top htop
      have hstep := MStep.nextV (E := E) (S := S) (T := T) m₁ v' m.x hp₁ (hv₁ ▸ hv') hx
      have hr₂ := hr₁.tail hstep
      rcases ih v' (hmv ▸ hv'.lt) _ rfl rfl (hF.reach hr₂) (MReach.bounded hr₂ hb) hx
        (canon_start hx rfl rfl rfl rfl (by simp [MS.rsv])) with
        ⟨m', hr', hp', hs', hk'⟩ | ⟨hmu, hrej⟩
      · exact Or.inl ⟨m', hr₂.trans hr', hp', hs'.trans hs₁, hk'.trans hk₁⟩
      · refine Or.inr ⟨hs₁ ▸ hmu, fun s' hs' => ?_⟩
        obtain ⟨m', hr', hp', hs''⟩ := hrej s' (hs₁ ▸ hs')
        exact ⟨m', hr₂.trans hr', hp', hs''⟩
  · exact Or.inr h

/-! ### The stages -/

omit [Finite V] in
/-- The end of the last stage: the ball has stopped growing, and the machine
accepts or gives up on the source according to the target flag. -/
theorem run_stage_end {m m₁ : MS V} (hr₁ : MReach E S T m m₁) (hp₁ : m₁.phase = .stageEnd)
    (hs₁ : m₁.s = m.s) (hst : StageI E S m₁) (hft : FtI E T m₁)
    (hempty : sphere E m₁.s (m₁.k + 1) = ∅) (hcc : m₁.c2 = m₁.c) :
    (Good E S T m.s → ∃ m', MTgt m' ∧ MReach E S T m m') ∧
      (¬Good E S T m.s →
        ∀ s', m.s ⋖ s' → ∃ m', MReach E S T m m' ∧ m'.phase = .pick ∧ m'.s = s') := by
  have hmu : MinUniqueFrom E m₁.s := hst.2.2.2.minUniqueFrom hempty
  by_cases hf : m₁.ft = true
  · refine ⟨fun _ => ⟨{ m₁ with phase := .accept }, rfl,
      hr₁.tail (MStep.acc m₁ hp₁ hcc hf)⟩, fun hg => ?_⟩
    obtain ⟨y, hy, hT⟩ := hft.mp hf
    exact absurd (hs₁ ▸ (⟨hst.1, hmu, y, hT, hy.1⟩ : Good E S T m₁.s)) hg
  · refine ⟨fun hg => ?_, fun _ s' hs' => ?_⟩
    · rw [← hs₁] at hg
      obtain ⟨-, -, t, hT, hreach⟩ := hg
      exact absurd (hft.mpr ⟨t, hreach.mem_ball_of_sphere_eq_empty hempty, hT⟩) hf
    · exact ⟨_, hr₁.tail (MStep.stageRej m₁ s' hp₁ hcc (by simpa using hf) (hs₁ ▸ hs')), rfl,
        rfl⟩

/-- From the start of a stage, the machine accepts if the source is the right
one, and otherwise moves on to the next source. -/
theorem run_stage : ∀ (d : ℕ) (m : MS V), m.k + d = Nat.card V → m.phase = .inner →
    F E S T m → m.Bounded → (∀ z, m.x ≤ z) → Canon E T m (Set.Iio m.x) →
    (Good E S T m.s → ∃ m', MTgt m' ∧ MReach E S T m m') ∧
      (¬Good E S T m.s →
        ∀ s', m.s ⋖ s' → ∃ m', MReach E S T m m' ∧ m'.phase = .pick ∧ m'.s = s') := by
  intro d
  induction d with
  | zero =>
    intro m hk hp hF hb hx hc
    rcases run_vloop m.v m rfl hp hF hb hx hc with ⟨m₁, hr₁, hp₁, hs₁, hk₁⟩ | ⟨hmu, hrej⟩
    · obtain ⟨hst, ⟨hvc, -, -⟩, hft⟩ : FAt E S T .stageEnd m₁ := by
        rw [← hp₁]; exact hF.reach hr₁
      rw [VC, Set.inter_univ] at hvc
      have hempty : sphere E m₁.s (m₁.k + 1) = ∅ := by
        by_contra hne
        have h4 := succ_le_ncard_ball (E := E) (s := m₁.s) (k := m₁.k + 1)
          (Set.nonempty_iff_ne_empty.mpr hne)
        have h3 := Set.ncard_le_card (ball E m₁.s (m₁.k + 1))
        omega
      have hcc : m₁.c2 = m₁.c := by rw [hvc, hempty, Set.ncard_empty, Nat.add_zero]
      exact run_stage_end hr₁ hp₁ hs₁ hst hft hempty hcc
    · exact ⟨fun hg => absurd hg.2.1 hmu, fun _ => hrej⟩
  | succ d ih =>
    intro m hk hp hF hb hx hc
    rcases run_vloop m.v m rfl hp hF hb hx hc with ⟨m₁, hr₁, hp₁, hs₁, hk₁⟩ | ⟨hmu, hrej⟩
    · obtain ⟨hst, ⟨hvc, -, -⟩, hft⟩ : FAt E S T .stageEnd m₁ := by
        rw [← hp₁]; exact hF.reach hr₁
      rw [VC, Set.inter_univ] at hvc
      by_cases hcc : m₁.c2 = m₁.c
      · have hempty : sphere E m₁.s (m₁.k + 1) = ∅ := by
          rw [← Set.ncard_eq_zero (Set.toFinite _)]
          omega
        exact run_stage_end hr₁ hp₁ hs₁ hst hft hempty hcc
      · have hstep := MStep.nextStage (E := E) (S := S) (T := T) m₁ m.x hp₁ hcc hx (by omega)
        have hr₂ := hr₁.tail hstep
        obtain ⟨h1, h2⟩ := ih _ (show m₁.k + 1 + d = Nat.card V by omega) rfl (hF.reach hr₂)
          (MReach.bounded hr₂ hb) hx (canon_start hx rfl rfl rfl rfl (by simp [MS.rsv]))
        refine ⟨fun hg => ?_, fun hg s' hs' => ?_⟩
        · obtain ⟨m', ht, hr'⟩ := h1 (hs₁ ▸ hg)
          exact ⟨m', ht, hr₂.trans hr'⟩
        · obtain ⟨m', hr', hp', hs''⟩ := h2 (hs₁ ▸ hg) s' (hs₁ ▸ hs')
          exact ⟨m', hr₂.trans hr', hp', hs''⟩
    · exact ⟨fun hg => absurd hg.2.1 hmu, fun _ => hrej⟩

/-! ### The sources -/

/-- One candidate source: the machine accepts if it is the right one, and
otherwise moves on to the next vertex. -/
theorem run_source {m : MS V} (hp : m.phase = .pick) (hb : m.Bounded) :
    (Good E S T m.s → ∃ m', MTgt m' ∧ MReach E S T m m') ∧
      (¬Good E S T m.s →
        ∀ s', m.s ⋖ s' → ∃ m', MReach E S T m m' ∧ m'.phase = .pick ∧ m'.s = s') := by
  have hF : F E S T m := by
    change FAt E S T m.phase m
    rw [hp]
    trivial
  by_cases hS : S m.s
  · have : Nonempty V := ⟨m.s⟩
    obtain ⟨b, hbot⟩ := exists_bot (V := V)
    have hr := Relation.ReflTransGen.single
      (MStep.pickStart (E := E) (S := S) (T := T) m b hp hS hbot)
    obtain ⟨h1, h2⟩ := run_stage (E := E) (S := S) (T := T) (Nat.card V) _
      (show 0 + Nat.card V = Nat.card V by omega) rfl (hF.reach hr) (MReach.bounded hr hb) hbot
      (canon_start hbot rfl rfl rfl rfl (by simp [MS.rsv]))
    refine ⟨fun hg => ?_, fun hg s' hs' => ?_⟩
    · obtain ⟨m', ht, hr'⟩ := h1 hg
      exact ⟨m', ht, hr.trans hr'⟩
    · obtain ⟨m', hr', hp', hs''⟩ := h2 hg s' hs'
      exact ⟨m', hr.trans hr', hp', hs''⟩
  · exact ⟨fun hg => absurd hg.1 hS, fun _ s' hs' =>
      ⟨_, Relation.ReflTransGen.single (MStep.pickSkip m s' hp hS hs'), hp, rfl⟩⟩

/-- The loop over the sources: the machine accepts as soon as a candidate at or
after the current one is the right one. -/
theorem run_sources : ∀ (s : V) (m : MS V), m.s = s → m.phase = .pick → m.Bounded →
    (∃ g, m.s ≤ g ∧ Good E S T g) → ∃ m', MTgt m' ∧ MReach E S T m m' := by
  intro s
  refine wellFounded_gt.induction (C := fun s => ∀ m : MS V, m.s = s → m.phase = .pick →
    m.Bounded → (∃ g, m.s ≤ g ∧ Good E S T g) → ∃ m', MTgt m' ∧ MReach E S T m m') s ?_
  intro s ih m hms hp hb ⟨g, hle, hg⟩
  by_cases hgood : Good E S T m.s
  · exact (run_source hp hb).1 hgood
  · have hlt : m.s < g := lt_of_le_of_ne hle fun e => hgood (e ▸ hg)
    obtain ⟨s', hs'⟩ := exists_covBy_of_not_top (x := m.s)
      fun h => absurd hlt (not_lt.mpr (h g))
    obtain ⟨m₁, hr₁, hp₁, hs₁⟩ := (run_source hp hb).2 hgood s' hs'
    have hle' : s' ≤ g := not_lt.mp (hs'.2 hlt)
    obtain ⟨m', ht, hr'⟩ := ih s' (hms ▸ hs'.lt) m₁ hs₁ hp₁ (MReach.bounded hr₁ hb)
      ⟨g, hs₁ ▸ hle', hg⟩
    exact ⟨m', ht, hr₁.trans hr'⟩

/-- **Completeness**: if some marked source is such that the graph is
min-unique from it and it reaches a target, the machine accepts. -/
theorem complete (h : ∃ s, Good E S T s) :
    ∃ m m' : MS V, MSrc m ∧ MTgt m' ∧ MReach E S T m m' := by
  obtain ⟨g, hg⟩ := h
  have : Nonempty V := ⟨g⟩
  obtain ⟨b, hb⟩ := exists_bot (V := V)
  have hsrc : MSrc (⟨.pick, false, 0, false, b, b, b, b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ :
      MS V) :=
    ⟨rfl, rfl, rfl, rfl, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨m', ht, hr⟩ := run_sources b _ rfl rfl hsrc.bounded ⟨g, hb g, hg⟩
  exact ⟨_, m', hsrc, ht, hr⟩

end Complete

/-- Renaming the vertices does not change what the machine looks for. -/
theorem good_map {V W : Type} (e : V ≃ W) {E : V → V → Prop} {E' : W → W → Prop}
    {S T : V → Prop} {S' T' : W → Prop} (hE : ∀ a b, E a b ↔ E' (e a) (e b))
    (hS : ∀ a, S a ↔ S' (e a)) (hT : ∀ a, T a ↔ T' (e a)) (s : V) :
    Good E' S' T' (e s) ↔ Good E S T s := by
  refine and_congr (hS s).symm (and_congr (minUniqueFrom_map e hE) ⟨?_, ?_⟩)
  · rintro ⟨t, ht, hst⟩
    rw [← e.apply_symm_apply t] at ht hst
    exact ⟨_, (hT _).mpr ht, (reach_map e hE).mp hst⟩
  · rintro ⟨t, ht, hst⟩
    exact ⟨e t, (hT t).mp ht, (reach_map e hE).mpr hst⟩

end MinUnique

end DescriptiveComplexity
