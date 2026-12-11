/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Sound
public import DescriptiveComplexity.UnambiguousWalk

/-!
# The Reinhardt–Allender machine is unambiguous

The machine of `DescriptiveComplexity.MinUnique.MStep` has at most one
accepting run, on every graph, min-unique or not
(`DescriptiveComplexity.MinUnique.unambiguous`).

The proof goes through the list-free form of unambiguity
(`DescriptiveComplexity.unambiguousWalk_iff`): there is one initial state, the
accepting states have no successor, and what is left is that a *useful* state –
one that an initial state reaches and that reaches an accepting state – has at
most one useful successor. Away from the scan the machine is deterministic
outright. In the scan it makes two kinds of choices, to skip a vertex or to
certify it and which edge to follow backwards, and for those usefulness is
what decides.

A useful state satisfies the invariant of soundness
(`DescriptiveComplexity.MinUnique.F`), which looks back: a set `C` of vertices
certified so far, by walks of lengths `l`. It also satisfies an invariant that
looks forward (`DescriptiveComplexity.MinUnique.P`): since the run goes on to
pass the two checks of the scan, there is a set `C'` of vertices still to be
certified, and the count and the sum have room for them. Put together, the
two leave no room at all (`DescriptiveComplexity.MinUnique.split_exact`): `C`
is the ball restricted to what has been scanned, and every walk is a shortest
one. So a useful scan state has skipped exactly the vertices outside the ball,
and a useful walk state stands on a shortest path, where the next vertex
backwards is the shortest-path predecessor – unique, the stage having checked
it.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

section Unambiguous

variable {V : Type} [LinearOrder V] [Finite V] (E : V → V → Prop) (S T : V → Prop)

/-! ### The invariant that looks forward -/

/-- What a state of the scan must satisfy to pass the two checks: a set `C'`
of vertices still to be certified, for which the count and the sum have
room. -/
def PAt : Phase → MS V → Prop
  | .inner, m => ∃ C' : Set V, C' ⊆ ball E m.s m.k ∩ Set.Ici m.x ∧ m.c = m.cnt + C'.ncard ∧
      m.rsv + sumd E m.s C' ≤ m.sigv
  | .walk, m => ∃ (i' : ℕ) (C' : Set V), i' ≤ m.j ∧ Steps E i' m.s m.w ∧
      C' ⊆ ball E m.s m.k ∩ Set.Ioi m.x ∧ m.c = m.cnt + 1 + C'.ncard ∧
      m.rsv + i' + sumd E m.s C' ≤ m.sigv
  | .certDone, m => ∃ C' : Set V, C' ⊆ ball E m.s m.k ∩ Set.Ioi m.x ∧
      m.c = m.cnt + 1 + C'.ncard ∧ m.rsv + sumd E m.s C' ≤ m.sigv
  | .adv, m => ∃ C' : Set V, C' ⊆ ball E m.s m.k ∩ Set.Ioi m.x ∧ m.c = m.cnt + C'.ncard ∧
      m.rsv + sumd E m.s C' ≤ m.sigv
  | .check, m => m.cnt = m.c ∧ m.rsv = m.sigv
  | _, _ => True

/-- **The invariant that looks forward.** -/
def P (m : MS V) : Prop := PAt E m.phase m

variable {E S T}

/-- The forward-looking invariant travels backwards along a step. -/
theorem P.step {m m' : MS V} (h : MStep E S T m m') (hP : P E m') : P E m := by
  change PAt E m.phase m
  cases h with
  | skip hp =>
    rw [hp]
    obtain ⟨C', hC', hc, hsum⟩ : PAt E .adv _ := hP
    exact ⟨C', hC'.trans (Set.inter_subset_inter_right _ Set.Ioi_subset_Ici_self), hc, hsum⟩
  | enter hp =>
    rw [hp]
    obtain ⟨i', C', hi', hst, hC', hc, hsum⟩ : PAt E .walk _ := hP
    change i' ≤ m.k at hi'
    change Steps E i' m.s m.x at hst
    change m.rsv + i' + sumd E m.s C' ≤ m.sigv at hsum
    change m.c = m.cnt + 1 + C'.ncard at hc
    have hx : m.x ∉ C' := fun h => lt_irrefl _ (hC' h).2
    refine ⟨insert m.x C', Set.insert_subset ⟨hst.mem_ball hi', Set.mem_Ici.mpr le_rfl⟩
      (hC'.trans (Set.inter_subset_inter_right _ Set.Ioi_subset_Ici_self)), ?_, ?_⟩
    · rw [Set.ncard_insert_of_notMem hx (Set.toFinite _)]
      omega
    · rw [sumd, finsum_mem_insert _ hx (Set.toFinite _)]
      have := hst.dist_le
      rw [sumd] at hsum
      omega
  | back w' j' h' l' hp he hj hr =>
    rw [hp]
    have hP' : PAt E m.phase _ := hP
    rw [hp] at hP'
    obtain ⟨i', C', hi', hst, hC', hc, hsum⟩ := hP'
    change i' ≤ j' at hi'
    change h' * (Nat.card V + 1) + l' + i' + sumd E m.s C' ≤ m.sigv at hsum
    refine ⟨i' + 1, C', by omega, Steps.tail hst he, hC', hc, ?_⟩
    have := hr.val
    rw [MS.rsv]
    omega
  | arrive hp hw =>
    rw [hp]
    obtain ⟨C', hC', hc, hsum⟩ : PAt E .certDone _ := hP
    exact ⟨0, C', Nat.zero_le _, hw.symm, hC', hc, hsum⟩
  | cert hp hc =>
    rw [hp]
    obtain ⟨C', hC', hc', hsum⟩ : PAt E .adv _ := hP
    change m.c = m.cnt + 1 + C'.ncard at hc'
    exact ⟨C', hC', hc', hsum⟩
  | advNext x' hp hx =>
    rw [hp]
    obtain ⟨C', hC', hc', hsum⟩ : PAt E .inner _ := hP
    change C' ⊆ ball E m.s m.k ∩ Set.Ici x' at hC'
    rw [← hx.Ioi_eq] at hC'
    exact ⟨C', hC', hc', hsum⟩
  | advLast hp hx =>
    rw [hp]
    obtain ⟨hc', hsum⟩ : PAt E .check _ := hP
    refine ⟨∅, Set.empty_subset _, ?_, ?_⟩
    · rw [Set.ncard_empty]
      exact hc'.symm
    · rw [sumd, finsum_mem_empty]
      exact hsum.le
  | checkOld hp hc hh hl hf =>
    rw [hp]
    exact ⟨hc, by rw [MS.rsv, MS.sigv, hh, hl]⟩
  | checkNew hp hc hh hl hf hn =>
    rw [hp]
    exact ⟨hc, by rw [MS.rsv, MS.sigv, hh, hl]⟩
  | checkRej s' hp hc hh hl hf hn hs =>
    rw [hp]
    exact ⟨hc, by rw [MS.rsv, MS.sigv, hh, hl]⟩
  | pickSkip s' hp hS hs => rw [hp]; trivial
  | pickStart b hp hS hb => rw [hp]; trivial
  | addLoop j' h' l' hp hj hr => rw [hp]; trivial
  | addEnd h' l' hp hj hr hc => rw [hp]; trivial
  | nextV v' b hp hv hb => rw [hp]; trivial
  | lastV hp hv => rw [hp]; trivial
  | nextStage b hp hc hb hk => rw [hp]; trivial
  | acc hp hc hf => rw [hp]; trivial
  | stageRej s' hp hc hf hs => rw [hp]; trivial

omit [Finite V] in
theorem P.of_tgt {m : MS V} (h : MTgt m) : P E m := by
  change PAt E m.phase m
  rw [show m.phase = .accept from h]
  trivial

/-- A state that reaches acceptance satisfies the forward-looking
invariant. -/
theorem P.of_reach {m t : MS V} (h : MReach E S T m t) (ht : MTgt t) : P E m := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact P.of_tgt ht
  | head hstep _ ih => exact P.step hstep ih

/-! ### Useful states -/

variable (E S T) in
/-- A state on an accepting run. -/
abbrev Useful (m : MS V) : Prop := UsefulNode (MStep E S T) MSrc MTgt m

theorem Useful.F {m : MS V} (h : Useful E S T m) : F E S T m := by
  obtain ⟨⟨s, hs, hsm⟩, -⟩ := h
  exact (F.of_src hs).reach hsm

theorem Useful.P {m : MS V} (h : Useful E S T m) : P E m := by
  obtain ⟨-, t, ht, hmt⟩ := h
  exact P.of_reach hmt ht

/-! ### Exactness in the middle of a scan -/

/-- A useful scan state about to deal with `x` has certified exactly the
vertices of the ball before `x`. -/
theorem inner_exact {m : MS V} (hF : FAt E S T .inner m) (hP : PAt E .inner m) :
    m.cnt = (ball E m.s m.k ∩ Set.Iio m.x).ncard := by
  obtain ⟨hst, -, C, l, hsub, hl, hcn, hsum, -⟩ := hF
  obtain ⟨C', hC', hc, hsum'⟩ := hP
  have hCB : C ⊆ ball E m.s m.k := fun y hy => (hl y hy).1.mem_ball (hl y hy).2
  have hdisj : Disjoint C C' :=
    Set.disjoint_left.mpr fun y hy hy' => absurd (hsub hy) (not_lt.mpr (hC' hy').2)
  obtain ⟨hU, -, -⟩ := split_exact (d := dist E m.s) (e := 0) hCB
    (hC'.trans Set.inter_subset_left) hdisj (by rw [← hst.2.1, hc, hcn])
    (fun y hy => (hl y hy).1.dist_le) (by
      have := hst.2.2.1
      rw [sumd] at this hsum'
      omega)
  rw [hcn, eq_inter_of_union hU hsub fun y hy => not_lt.mpr (hC' hy).2]

/-- A useful scan state that has dealt with `x` has certified exactly the
vertices of the ball up to `x`. -/
theorem adv_exact {m : MS V} (hF : FAt E S T .adv m) (hP : PAt E .adv m) :
    m.cnt = (ball E m.s m.k ∩ Set.Iic m.x).ncard := by
  obtain ⟨hst, -, C, l, hsub, hl, hcn, hsum, -⟩ := hF
  obtain ⟨C', hC', hc, hsum'⟩ := hP
  have hCB : C ⊆ ball E m.s m.k := fun y hy => (hl y hy).1.mem_ball (hl y hy).2
  have hdisj : Disjoint C C' :=
    Set.disjoint_left.mpr fun y hy hy' => absurd (hsub hy) (not_le.mpr (hC' hy').2)
  obtain ⟨hU, -, -⟩ := split_exact (d := dist E m.s) (e := 0) hCB
    (hC'.trans Set.inter_subset_left) hdisj (by rw [← hst.2.1, hc, hcn])
    (fun y hy => (hl y hy).1.dist_le) (by
      have := hst.2.2.1
      rw [sumd] at this hsum'
      omega)
  rw [hcn, eq_inter_of_union hU hsub fun y hy => not_le.mpr (hC' hy).2]

/-- A useful walk state stands on a shortest path to `x`: the walk so far and
the distance of its current vertex add up to the distance of `x`. -/
theorem walk_exact {m : MS V} (hF : FAt E S T .walk m) (hP : PAt E .walk m) :
    StageI E S m ∧ Reach E m.s m.w ∧ dist E m.s m.x ≤ m.k ∧
      ∃ i, i + m.j = m.k ∧ dist E m.s m.w + i = dist E m.s m.x := by
  obtain ⟨hst, -, C, l, i, r, ⟨hsub, hl, hcn, hsum, -⟩, hrs, hsteps, hij⟩ := hF
  obtain ⟨i', C', hi', hst', hC', hc, hsum'⟩ := hP
  have hCB : C ⊆ ball E m.s m.k := fun y hy => (hl y hy).1.mem_ball (hl y hy).2
  have hwalk : Steps E (i' + i) m.s m.x := hst'.trans hsteps
  have hxB : m.x ∈ ball E m.s m.k := hwalk.mem_ball (by omega)
  have hxC' : m.x ∉ C' := fun h => lt_irrefl _ (hC' h).2
  have hdisj : Disjoint C (insert m.x C') := by
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    rcases Set.mem_insert_iff.mp hy' with rfl | hy'
    · exact lt_irrefl _ (hsub hy)
    · exact absurd (hsub hy) (not_lt.mpr (le_of_lt (hC' hy').2))
  have hd := hwalk.dist_le
  obtain ⟨-, he, -⟩ := split_exact (d := dist E m.s) (e := i' + i - dist E m.s m.x) hCB
    (Set.insert_subset hxB (hC'.trans Set.inter_subset_left)) hdisj
    (by rw [Set.ncard_insert_of_notMem hxC' (Set.toFinite _), ← hst.2.1, hc, hcn]; omega)
    (fun y hy => (hl y hy).1.dist_le) (by
      rw [finsum_mem_insert _ hxC' (Set.toFinite _)]
      have := hst.2.2.1
      rw [sumd] at this hsum'
      omega)
  have h1 := hst'.dist_le
  have h2 := hst'.reach.dist_le_add hsteps
  exact ⟨hst, hst'.reach, hxB.2, i, hij, by omega⟩

/-! ### One step out of a phase -/

omit [Finite V] in
theorem MStep.inv_inner {m b : MS V} (h : MStep E S T m b) (hp : m.phase = .inner) :
    b = { m with phase := .adv } ∨ b = { m with phase := .walk, w := m.x, j := m.k } := by
  cases h with
  | skip _ => exact Or.inl rfl
  | enter _ => exact Or.inr rfl
  | _ => simp_all

omit [Finite V] in
theorem MStep.inv_walk {m b : MS V} (h : MStep E S T m b) (hp : m.phase = .walk) :
    (∃ w' j' h' l', E w' m.w ∧ m.j = j' + 1 ∧ SInc (Nat.card V) m.rh m.rl h' l' ∧
        b = { m with w := w', j := j', rh := h', rl := l' }) ∨
      (m.w = m.s ∧ b = { m with phase := .certDone }) := by
  cases h with
  | back w' j' h' l' _ he hj hr => exact Or.inl ⟨w', j', h', l', he, hj, hr, rfl⟩
  | arrive _ hw => exact Or.inr ⟨hw, rfl⟩
  | _ => simp_all

omit [Finite V] in
theorem MStep.phase_ne_accept {m b : MS V} (h : MStep E S T m b) : m.phase ≠ .accept := by
  cases h <;> simp_all

omit [Finite V] in
/-- Away from the two choices of the scan, the machine is deterministic. -/
theorem MStep.functional {m b b' : MS V} (h : MStep E S T m b) (h' : MStep E S T m b')
    (hi : m.phase ≠ .inner) (hw : m.phase ≠ .walk) : b = b' := by
  cases h with
  | pickSkip s' hp hS hs =>
    cases h' with
    | pickSkip s'' _ _ hs' => rw [hs.unique_right hs']
    | pickStart b _ hS' _ => exact absurd hS' hS
    | _ => simp_all
  | pickStart b hp hS hb =>
    cases h' with
    | pickSkip s'' _ hS' _ => exact absurd hS hS'
    | pickStart b' _ _ hb' => rw [le_antisymm (hb b') (hb' b)]
    | _ => simp_all
  | skip hp => exact absurd hp hi
  | enter hp => exact absurd hp hi
  | back w' j' h' l' hp he hj hr => exact absurd hp hw
  | arrive hp hw' => exact absurd hp hw
  | cert hp hc =>
    cases h' with
    | cert _ _ => rfl
    | _ => simp_all
  | advNext x' hp hx =>
    cases h' with
    | advNext x'' _ hx' => rw [hx.unique_right hx']
    | advLast _ hx' => exact absurd hx.lt (not_lt.mpr (hx' x'))
    | _ => simp_all
  | advLast hp hx =>
    cases h' with
    | advNext x'' _ hx' => exact absurd hx'.lt (not_lt.mpr (hx x''))
    | advLast _ _ => rfl
    | _ => simp_all
  | checkOld hp hc hh hl hf =>
    cases h' with
    | checkOld _ _ _ _ _ => rfl
    | checkNew _ _ _ _ hf' hn' => rcases hf with h | h <;> simp_all
    | checkRej s' _ _ _ _ hf' hn' _ => rcases hf with h | h <;> simp_all
    | _ => simp_all
  | checkNew hp hc hh hl hf hn =>
    cases h' with
    | checkOld _ _ _ _ hf' => rcases hf' with h | h <;> simp_all
    | checkNew _ _ _ _ _ _ => rfl
    | checkRej s' _ _ _ _ _ hn' _ => rw [hn] at hn'; exact absurd hn' (by decide)
    | _ => simp_all
  | checkRej s' hp hc hh hl hf hn hs =>
    cases h' with
    | checkOld _ _ _ _ hf' => rcases hf' with h | h <;> simp_all
    | checkNew _ _ _ _ _ hn' => rw [hn] at hn'; exact absurd hn' (by decide)
    | checkRej s'' _ _ _ _ _ _ hs' => rw [hs.unique_right hs']
    | _ => simp_all
  | addLoop j' h₁ l₁ hp hj hr =>
    cases h' with
    | addLoop j'' h₂ l₂ _ hj' hr' =>
      obtain ⟨e1, e2⟩ := hr.unique hr'
      have e3 : j' = j'' := by omega
      rw [e1, e2, e3]
    | addEnd h₂ l₂ _ hj' _ _ => omega
    | _ => simp_all
  | addEnd h₁ l₁ hp hj hr hc =>
    cases h' with
    | addLoop j'' h₂ l₂ _ hj' hr' => omega
    | addEnd h₂ l₂ _ _ hr' _ =>
      obtain ⟨e1, e2⟩ := hr.unique hr'
      rw [e1, e2]
    | _ => simp_all
  | nextV v' b hp hv hb =>
    cases h' with
    | nextV v'' b' _ hv' hb' => rw [hv.unique_right hv', le_antisymm (hb b') (hb' b)]
    | lastV _ hv' => exact absurd hv.lt (not_lt.mpr (hv' v'))
    | _ => simp_all
  | lastV hp hv =>
    cases h' with
    | nextV v'' b' _ hv' _ => exact absurd hv'.lt (not_lt.mpr (hv v''))
    | lastV _ _ => rfl
    | _ => simp_all
  | nextStage b hp hc hb hk =>
    cases h' with
    | nextStage b' _ _ hb' _ => rw [le_antisymm (hb b') (hb' b)]
    | acc _ hc' _ => exact absurd hc' hc
    | stageRej s' _ hc' _ _ => exact absurd hc' hc
    | _ => simp_all
  | acc hp hc hf =>
    cases h' with
    | nextStage b' _ hc' _ _ => exact absurd hc hc'
    | acc _ _ _ => rfl
    | stageRej s' _ _ hf' _ => rw [hf] at hf'; exact absurd hf' (by decide)
    | _ => simp_all
  | stageRej s' hp hc hf hs =>
    cases h' with
    | nextStage b' _ hc' _ _ => exact absurd hc hc'
    | acc _ _ hf' => rw [hf] at hf'; exact absurd hf' (by decide)
    | stageRej s'' _ _ _ hs' => rw [hs.unique_right hs']
    | _ => simp_all

/-! ### The two choices of the scan -/

/-- A useful scan state does not both skip and certify its vertex. -/
theorem not_skip_and_enter {m : MS V} (hp : m.phase = .inner) (hm : Useful E S T m)
    (hb : Useful E S T { m with phase := .adv })
    (hb' : Useful E S T { m with phase := .walk, w := m.x, j := m.k }) : False := by
  have hF : FAt E S T .inner m := by rw [← hp]; exact hm.F
  have hP : PAt E .inner m := by rw [← hp]; exact hm.P
  have h1 := inner_exact hF hP
  have h2 : m.cnt = (ball E m.s m.k ∩ Set.Iic m.x).ncard :=
    adv_exact (m := { m with phase := .adv }) hb.F hb.P
  obtain ⟨i', C', hi', hst, -⟩ : PAt E .walk { m with phase := .walk, w := m.x, j := m.k } :=
    hb'.P
  have hx : m.x ∈ ball E m.s m.k := Steps.mem_ball hst hi'
  have hnot : m.x ∉ ball E m.s m.k ∩ Set.Iio m.x := fun h => lt_irrefl _ h.2
  rw [inter_Iic_of_mem hx, Set.ncard_insert_of_notMem hnot (Set.toFinite _)] at h2
  omega

/-- **A useful state has at most one useful successor.** -/
theorem MStep.det_of_useful {m b b' : MS V} (hm : Useful E S T m) (hb : Useful E S T b)
    (hb' : Useful E S T b') (h : MStep E S T m b) (h' : MStep E S T m b') : b = b' := by
  by_cases hi : m.phase = .inner
  · rcases h.inv_inner hi with rfl | rfl <;> rcases h'.inv_inner hi with rfl | rfl
    · rfl
    · exact (not_skip_and_enter hi hm hb hb').elim
    · exact (not_skip_and_enter hi hm hb' hb).elim
    · rfl
  by_cases hw : m.phase = .walk
  · have hF : FAt E S T .walk m := by rw [← hw]; exact hm.F
    have hP : PAt E .walk m := by rw [← hw]; exact hm.P
    obtain ⟨hst, -, hxk, i, hij, hd⟩ := walk_exact hF hP
    -- a useful successor by an edge backwards is the shortest-path predecessor
    have key : ∀ (w' : V) (j' h₁ l₁ : ℕ), E w' m.w → m.j = j' + 1 →
        Useful E S T { m with w := w', j := j', rh := h₁, rl := l₁ } → SP E m.s w' m.w := by
      intro w' j' h₁ l₁ he hj hu
      have hF' : FAt E S T .walk { m with w := w', j := j', rh := h₁, rl := l₁ } := by
        rw [← hw]; exact hu.F
      have hP' : PAt E .walk { m with w := w', j := j', rh := h₁, rl := l₁ } := by
        rw [← hw]; exact hu.P
      obtain ⟨-, hr', -, i₁, hij₁, hd₁⟩ := walk_exact hF' hP'
      change i₁ + j' = m.k at hij₁
      change dist E m.s w' + i₁ = dist E m.s m.x at hd₁
      exact ⟨he, hr', by omega⟩
    rcases h.inv_walk hw with ⟨w₁, j₁, h₁, l₁, he₁, hj₁, hr₁, rfl⟩ | ⟨hs₁, rfl⟩ <;>
      rcases h'.inv_walk hw with ⟨w₂, j₂, h₂, l₂, he₂, hj₂, hr₂, rfl⟩ | ⟨hs₂, rfl⟩
    · have e1 : w₁ = w₂ := hst.2.2.2 m.w w₁ w₂ (by omega) (key w₁ j₁ h₁ l₁ he₁ hj₁ hb)
        (key w₂ j₂ h₂ l₂ he₂ hj₂ hb')
      obtain ⟨e2, e3⟩ := hr₁.unique hr₂
      have e4 : j₁ = j₂ := by omega
      rw [e1, e2, e3, e4]
    · have := (key w₁ j₁ h₁ l₁ he₁ hj₁ hb).2.2
      rw [hs₂, dist_self] at this
      omega
    · have := (key w₂ j₂ h₂ l₂ he₂ hj₂ hb').2.2
      rw [hs₁, dist_self] at this
      omega
    · rfl
  exact h.functional h' hi hw

/-- **The machine is unambiguous**: on every graph, it has at most one
accepting run. -/
theorem unambiguous : UnambiguousWalk (MStep E S T) MSrc MTgt :=
  unambiguousWalk_iff.mpr ⟨fun _ _ ha hb _ _ => ha.unique hb,
    fun _ _ _ ha hb hc hab hac => MStep.det_of_useful ha hb hc hab hac,
    fun _ _ ha _ _ hab => hab.phase_ne_accept ha⟩

end Unambiguous

end MinUnique

end DescriptiveComplexity
