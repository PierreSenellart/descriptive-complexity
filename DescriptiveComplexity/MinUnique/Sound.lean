/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Machine

/-!
# Soundness of the Reinhardt–Allender machine

Every accepting run of `DescriptiveComplexity.MinUnique.MStep` proves what it
claims: the source it ends on is marked, the graph is min-unique from it, and
it reaches a target (`DescriptiveComplexity.MinUnique.sound`). The proof is a
phase-indexed invariant, `DescriptiveComplexity.MinUnique.F`, preserved by
every step.

The invariant of the scan carries two ghosts: the set `C` of the vertices
certified so far and the length `l y` of the walk that certified `y`
(`DescriptiveComplexity.MinUnique.ScanI`). Nothing forces a run to certify the
right vertices by shortest walks; what the invariant records is that the
count is the size of `C`, the sum is the sum of the `l y`, and the flags say
what `C` and `l` say. At the end of the scan the two checks leave no room
(`DescriptiveComplexity.MinUnique.ScanI.exact`): `C` is the ball and `l` the
distance.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

section Sound

variable {V : Type} [LinearOrder V] [Finite V] (E : V → V → Prop) (S T : V → Prop)

/-! ### The pieces of the invariant -/

/-- What a stage knows: the source is marked, the count and the sum are those
of the ball of radius `k`, and shortest paths are unique up to distance `k`. -/
def StageI (m : MS V) : Prop :=
  S m.s ∧ m.c = (ball E m.s m.k).ncard ∧ m.sigv = sumd E m.s (ball E m.s m.k) ∧
    MinUniqueUpTo E m.s m.k

/-- The count of the next ball, once the outer loop has dealt with the
vertices of `U`. -/
def VC (m : MS V) (U : Set V) : Prop :=
  m.c2 = m.c + (sphere E m.s (m.k + 1) ∩ U).ncard

/-- Shortest paths are unique for the vertices of the next sphere in `U`. -/
def VU (m : MS V) (U : Set V) : Prop :=
  ∀ y ∈ sphere E m.s (m.k + 1) ∩ U, ∀ u u', SP E m.s u y → SP E m.s u' y → u = u'

/-- What the outer loop knows once it has dealt with the vertices of `U`. -/
def VI (m : MS V) (U : Set V) : Prop :=
  VC E m U ∧ m.sig2v = m.sigv + (m.k + 1) * (sphere E m.s (m.k + 1) ∩ U).ncard ∧ VU E m U

/-- What a scan knows, given the set `C` of the vertices it has certified and
the lengths `l` of the certifying walks: `C` lies in the part `U` already
scanned, the count is its size, `r` is the sum of the lengths, and the three
flags say what `C` and `l` say. -/
def ScanI (m : MS V) (C : Set V) (l : V → ℕ) (U : Set V) (r : ℕ) : Prop :=
  C ⊆ U ∧ (∀ y ∈ C, Steps E (l y) m.s y ∧ l y ≤ m.k) ∧ m.cnt = C.ncard ∧
    r = ∑ᶠ y ∈ C, l y ∧ (m.fv = true ↔ m.v ∈ C) ∧
    (m.nin : ℕ) = min 2 {y | y ∈ C ∧ l y = m.k ∧ E y m.v}.ncard ∧
    (m.ft = true ↔ ∃ y ∈ C, T y)

/-- The target flag is exact: it says whether the ball contains a target. -/
def FtI (m : MS V) : Prop := m.ft = true ↔ ∃ y ∈ ball E m.s m.k, T y

/-- The invariant, phase by phase. -/
def FAt : Phase → MS V → Prop
  | .pick, _ => True
  | .inner, m => StageI E S m ∧ VI E m (Set.Iio m.v) ∧
      ∃ C l, ScanI E T m C l (Set.Iio m.x) m.rsv
  | .walk, m => StageI E S m ∧ VI E m (Set.Iio m.v) ∧
      ∃ C l i r, ScanI E T m C l (Set.Iio m.x) r ∧ m.rsv = r + i ∧ Steps E i m.w m.x ∧
        i + m.j = m.k
  | .certDone, m => StageI E S m ∧ VI E m (Set.Iio m.v) ∧
      ∃ C l i r, ScanI E T m C l (Set.Iio m.x) r ∧ m.rsv = r + i ∧ Steps E i m.s m.x ∧
        i + m.j = m.k
  | .adv, m => StageI E S m ∧ VI E m (Set.Iio m.v) ∧
      ∃ C l, ScanI E T m C l (Set.Iic m.x) m.rsv
  | .check, m => StageI E S m ∧ VI E m (Set.Iio m.v) ∧
      ∃ C l, ScanI E T m C l Set.univ m.rsv
  | .addK, m => StageI E S m ∧ VC E m (Set.Iio m.v) ∧ VU E m (Set.Iio m.v) ∧ FtI E T m ∧
      m.v ∈ sphere E m.s (m.k + 1) ∧ (∀ u u', SP E m.s u m.v → SP E m.s u' m.v → u = u') ∧
      ∃ i, i + m.j = m.k ∧
        m.sig2v = m.sigv + (m.k + 1) * (sphere E m.s (m.k + 1) ∩ Set.Iio m.v).ncard + i
  | .nextV, m => StageI E S m ∧ VI E m (Set.Iic m.v) ∧ FtI E T m
  | .stageEnd, m => StageI E S m ∧ VI E m Set.univ ∧ FtI E T m
  | .accept, m => S m.s ∧ MinUniqueFrom E m.s ∧ ∃ t, T t ∧ Reach E m.s t

/-- **The invariant of the machine.** -/
def F (m : MS V) : Prop := FAt E S T m.phase m

variable {E S T}

/-! ### The scan -/

omit [Finite V] in
theorem Iio_eq_empty {b : V} (hb : ∀ z, b ≤ z) : Set.Iio b = ∅ :=
  Set.eq_empty_of_forall_notMem fun z hz => absurd (hb z) (not_le.mpr hz)

omit [LinearOrder V] [Finite V] in
/-- A scan that has certified nothing. -/
theorem scanI_empty {m : MS V} (U : Set V) {l : V → ℕ} {r : ℕ} (h1 : m.cnt = 0)
    (h2 : m.fv = false) (h3 : m.nin = 0) (h4 : m.ft = false) (hr : r = 0) :
    ScanI E T m ∅ l U r := by
  refine ⟨Set.empty_subset _, fun y hy => absurd hy (Set.notMem_empty y), ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Set.ncard_empty]
  · rw [hr, finsum_mem_empty]
  · rw [h2]; simp
  · rw [h3]; simp
  · rw [h4]; simp

/-- The scan certifies one more vertex. -/
theorem ScanI.certify {m m' : MS V} {C : Set V} {l : V → ℕ} {i r : ℕ}
    (hsc : ScanI E T m C l (Set.Iio m.x) r) (hsteps : Steps E i m.s m.x) (hik : i ≤ m.k)
    (hs : m'.s = m.s) (hk : m'.k = m.k) (hv : m'.v = m.v)
    (hcnt : m'.cnt = m.cnt + 1) (hfv : m'.fv = true ↔ m.fv = true ∨ m.x = m.v)
    (hn1 : i = m.k ∧ E m.x m.v → m'.nin = bump m.nin)
    (hn2 : ¬(i = m.k ∧ E m.x m.v) → m'.nin = m.nin)
    (hft : m'.ft = true ↔ m.ft = true ∨ T m.x) :
    ScanI E T m' (insert m.x C) (Function.update l m.x i) (Set.Iic m.x) (r + i) := by
  obtain ⟨hsub, hl, hcn, hr, hf, hn, hft0⟩ := hsc
  have hxC : m.x ∉ C := fun h => lt_irrefl _ (hsub h)
  have hne : ∀ y ∈ C, y ≠ m.x := fun y hy e => hxC (e ▸ hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.insert_subset (Set.mem_Iic.mpr le_rfl) (hsub.trans Set.Iio_subset_Iic_self)
  · intro y hy
    rw [hs, hk]
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · rw [Function.update_self]
      exact ⟨hsteps, hik⟩
    · rw [Function.update_of_ne (hne y hy)]
      exact hl y hy
  · rw [hcnt, hcn, Set.ncard_insert_of_notMem hxC (Set.toFinite _)]
  · rw [finsum_mem_insert _ hxC (Set.toFinite _), Function.update_self, hr, add_comm]
    congr 1
    exact finsum_mem_congr rfl fun y hy => (Function.update_of_ne (hne y hy) _ _).symm
  · rw [hfv, hf, hv, Set.mem_insert_iff]
    exact ⟨fun h => h.elim Or.inr fun e => Or.inl e.symm,
      fun h => h.elim (fun e => Or.inr e.symm) Or.inl⟩
  · rw [hk, hv]
    by_cases hcond : i = m.k ∧ E m.x m.v
    · have hset : {y | y ∈ insert m.x C ∧ Function.update l m.x i y = m.k ∧ E y m.v} =
          insert m.x {y | y ∈ C ∧ l y = m.k ∧ E y m.v} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hy, h1, h2⟩
          · exact Or.inl rfl
          · rw [Function.update_of_ne (hne y hy)] at h1
            exact Or.inr ⟨hy, h1, h2⟩
        · rintro (rfl | ⟨hy, h1, h2⟩)
          · exact ⟨Or.inl rfl, by rw [Function.update_self]; exact hcond.1, hcond.2⟩
          · exact ⟨Or.inr hy, by rw [Function.update_of_ne (hne y hy)]; exact h1, h2⟩
      have hxA : m.x ∉ {y | y ∈ C ∧ l y = m.k ∧ E y m.v} := fun h => hxC h.1
      rw [hset, Set.ncard_insert_of_notMem hxA (Set.toFinite _), hn1 hcond, bump_val, hn]
      omega
    · have hset : {y | y ∈ insert m.x C ∧ Function.update l m.x i y = m.k ∧ E y m.v} =
          {y | y ∈ C ∧ l y = m.k ∧ E y m.v} := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hy, h1, h2⟩
          · rw [Function.update_self] at h1
            exact absurd ⟨h1, h2⟩ hcond
          · rw [Function.update_of_ne (hne y hy)] at h1
            exact ⟨hy, h1, h2⟩
        · rintro ⟨hy, h1, h2⟩
          exact ⟨Or.inr hy, by rw [Function.update_of_ne (hne y hy)]; exact h1, h2⟩
      rw [hset, hn2 hcond, hn]
  · rw [hft, hft0, Set.exists_mem_insert]
    exact or_comm

open Classical in
/-- The state after the step that certifies `x`, with its ghosts. -/
theorem ScanI.cert {m : MS V} {C : Set V} {l : V → ℕ} {i r : ℕ}
    (hsc : ScanI E T m C l (Set.Iio m.x) r) (hsteps : Steps E i m.s m.x) (hij : i + m.j = m.k) :
    ScanI E T { m with
        phase := .adv, cnt := m.cnt + 1, fv := m.fv || decide (m.x = m.v),
        nin := if m.j = 0 ∧ E m.x m.v then bump m.nin else m.nin,
        ft := m.ft || decide (T m.x) }
      (insert m.x C) (Function.update l m.x i) (Set.Iic m.x) (r + i) := by
  refine hsc.certify hsteps (by omega) rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp
  · intro hcond
    exact ite_eq_left ⟨by omega, hcond.2⟩
  · intro hcond
    exact ite_eq_right fun hc' => hcond ⟨by omega, hc'.2⟩
  · simp

omit [LinearOrder V] in
/-- **The two checks leave no room**: a scan of all the vertices whose count
is the size of the ball and whose sum is the sum of its distances has
certified exactly the ball, each vertex by a shortest walk. -/
theorem ScanI.exact {m : MS V} {C : Set V} {l : V → ℕ} {U : Set V} {r : ℕ}
    (hst : StageI E S m) (hsc : ScanI E T m C l U r) (hc : m.cnt = m.c) (hr : r = m.sigv) :
    C = ball E m.s m.k ∧ ∀ y ∈ C, l y = dist E m.s y := by
  obtain ⟨-, hl, hcn, hsum, -⟩ := hsc
  have hsub : C ⊆ ball E m.s m.k := fun y hy => (hl y hy).1.mem_ball (hl y hy).2
  have hC : C = ball E m.s m.k :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [← hcn, hc, hst.2.1]) (Set.toFinite _)
  refine ⟨hC, eq_of_sum_eq (fun y hy => (hl y hy).1.dist_le) ?_⟩
  rw [← hsum, hr, hst.2.2.1, sumd, hC]

omit [LinearOrder V] in
/-- What the flags say once the scan has passed its two checks. -/
theorem ScanI.flags {m : MS V} {C : Set V} {l : V → ℕ} {U : Set V} {r : ℕ}
    (hst : StageI E S m) (hsc : ScanI E T m C l U r) (hc : m.cnt = m.c) (hr : r = m.sigv) :
    (m.fv = true ↔ m.v ∈ ball E m.s m.k) ∧
      (m.nin : ℕ) = min 2 {u | u ∈ sphere E m.s m.k ∧ E u m.v}.ncard ∧ FtI E T m := by
  obtain ⟨hC, hl⟩ := hsc.exact hst hc hr
  obtain ⟨-, -, -, -, hf, hn, hft⟩ := hsc
  refine ⟨by rw [hf, hC], ?_, by rw [FtI, hft, hC]⟩
  rw [hn]
  congr 2
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, h1, h2⟩
    rw [hl y hy] at h1
    rw [hC] at hy
    exact ⟨⟨hy.1, h1⟩, h2⟩
  · rintro ⟨hy, h2⟩
    have hyC : y ∈ C := hC ▸ sphere_subset_ball _ hy
    exact ⟨hyC, by rw [hl y hyC]; exact hy.2, h2⟩

/-! ### The outer loop -/

omit [Finite V] in
theorem inter_Iic_of_notMem {A : Set V} {v : V} (hv : v ∉ A) : A ∩ Set.Iic v = A ∩ Set.Iio v := by
  rw [← Set.insert_Iio, Set.inter_insert_of_notMem hv]

omit [Finite V] in
theorem inter_Iic_of_mem {A : Set V} {v : V} (hv : v ∈ A) :
    A ∩ Set.Iic v = insert v (A ∩ Set.Iio v) := by
  rw [← Set.insert_Iio, Set.inter_insert_of_mem hv]

omit [Finite V] in
/-- The outer loop passes a vertex that is not on the next sphere. -/
theorem VI.of_notMem {m : MS V} (h : VI E m (Set.Iio m.v))
    (hv : m.v ∉ sphere E m.s (m.k + 1)) : VI E m (Set.Iic m.v) := by
  unfold VI VC VU at h ⊢
  rw [inter_Iic_of_notMem hv]
  exact h

omit [LinearOrder V] in
/-- A vertex in the ball, or with no in-neighbor on the sphere, is not on the
next sphere. -/
theorem notMem_sphere_of_flags {m : MS V}
    (hfv : m.fv = true ↔ m.v ∈ ball E m.s m.k)
    (hnin : (m.nin : ℕ) = min 2 {u | u ∈ sphere E m.s m.k ∧ E u m.v}.ncard)
    (hf : m.fv = true ∨ m.nin = 0) : m.v ∉ sphere E m.s (m.k + 1) := by
  intro hsph
  have hnb := notMem_ball_of_mem_sphere hsph
  rcases hf with h | h
  · exact hnb (hfv.mp h)
  · obtain ⟨u, hu, huv⟩ := (mem_sphere_succ_iff hnb).mp hsph
    rw [h] at hnin
    have h0 : {u | u ∈ sphere E m.s m.k ∧ E u m.v}.ncard = 0 := by
      have : (0 : ℕ) = min 2 {u | u ∈ sphere E m.s m.k ∧ E u m.v}.ncard := hnin
      omega
    rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
    exact Set.notMem_empty u (h0 ▸ (⟨hu, huv⟩ : u ∈ {u | u ∈ sphere E m.s m.k ∧ E u m.v}))

omit [LinearOrder V] [Finite V] in
/-- A vertex outside the ball with exactly one in-neighbor on the sphere is on
the next sphere, with one shortest-path predecessor. -/
theorem mem_sphere_of_flags {m : MS V}
    (hfv : m.fv = true ↔ m.v ∈ ball E m.s m.k)
    (hnin : (m.nin : ℕ) = min 2 {u | u ∈ sphere E m.s m.k ∧ E u m.v}.ncard)
    (hf : m.fv = false) (hn : m.nin = 1) :
    m.v ∈ sphere E m.s (m.k + 1) ∧ ∀ u u', SP E m.s u m.v → SP E m.s u' m.v → u = u' := by
  have hnb : m.v ∉ ball E m.s m.k := fun h => by rw [hfv.mpr h] at hf; exact absurd hf (by simp)
  rw [hn] at hnin
  have h1 : {u | u ∈ sphere E m.s m.k ∧ E u m.v}.ncard = 1 := by
    have : (1 : ℕ) = min 2 {u | u ∈ sphere E m.s m.k ∧ E u m.v}.ncard := hnin
    omega
  obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp h1
  have hmem : u₀ ∈ {u | u ∈ sphere E m.s m.k ∧ E u m.v} := hu₀ ▸ Set.mem_singleton u₀
  have hsph : m.v ∈ sphere E m.s (m.k + 1) := (mem_sphere_succ_iff hnb).mpr ⟨u₀, hmem.1, hmem.2⟩
  refine ⟨hsph, fun u u' hu hu' => ?_⟩
  have e1 : u ∈ ({u₀} : Set V) := hu₀ ▸ ((sp_iff_of_mem_sphere hsph).mp hu : u ∈ {u | _ ∧ _})
  have e2 : u' ∈ ({u₀} : Set V) := hu₀ ▸ ((sp_iff_of_mem_sphere hsph).mp hu' : u' ∈ {u | _ ∧ _})
  rw [Set.mem_singleton_iff.mp e1, Set.mem_singleton_iff.mp e2]

/-! ### Preservation -/

/-- **Every step preserves the invariant.** -/
theorem F.step {m m' : MS V} (hF : F E S T m) (h : MStep E S T m m') : F E S T m' := by
  cases h with
  | pickSkip s' hp hS hs =>
    change FAt E S T m.phase _
    rw [hp]
    trivial
  | pickStart b hp hS hb =>
    change FAt E S T .inner _
    refine ⟨⟨hS, ?_, ?_, minUniqueUpTo_zero⟩, ⟨?_, ?_, ?_⟩, ∅, fun _ => 0, ?_⟩
    · change 1 = (ball E m.s 0).ncard
      rw [ball_zero, Set.ncard_singleton]
    · change 0 * (Nat.card V + 1) + 0 = sumd E m.s (ball E m.s 0)
      rw [sumd_ball_zero, Nat.zero_mul]
    · change 1 = 1 + (sphere E m.s (0 + 1) ∩ Set.Iio b).ncard
      rw [Iio_eq_empty hb, Set.inter_empty, Set.ncard_empty]
    · change 0 * (Nat.card V + 1) + 0 =
        0 * (Nat.card V + 1) + 0 + (0 + 1) * (sphere E m.s (0 + 1) ∩ Set.Iio b).ncard
      rw [Iio_eq_empty hb, Set.inter_empty, Set.ncard_empty]
    · intro y hy
      change y ∈ sphere E m.s (0 + 1) ∩ Set.Iio b at hy
      rw [Iio_eq_empty hb] at hy
      exact absurd hy.2 (Set.notMem_empty y)
    · exact scanI_empty _ rfl rfl rfl rfl (by simp [MS.rsv])
  | skip hp =>
    have hF' : FAt E S T .inner m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, hsub, hrest⟩ := hF'
    exact ⟨hst, hvi, C, l, hsub.trans Set.Iio_subset_Iic_self, hrest⟩
  | enter hp =>
    have hF' : FAt E S T .inner m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, hsc⟩ := hF'
    exact ⟨hst, hvi, C, l, 0, m.rsv, hsc, rfl, rfl, Nat.zero_add _⟩
  | back w' j' h' l' hp he hj hr =>
    have hF' : FAt E S T .walk m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, i, r, hsc, hrs, hsteps, hij⟩ := hF'
    change FAt E S T m.phase _
    rw [hp]
    refine ⟨hst, hvi, C, l, i + 1, r, hsc, ?_, ⟨m.w, he, hsteps⟩, ?_⟩
    · change h' * (Nat.card V + 1) + l' = r + (i + 1)
      have := hr.val
      rw [MS.rsv] at hrs
      omega
    · change i + 1 + j' = m.k
      omega
  | arrive hp hw =>
    have hF' : FAt E S T .walk m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, i, r, hsc, hrs, hsteps, hij⟩ := hF'
    exact ⟨hst, hvi, C, l, i, r, hsc, hrs, hw ▸ hsteps, hij⟩
  | cert hp hc =>
    have hF' : FAt E S T .certDone m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, i, r, hsc, hrs, hsteps, hij⟩ := hF'
    refine ⟨hst, hvi, insert m.x C, Function.update l m.x i, ?_⟩
    change ScanI E T _ _ _ (Set.Iic m.x) m.rsv
    rw [hrs]
    exact hsc.cert hsteps hij
  | advNext x' hp hx =>
    have hF' : FAt E S T .adv m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, hsub, hrest⟩ := hF'
    exact ⟨hst, hvi, C, l, hsub.trans hx.Iio_eq.ge, hrest⟩
  | advLast hp hx =>
    have hF' : FAt E S T .adv m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, hsub, hrest⟩ := hF'
    exact ⟨hst, hvi, C, l, Set.subset_univ _, hrest⟩
  | checkOld hp hc hh hl hf =>
    have hF' : FAt E S T .check m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, hsc⟩ := hF'
    obtain ⟨hfv, hnin, hft⟩ := hsc.flags hst hc (by rw [MS.rsv, MS.sigv, hh, hl])
    exact ⟨hst, hvi.of_notMem (notMem_sphere_of_flags hfv hnin hf), hft⟩
  | checkNew hp hc hh hl hf hn =>
    have hF' : FAt E S T .check m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, C, l, hsc⟩ := hF'
    obtain ⟨hfv, hnin, hft⟩ := hsc.flags hst hc (by rw [MS.rsv, MS.sigv, hh, hl])
    obtain ⟨hsph, huniq⟩ := mem_sphere_of_flags hfv hnin hf hn
    exact ⟨hst, hvi.1, hvi.2.2, hft, hsph, huniq, 0, Nat.zero_add _, hvi.2.1⟩
  | checkRej s' hp hc hh hl hf hn hs => trivial
  | addLoop j' h' l' hp hj hr =>
    have hF' : FAt E S T .addK m := by rw [← hp]; exact hF
    obtain ⟨hst, hvc, hvu, hft, hvs, hun, i, hij, hsig⟩ := hF'
    change FAt E S T m.phase _
    rw [hp]
    refine ⟨hst, hvc, hvu, hft, hvs, hun, i + 1, ?_, ?_⟩
    · change i + 1 + j' = m.k
      omega
    · change h' * (Nat.card V + 1) + l' =
        m.sigv + (m.k + 1) * (sphere E m.s (m.k + 1) ∩ Set.Iio m.v).ncard + (i + 1)
      have := hr.val
      rw [MS.sig2v] at hsig
      omega
  | addEnd h' l' hp hj hr hc =>
    have hF' : FAt E S T .addK m := by rw [← hp]; exact hF
    obtain ⟨hst, hvc, hvu, hft, hvs, hun, i, hij, hsig⟩ := hF'
    have hnot : m.v ∉ sphere E m.s (m.k + 1) ∩ Set.Iio m.v := fun h => lt_irrefl _ h.2
    have hcard : (sphere E m.s (m.k + 1) ∩ Set.Iic m.v).ncard =
        (sphere E m.s (m.k + 1) ∩ Set.Iio m.v).ncard + 1 := by
      rw [inter_Iic_of_mem hvs, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    refine ⟨hst, ⟨?_, ?_, ?_⟩, hft⟩
    · change m.c2 + 1 = m.c + (sphere E m.s (m.k + 1) ∩ Set.Iic m.v).ncard
      rw [hcard, hvc]
      omega
    · change h' * (Nat.card V + 1) + l' =
        m.sigv + (m.k + 1) * (sphere E m.s (m.k + 1) ∩ Set.Iic m.v).ncard
      have := hr.val
      rw [MS.sig2v] at hsig
      rw [hcard]
      have := Nat.mul_add_one (m.k + 1) (sphere E m.s (m.k + 1) ∩ Set.Iio m.v).ncard
      omega
    · intro y hy
      change y ∈ sphere E m.s (m.k + 1) ∩ Set.Iic m.v at hy
      rw [inter_Iic_of_mem hvs] at hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact hun
      · exact hvu y hy
  | nextV v' b hp hv hb =>
    have hF' : FAt E S T .nextV m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, hft⟩ := hF'
    have h1 : VI E m (Set.Iio v') := by rw [hv.Iio_eq]; exact hvi
    exact ⟨hst, h1, ∅, fun _ => 0, scanI_empty _ rfl rfl rfl rfl (by simp [MS.rsv])⟩
  | lastV hp hv =>
    have hF' : FAt E S T .nextV m := by rw [← hp]; exact hF
    obtain ⟨hst, hvi, hft⟩ := hF'
    have h1 : VI E m Set.univ := by rw [← Set.eq_univ_of_forall (s := Set.Iic m.v) hv]; exact hvi
    exact ⟨hst, h1, hft⟩
  | nextStage b hp hc hb hk =>
    have hF' : FAt E S T .stageEnd m := by rw [← hp]; exact hF
    obtain ⟨hst, ⟨hvc, hvs, hvu⟩, hft⟩ := hF'
    rw [VC, Set.inter_univ] at hvc
    rw [Set.inter_univ] at hvs
    change FAt E S T .inner _
    refine ⟨⟨hst.1, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ∅, fun _ => 0, ?_⟩
    · change m.c2 = (ball E m.s (m.k + 1)).ncard
      rw [ncard_ball_succ, ← hst.2.1, hvc]
    · change m.sig2v = sumd E m.s (ball E m.s (m.k + 1))
      rw [sumd_ball_succ, ← hst.2.2.1, hvs]
    · exact hst.2.2.2.succ fun y hy => hvu y ⟨hy, Set.mem_univ y⟩
    · change m.c2 = m.c2 + (sphere E m.s (m.k + 1 + 1) ∩ Set.Iio b).ncard
      rw [Iio_eq_empty hb, Set.inter_empty, Set.ncard_empty, Nat.add_zero]
    · change m.sig2v =
        m.sig2v + (m.k + 1 + 1) * (sphere E m.s (m.k + 1 + 1) ∩ Set.Iio b).ncard
      rw [Iio_eq_empty hb, Set.inter_empty, Set.ncard_empty, Nat.mul_zero, Nat.add_zero]
    · intro y hy
      change y ∈ sphere E m.s (m.k + 1 + 1) ∩ Set.Iio b at hy
      rw [Iio_eq_empty hb] at hy
      exact absurd hy.2 (Set.notMem_empty y)
    · exact scanI_empty _ rfl rfl rfl rfl (by simp [MS.rsv])
  | acc hp hc hf =>
    have hF' : FAt E S T .stageEnd m := by rw [← hp]; exact hF
    obtain ⟨hst, ⟨hvc, -, -⟩, hft⟩ := hF'
    rw [VC, Set.inter_univ] at hvc
    have hempty : sphere E m.s (m.k + 1) = ∅ := by
      rw [← Set.ncard_eq_zero (Set.toFinite _)]
      omega
    obtain ⟨y, hy, hT⟩ := hft.mp hf
    exact ⟨hst.1, hst.2.2.2.minUniqueFrom hempty, y, hT, hy.1⟩
  | stageRej s' hp hc hf hs => trivial

omit [Finite V] in
theorem F.of_src {m : MS V} (h : MSrc m) : F E S T m := by
  change FAt E S T m.phase m
  rw [h.1]
  trivial

theorem F.reach {m m' : MS V} (hF : F E S T m) (h : MReach E S T m m') : F E S T m' := by
  induction h with
  | refl => exact hF
  | tail _ hstep ih => exact ih.step hstep

/-- **Soundness**: if the machine accepts, some marked source is such that the
graph is min-unique from it and it reaches a target. -/
theorem sound {m m' : MS V} (hs : MSrc m) (ht : MTgt m') (h : MReach E S T m m') :
    ∃ s, S s ∧ MinUniqueFrom E s ∧ ∃ t, T t ∧ Reach E s t := by
  have hF : FAt E S T m'.phase m' := (F.of_src hs).reach h
  rw [show m'.phase = .accept from ht] at hF
  exact ⟨m'.s, hF⟩

end Sound

end MinUnique

end DescriptiveComplexity
