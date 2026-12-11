/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Graph
public import Mathlib.Order.Cover
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Reinhardt–Allender machine, abstractly

The unambiguous machine of [Reinhardt and Allender 2000][reinhardt2000making]
for reachability in graphs with unique shortest paths, as a transition
relation on plain data: a finite control, four vertices and eleven numbers.
Nothing here is first-order, and nothing is a register yet.

## The algorithm

The machine tries the marked sources in order. For a source `s` it computes,
stage by stage, two numbers about the ball of radius `k` around `s`: its size
`c` and the sum `Σ` of the distances of its vertices. Knowing both exactly it
can *scan* the vertices in order and, for each, either skip it or certify it by
a guessed walk back to `s` of length at most `k`, counting the certified
vertices and adding up the lengths of the walks. The scan is kept only if the
count is `c` and the sum is `Σ`. The count forces the certified vertices to be
the whole ball; the sum then forces every walk to be a shortest one; and when
shortest paths are unique that leaves the scan a single run. One scan per
vertex `v` tells whether `v` is in the ball and how many in-neighbors it has
at distance exactly `k`: none and `v` is not at distance `k + 1`, one and it
is, with a unique shortest path, two and the graph is not min-unique from `s`,
so the machine gives up on `s` and moves to the next source. This yields the
two numbers of the next stage. When a stage adds no vertex, the ball is all
that `s` reaches, and the machine accepts if the last scan met a target.

## The sums

A sum of distances can be quadratic in the number of vertices, so it is kept
as two numbers, a high part and a low part in base `n + 1`
(`DescriptiveComplexity.MinUnique.SInc` is the increment). Sums are only ever
advanced by one: a walk is followed one edge at a time anyway.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

/-! ### Two-digit sums -/

/-- One increment of a number kept as a high part and a low part in base
`n + 1`, both at most `n`. -/
def SInc (n h l h' l' : ℕ) : Prop :=
  (h' = h ∧ l' = l + 1 ∧ l' ≤ n) ∨ (l = n ∧ l' = 0 ∧ h' = h + 1 ∧ h' ≤ n)

theorem SInc.val {n h l h' l' : ℕ} (hi : SInc n h l h' l') :
    h' * (n + 1) + l' = h * (n + 1) + l + 1 := by
  rcases hi with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
  · rfl
  · rw [Nat.succ_mul]; omega

theorem SInc.unique {n h l h' l' h'' l'' : ℕ} (hi : SInc n h l h' l')
    (hi' : SInc n h l h'' l'') : h' = h'' ∧ l' = l'' := by
  rcases hi with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, rfl, h1⟩ <;>
    rcases hi' with ⟨rfl, rfl, h2⟩ | ⟨h3, rfl, rfl, h2⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

theorem SInc.le {n h l h' l' : ℕ} (hi : SInc n h l h' l') (hh : h ≤ n) : h' ≤ n ∧ l' ≤ n := by
  rcases hi with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, rfl, h1⟩
  · exact ⟨hh, h1⟩
  · exact ⟨h1, Nat.zero_le _⟩

theorem SInc.low_le {n h l h' l' : ℕ} (hi : SInc n h l h' l') : l' ≤ n := by
  rcases hi with ⟨-, -, h1⟩ | ⟨-, rfl, -, -⟩
  · exact h1
  · exact Nat.zero_le _

/-- A two-digit number that is not the largest one can be incremented. -/
theorem exists_sInc {n h l : ℕ} (hl : l ≤ n) (hv : h * (n + 1) + l + 1 ≤ n * (n + 1) + n) :
    ∃ h' l', SInc n h l h' l' := by
  rcases Nat.lt_or_ge l n with hlt | hge
  · exact ⟨h, l + 1, Or.inl ⟨rfl, rfl, hlt⟩⟩
  · have hln : l = n := Nat.le_antisymm hl hge
    refine ⟨h + 1, 0, Or.inr ⟨hln, rfl, rfl, ?_⟩⟩
    by_contra hc
    have : n * (n + 1) ≤ h * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Two-digit numbers with low parts at most `n` are determined by their
value. -/
theorem sv_inj {n h l h' l' : ℕ} (hl : l ≤ n) (hl' : l' ≤ n)
    (h0 : h * (n + 1) + l = h' * (n + 1) + l') : h = h' ∧ l = l' := by
  have h1 : (h * (n + 1) + l) / (n + 1) = h := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  have h2 : (h' * (n + 1) + l') / (n + 1) = h' := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  have h3 : h = h' := by rw [← h1, h0, h2]
  subst h3
  exact ⟨rfl, by omega⟩

/-! ### States -/

/-- The control phases of the machine. -/
inductive Phase
  /-- Looking for the next marked source. -/
  | pick
  /-- The scan: at the vertex `x`, about to certify it or to skip it. -/
  | inner
  /-- Walking backwards along a certifying path for `x`. -/
  | walk
  /-- The certifying path has reached the source. -/
  | certDone
  /-- The vertex `x` has been dealt with: move to the next one. -/
  | adv
  /-- The scan is over: check the count and the sum. -/
  | check
  /-- The vertex `v` enters the next ball: add its distance to the next sum. -/
  | addK
  /-- The vertex `v` has been dealt with: move to the next one. -/
  | nextV
  /-- The stage is over. -/
  | stageEnd
  /-- The accepting phase. -/
  | accept
  deriving DecidableEq

/-- A state of the machine. -/
@[ext]
structure MS (V : Type) where
  /-- The control phase. -/
  phase : Phase
  /-- The scan has certified the outer vertex `v`. -/
  fv : Bool
  /-- The number of certified in-neighbors of `v` at distance exactly `k`,
  capped at two. -/
  nin : Fin 3
  /-- The scan has certified a target. -/
  ft : Bool
  /-- The source being tried. -/
  s : V
  /-- The vertex of the outer loop. -/
  v : V
  /-- The vertex of the scan. -/
  x : V
  /-- The vertex walked backwards along a certifying path. -/
  w : V
  /-- The stage: the radius of the current ball. -/
  k : ℕ
  /-- The size of the current ball. -/
  c : ℕ
  /-- The sum of the distances of the current ball, high part. -/
  sh : ℕ
  /-- The sum of the distances of the current ball, low part. -/
  sl : ℕ
  /-- The size of the next ball, as far as the outer loop has got. -/
  c2 : ℕ
  /-- The sum of the distances of the next ball, high part. -/
  th : ℕ
  /-- The sum of the distances of the next ball, low part. -/
  tl : ℕ
  /-- The number of vertices the scan has certified. -/
  cnt : ℕ
  /-- The sum of the lengths of the certifying paths, high part. -/
  rh : ℕ
  /-- The sum of the lengths of the certifying paths, low part. -/
  rl : ℕ
  /-- A countdown: what is left of the length a certifying path may have. -/
  j : ℕ

namespace MS

variable {V : Type}

/-- The sum of the distances of the current ball. -/
noncomputable def sigv (m : MS V) : ℕ := m.sh * (Nat.card V + 1) + m.sl

/-- The sum of the distances of the next ball, as far as the outer loop has
got. -/
noncomputable def sig2v (m : MS V) : ℕ := m.th * (Nat.card V + 1) + m.tl

/-- The sum of the lengths of the certifying paths of the scan. -/
noncomputable def rsv (m : MS V) : ℕ := m.rh * (Nat.card V + 1) + m.rl

/-- Every number of the state is at most the number of vertices. -/
structure Bounded (m : MS V) : Prop where
  k : m.k ≤ Nat.card V
  c : m.c ≤ Nat.card V
  sh : m.sh ≤ Nat.card V
  sl : m.sl ≤ Nat.card V
  c2 : m.c2 ≤ Nat.card V
  th : m.th ≤ Nat.card V
  tl : m.tl ≤ Nat.card V
  cnt : m.cnt ≤ Nat.card V
  rh : m.rh ≤ Nat.card V
  rl : m.rl ≤ Nat.card V
  j : m.j ≤ Nat.card V

end MS

/-- The counter of in-neighbors, advanced by one and capped at two. -/
def bump (i : Fin 3) : Fin 3 := if i = 0 then 1 else 2

theorem bump_val (i : Fin 3) : (bump i : ℕ) = min 2 ((i : ℕ) + 1) := by
  revert i; decide

/-! ### The transition relation -/

section Step

variable {V : Type} [LinearOrder V] (E : V → V → Prop) (S T : V → Prop)

open Classical in
/-- **One step of the machine.** -/
inductive MStep : MS V → MS V → Prop
  /-- The candidate source is not marked: try the next vertex. -/
  | pickSkip (m : MS V) (s' : V) (hp : m.phase = .pick) (hS : ¬S m.s) (hs : m.s ⋖ s') :
      MStep m { m with s := s' }
  /-- The candidate source is marked: start with the ball of radius zero. -/
  | pickStart (m : MS V) (b : V) (hp : m.phase = .pick) (hS : S m.s) (hb : ∀ z, b ≤ z) :
      MStep m { m with
        phase := .inner, fv := false, nin := 0, ft := false, k := 0, c := 1, sh := 0, sl := 0,
        c2 := 1, th := 0, tl := 0, v := b, x := b, cnt := 0, rh := 0, rl := 0 }
  /-- The scan skips the vertex `x`. -/
  | skip (m : MS V) (hp : m.phase = .inner) : MStep m { m with phase := .adv }
  /-- The scan sets out to certify the vertex `x`. -/
  | enter (m : MS V) (hp : m.phase = .inner) :
      MStep m { m with phase := .walk, w := m.x, j := m.k }
  /-- One edge backwards along the certifying path. -/
  | back (m : MS V) (w' : V) (j' h' l' : ℕ) (hp : m.phase = .walk) (he : E w' m.w)
      (hj : m.j = j' + 1) (hr : SInc (Nat.card V) m.rh m.rl h' l') :
      MStep m { m with w := w', j := j', rh := h', rl := l' }
  /-- The certifying path has reached the source. -/
  | arrive (m : MS V) (hp : m.phase = .walk) (hw : m.w = m.s) :
      MStep m { m with phase := .certDone }
  /-- The vertex `x` is certified: count it and record what it says about `v`
  and about the targets. -/
  | cert (m : MS V) (hp : m.phase = .certDone) (hc : m.cnt + 1 ≤ Nat.card V) :
      MStep m { m with
        phase := .adv, cnt := m.cnt + 1, fv := m.fv || decide (m.x = m.v),
        nin := if m.j = 0 ∧ E m.x m.v then bump m.nin else m.nin,
        ft := m.ft || decide (T m.x) }
  /-- The scan moves to the next vertex. -/
  | advNext (m : MS V) (x' : V) (hp : m.phase = .adv) (hx : m.x ⋖ x') :
      MStep m { m with phase := .inner, x := x' }
  /-- The scan has seen the last vertex. -/
  | advLast (m : MS V) (hp : m.phase = .adv) (hx : ∀ z, z ≤ m.x) :
      MStep m { m with phase := .check }
  /-- The scan checks out, and `v` does not enter the next ball as a new
  vertex: it is in the current one, or has no in-neighbor at distance `k`. -/
  | checkOld (m : MS V) (hp : m.phase = .check) (hc : m.cnt = m.c) (hh : m.rh = m.sh)
      (hl : m.rl = m.sl) (hf : m.fv = true ∨ m.nin = 0) : MStep m { m with phase := .nextV }
  /-- The scan checks out, and `v` is at distance `k + 1` with one shortest
  path. -/
  | checkNew (m : MS V) (hp : m.phase = .check) (hc : m.cnt = m.c) (hh : m.rh = m.sh)
      (hl : m.rl = m.sl) (hf : m.fv = false) (hn : m.nin = 1) :
      MStep m { m with phase := .addK, j := m.k }
  /-- The scan checks out, and `v` has two shortest paths: give up on this
  source. -/
  | checkRej (m : MS V) (s' : V) (hp : m.phase = .check) (hc : m.cnt = m.c) (hh : m.rh = m.sh)
      (hl : m.rl = m.sl) (hf : m.fv = false) (hn : m.nin = 2) (hs : m.s ⋖ s') :
      MStep m { m with phase := .pick, s := s' }
  /-- Adding `k + 1` to the next sum, one at a time. -/
  | addLoop (m : MS V) (j' h' l' : ℕ) (hp : m.phase = .addK) (hj : m.j = j' + 1)
      (hr : SInc (Nat.card V) m.th m.tl h' l') : MStep m { m with j := j', th := h', tl := l' }
  /-- The last unit of `k + 1`, and `v` is counted in the next ball. -/
  | addEnd (m : MS V) (h' l' : ℕ) (hp : m.phase = .addK) (hj : m.j = 0)
      (hr : SInc (Nat.card V) m.th m.tl h' l') (hc : m.c2 + 1 ≤ Nat.card V) :
      MStep m { m with phase := .nextV, th := h', tl := l', c2 := m.c2 + 1 }
  /-- The outer loop moves to the next vertex and starts a new scan. -/
  | nextV (m : MS V) (v' b : V) (hp : m.phase = .nextV) (hv : m.v ⋖ v') (hb : ∀ z, b ≤ z) :
      MStep m { m with
        phase := .inner, v := v', x := b, cnt := 0, rh := 0, rl := 0, fv := false, nin := 0,
        ft := false }
  /-- The outer loop has seen the last vertex. -/
  | lastV (m : MS V) (hp : m.phase = .nextV) (hv : ∀ z, z ≤ m.v) :
      MStep m { m with phase := .stageEnd }
  /-- The stage added a vertex: on to the next one. -/
  | nextStage (m : MS V) (b : V) (hp : m.phase = .stageEnd) (hc : m.c2 ≠ m.c) (hb : ∀ z, b ≤ z)
      (hk : m.k + 1 ≤ Nat.card V) :
      MStep m { m with
        phase := .inner, k := m.k + 1, c := m.c2, sh := m.th, sl := m.tl, v := b, x := b,
        cnt := 0, rh := 0, rl := 0, fv := false, nin := 0, ft := false }
  /-- The stage added nothing and the last scan met a target: accept. -/
  | acc (m : MS V) (hp : m.phase = .stageEnd) (hc : m.c2 = m.c) (hf : m.ft = true) :
      MStep m { m with phase := .accept }
  /-- The stage added nothing and no target is reachable: give up on this
  source. -/
  | stageRej (m : MS V) (s' : V) (hp : m.phase = .stageEnd) (hc : m.c2 = m.c)
      (hf : m.ft = false) (hs : m.s ⋖ s') : MStep m { m with phase := .pick, s := s' }

/-- Reachability between states. -/
abbrev MReach : MS V → MS V → Prop := Relation.ReflTransGen (MStep E S T)

/-- The initial state: the least vertex is the first candidate source, and
everything else is at its least value. -/
def MSrc (m : MS V) : Prop :=
  m.phase = .pick ∧ m.fv = false ∧ m.nin = 0 ∧ m.ft = false ∧ (∀ z, m.s ≤ z) ∧ m.v = m.s ∧
    m.x = m.s ∧ m.w = m.s ∧ m.k = 0 ∧ m.c = 0 ∧ m.sh = 0 ∧ m.sl = 0 ∧ m.c2 = 0 ∧ m.th = 0 ∧
    m.tl = 0 ∧ m.cnt = 0 ∧ m.rh = 0 ∧ m.rl = 0 ∧ m.j = 0

/-- The accepting states. -/
def MTgt (m : MS V) : Prop := m.phase = .accept

variable {E S T}

theorem MSrc.bounded {m : MS V} (h : MSrc m) : m.Bounded := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  constructor <;> simp only [*] <;> exact Nat.zero_le _

theorem MSrc.unique {m m' : MS V} (h : MSrc m) (h' : MSrc m') : m = m' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ :=
    h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ :=
    h'
  have hs : m.s = m'.s := le_antisymm (a5 _) (b5 _)
  ext <;> simp only [*]

theorem MStep.bounded [Finite V] {m m' : MS V} (h : MStep E S T m m') (hb : m.Bounded) :
    m'.Bounded := by
  have hpos : ∀ b : V, 1 ≤ Nat.card V := fun b => Nat.card_pos_iff.mpr ⟨⟨b⟩, inferInstance⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hb
  cases h with
  | pickStart b _ _ _ =>
    constructor <;> first | exact Nat.zero_le _ | exact hpos b | assumption
  | back w' j' h' l' _ _ hj hr =>
    obtain ⟨c1, c2⟩ := hr.le b9
    constructor <;> first | assumption | (dsimp only; omega)
  | addLoop j' h' l' _ hj hr =>
    obtain ⟨c1, c2⟩ := hr.le b6
    constructor <;> first | assumption | (dsimp only; omega)
  | addEnd h' l' _ _ hr _ =>
    obtain ⟨c1, c2⟩ := hr.le b6
    constructor <;> assumption
  | _ => constructor <;> first | assumption | exact Nat.zero_le _

theorem MReach.bounded [Finite V] {m m' : MS V} (h : MReach E S T m m') (hb : m.Bounded) :
    m'.Bounded := by
  induction h with
  | refl => exact hb
  | tail _ hstep ih => exact hstep.bounded ih

end Step

end MinUnique

end DescriptiveComplexity
