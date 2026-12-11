/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Weights
public import DescriptiveComplexity.MinUnique.Graph

/-!
# From isolating weights to a min-unique graph

The isolation theorem (`DescriptiveComplexity.Isolation.exists_minIsolating`)
puts weights on the *vertices* of a layered digraph, such that the path of
minimum weight between two vertices is unique. Unambiguous inductive counting
(`DescriptiveComplexity.MinUnique`) wants a graph without weights, in which
the *shortest* path from a source to each vertex is unique. The bridge is the
classical one: a vertex of weight `w` becomes a chain of `w` edges.

`DescriptiveComplexity.Isolation.ChainE` is that graph, on triples of a vertex
name, a layer, and a position along the chain: an edge advances the position,
or leaves the end of a chain for the start of the chain of a successor in the
next layer. The length of a chain may exceed the weight by a number that
depends on the layer alone – every path between two layers pays it once – so a
construction is free to add, to each chain, steps it needs for its own
purposes.

`DescriptiveComplexity.Isolation.minUniqueFrom_chain`: when the weights are
min-isolating, the chain graph is min-unique from the start of every chain of
layer `0`. `DescriptiveComplexity.Isolation.reach_chain_iff`: the start of a
chain is reachable exactly when the layered digraph has a path to its vertex.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

open Finset MinUnique

variable {W : Type} (E : ℕ → W → W → Prop) (len : W → ℕ → ℕ)

/-- **The chain graph** of a layered digraph, on triples of a name, a layer,
and a position: a step along the chain of a vertex, or from the end of a
chain to the start of the chain of a successor. -/
def ChainE (u y : W × ℕ × ℕ) : Prop :=
  (y.1 = u.1 ∧ y.2.1 = u.2.1 ∧ u.2.2 < len u.1 u.2.1 ∧ y.2.2 = u.2.2 + 1) ∨
    (E u.2.1 u.1 y.1 ∧ y.2.1 = u.2.1 + 1 ∧ u.2.2 = len u.1 u.2.1 ∧ y.2.2 = 0)

/-- The number of edges of the chain graph along a path of the layered
digraph, from the start of the chain of its vertex of layer `0` to the start
of the chain of its vertex of layer `k`. -/
def cost (p : ℕ → W) (k : ℕ) : ℕ :=
  ∑ k' ∈ range k, (len (p k') k' + 1)

variable {E len}

/-- **A walk of the chain graph follows a path** of the layered digraph, and
its length is the cost of that path up to the position reached. -/
theorem steps_chain {a₀ : W} {m : ℕ} {y : W × ℕ × ℕ}
    (h : Steps (ChainE E len) m (a₀, 0, 0) y) :
    ∃ p, IsPath E 0 y.2.1 a₀ y.1 p ∧ y.2.2 ≤ len y.1 y.2.1 ∧ m = cost len p y.2.1 + y.2.2 := by
  induction m generalizing y with
  | zero =>
    have hy : (a₀, 0, 0) = y := h
    subst hy
    exact ⟨fun _ => a₀, ⟨rfl, rfl, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩, Nat.zero_le _,
      by simp [cost]⟩
  | succ m ih =>
    obtain ⟨u, hu, huy⟩ := h.exists_last
    obtain ⟨p, hp, hq, hm⟩ := ih hu
    obtain ⟨a, j, r⟩ := u
    obtain ⟨c, k, q⟩ := y
    rcases huy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · simp only at h1 h2 h3 h4 hp hq hm ⊢
      subst h1 h2 h4
      exact ⟨p, hp, h3, by omega⟩
    · simp only at h1 h2 h3 h4 hp hq hm ⊢
      subst h2 h4
      refine ⟨Function.update p (j + 1) c, ⟨?_, ?_, ?_⟩, Nat.zero_le _, ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hp.1
      · exact Function.update_self ..
      · intro i _ hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hp.2.2 i (Nat.zero_le i) hi'
        · rw [Function.update_of_ne (by omega), Function.update_self, hp.2.1]
          exact h1
      · have hc : cost len (Function.update p (j + 1) c) (j + 1) =
            cost len p j + (len a j + 1) := by
          rw [cost, sum_range_succ, Function.update_of_ne (by omega), hp.2.1]
          refine congrArg (· + (len a j + 1)) (sum_congr rfl fun i hi => ?_)
          rw [Function.update_of_ne (by have := mem_range.mp hi; omega)]
        rw [hc]
        omega

/-- Along the chain of a vertex. -/
private theorem steps_pos {s : W × ℕ × ℕ} {n : ℕ} {c : W} {k : ℕ}
    (h0 : Steps (ChainE E len) n s (c, k, 0)) {q : ℕ} (hq : q ≤ len c k) :
    Steps (ChainE E len) (n + q) s (c, k, q) := by
  induction q with
  | zero => exact h0
  | succ q ih =>
    exact (ih (by omega)).tail (Or.inl ⟨rfl, rfl, by simpa using hq, rfl⟩)

/-- **A path of the layered digraph is a walk of the chain graph**, of the
length its cost says. -/
theorem chain_steps {a₀ c : W} {k : ℕ} {p : ℕ → W} (hp : IsPath E 0 k a₀ c p) {q : ℕ}
    (hq : q ≤ len c k) : Steps (ChainE E len) (cost len p k + q) (a₀, 0, 0) (c, k, q) := by
  refine steps_pos ?_ hq
  clear hq q
  induction k generalizing c with
  | zero =>
    have hc : c = a₀ := hp.2.1.symm.trans hp.1
    subst hc
    exact (rfl : (c, 0, 0) = (c, 0, 0))
  | succ k ih =>
    have hpk : IsPath E 0 k a₀ (p k) p :=
      ⟨hp.1, rfl, fun i h1 h2 => hp.2.2 i h1 (Nat.lt_succ_of_lt h2)⟩
    have h1 := steps_pos (ih hpk) (le_refl (len (p k) k))
    have h2 : E k (p k) c := hp.2.1 ▸ hp.2.2 k (Nat.zero_le k) (Nat.lt_succ_self k)
    have h3 := h1.tail (c := (c, k + 1, 0)) (Or.inr ⟨h2, rfl, rfl, rfl⟩)
    have hc : cost len p (k + 1) = cost len p k + len (p k) k + 1 := by
      rw [cost, sum_range_succ, cost, add_assoc]
    rw [hc]
    exact h3

/-- **Reachability in the chain graph** is the existence of a path of the
layered digraph. -/
theorem reach_chain_iff {a₀ c : W} {k : ℕ} :
    Reach (ChainE E len) (a₀, 0, 0) (c, k, 0) ↔ ∃ p, IsPath E 0 k a₀ c p := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨p, hp, -⟩ := steps_chain hm
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, chain_steps hp (Nat.zero_le _)⟩

section Weights

variable {b ℓ : ℕ} {C : W → ℕ → Bool} {x : ℕ → Bool}

/-- The cost of a path is its weight, up to a number that depends on its first
vertex and on the layer reached. -/
private theorem cost_eq (sh : ℕ → ℕ) {n : ℕ}
    (hlen : ∀ a k, 1 ≤ k → k ≤ n → len a k = rho b ℓ C x a k + sh k)
    {a₀ : W} {p : ℕ → W} (hp : p 0 = a₀) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    cost len p k =
      (len a₀ 0 + 1 + ∑ j ∈ Ico 1 k, (sh j + 1)) + wt b ℓ C x 0 k p := by
  rw [cost, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), hp, wt]
  have : ∑ j ∈ Ico (0 + 1) k, (len (p j) j + 1) =
      ∑ j ∈ Ico (0 + 1) k, rho b ℓ C x (p j) j + ∑ j ∈ Ico (0 + 1) k, (sh j + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hlen _ _ (by have := (mem_Ico.mp hj).1; omega) (by have := (mem_Ico.mp hj).2; omega)]
    omega
  rw [this]
  simp only [zero_add]
  omega

/-- **Isolating weights give a min-unique graph**: when the weights are
min-isolating up to the last layer that has an edge, and every chain past
layer `0` and up to the last is as long as the weight of its vertex up to a
number that depends on the layer alone, the chain graph is min-unique from the
start of each chain of layer `0`. -/
theorem minUniqueFrom_chain {n : ℕ} (hiso : MinIsolating b ℓ C E x n)
    (hE : ∀ k a c, E k a c → k < n) (sh : ℕ → ℕ)
    (hlen : ∀ a k, 1 ≤ k → k ≤ n → len a k = rho b ℓ C x a k + sh k) (a₀ : W) :
    MinUniqueFrom (ChainE E len) (a₀, 0, 0) := by
  rintro ⟨c, k, q⟩ ⟨a, j, r⟩ ⟨a', j', r'⟩ hu hu'
  rcases hu.1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases hu'.1 with ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', h3', h4'⟩ <;>
    simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  · subst h1 h2 h1' h2'
    have : r = r' := by omega
    rw [this]
  · omega
  · omega
  · subst h3 h3' h4
    have hj : j' = j := by omega
    subst hj
    subst h2
    -- a shortest walk to each of the two predecessors, extended to the vertex
    have key : ∀ a : W, SP (ChainE E len) (a₀, 0, 0) (a, j', len a j') (c, j' + 1, 0) →
        E j' a c → ∃ p, IsMinPath b ℓ C E x 0 (j' + 1) a₀ c p ∧ p j' = a := by
      intro a hsp hac
      obtain ⟨p, hp, -, hm⟩ := steps_chain hsp.2.1.steps
      simp only at hp hm
      have hp' : IsPath E 0 (j' + 1) a₀ c (Function.update p (j' + 1) c) := by
        refine ⟨?_, Function.update_self .., fun i _ hi => ?_⟩
        · rw [Function.update_of_ne (by omega)]
          exact hp.1
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hp.2.2 i (Nat.zero_le i) hi'
          · rw [Function.update_of_ne (by omega), Function.update_self, hp.2.1]
            exact hac
      have hc : cost len (Function.update p (j' + 1) c) (j' + 1) =
          cost len p j' + (len a j' + 1) := by
        rw [cost, sum_range_succ, Function.update_of_ne (by omega), hp.2.1]
        refine congrArg (· + (len a j' + 1)) (sum_congr rfl fun i hi => ?_)
        rw [Function.update_of_ne (by have := mem_range.mp hi; omega)]
      refine ⟨_, ⟨hp', fun q hq => ?_⟩, ?_⟩
      · have hle : cost len (Function.update p (j' + 1) c) (j' + 1) ≤ cost len q (j' + 1) := by
          have := (chain_steps (len := len) hq (Nat.zero_le _)).dist_le
          have hd := hsp.2.2
          omega
        have hjn := hE _ _ _ hac
        rw [cost_eq sh hlen hp'.1 (by omega) (by omega),
          cost_eq sh hlen hq.1 (by omega) (by omega)] at hle
        omega
      · rw [Function.update_of_ne (by omega)]
        exact hp.2.1
    obtain ⟨p, hp, hpa⟩ := key a hu h1
    obtain ⟨p', hp', hpa'⟩ := key a' hu' h1'
    have := hiso 0 (j' + 1) a₀ c p p' (hE _ _ _ h1) hp hp' j' (Nat.zero_le _) (Nat.le_succ _)
    rw [hpa, hpa'] at this
    rw [this]

end Weights

/-! ### A graph that draws the chains

A graph `G` *draws* the chain graph when each vertex `(a, k)` of the layered
digraph has an entry and an exit in it, joined by `len a k` steps each of
which is the only edge out of its vertex, and the edges out of an exit lead to
the entries of the successors. Nothing is asked of the other vertices of `G`,
and no position along a chain has to be named: a labelling of the vertices by
a name and a layer, which an edge keeps or whose layer it raises, is enough to
tell the vertices of the chains apart. -/

section Gadget

variable {V : Type} (G : V → V → Prop)

/-- The vertex `u` has the single out-neighbor `y`. -/
def Only (u y : V) : Prop := G u y ∧ ∀ y', G u y' → y' = y

variable {G}

theorem Only.steps_unique {n : ℕ} {u y y' : V} (h : Steps (Only G) n u y)
    (h' : Steps (Only G) n u y') : y = y' := by
  induction n generalizing u with
  | zero => exact (h : u = y).symm.trans h'
  | succ n ih =>
    obtain ⟨c, hc, hcy⟩ := h
    obtain ⟨c', hc', hcy'⟩ := h'
    rw [hc.2 c' hc'.1] at hcy'
    exact ih hcy hcy'

theorem steps_of_only {n : ℕ} {u y : V} (h : Steps (Only G) n u y) : Steps G n u y := by
  induction n generalizing u with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c, hc, hcy⟩ := h
    exact ⟨c, hc.1, ih hcy⟩

/-- A walk is cut at any of its lengths. -/
theorem steps_split {R : V → V → Prop} {m n : ℕ} {a c : V} (h : Steps R (m + n) a c) :
    ∃ b, Steps R m a b ∧ Steps R n b c := by
  induction m generalizing a with
  | zero => exact ⟨a, rfl, by simpa using h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨d, had, hdc⟩ := h
    obtain ⟨b, hdb, hbc⟩ := ih hdc
    exact ⟨b, ⟨d, had, hdb⟩, hbc⟩

variable (G E len) in
/-- **The graph `G` draws the chains** of the layered digraph `E`, of lengths
`len`, up to the layer `n`, the last one. -/
structure Draws (n : ℕ) (lab : V → W × ℕ) (ent ext : W → ℕ → V) : Prop where
  /-- No edge of the layered digraph leaves the last layer. -/
  bound : ∀ k a c, E k a c → k < n
  /-- An entry is labelled by its vertex. -/
  lab_ent : ∀ a k, k ≤ n → lab (ent a k) = (a, k)
  /-- An exit is labelled by its vertex. -/
  lab_ext : ∀ a k, k ≤ n → lab (ext a k) = (a, k)
  /-- An edge keeps the label or raises the layer. -/
  lab_edge : ∀ u y, G u y → lab y = lab u ∨ (lab y).2 = (lab u).2 + 1
  /-- The chain: from the entry to the exit, by steps without a choice. -/
  run : ∀ a k, k ≤ n → Steps (Only G) (len a k) (ent a k) (ext a k)
  /-- The edges out of an exit. -/
  out : ∀ a k, k ≤ n → ∀ y, G (ext a k) y ↔ ∃ c, E k a c ∧ y = ent c (k + 1)

variable {n : ℕ} {lab : V → W × ℕ} {ent ext : W → ℕ → V}

/-- Along a walk the layer does not decrease, and the label is kept while it
does not increase. -/
private theorem lab_steps (hlab : ∀ u y, G u y → lab y = lab u ∨ (lab y).2 = (lab u).2 + 1)
    {n : ℕ} {u y : V} (h : Steps G n u y) :
    (lab u).2 ≤ (lab y).2 ∧ ((lab y).2 ≤ (lab u).2 → lab y = lab u) := by
  induction n generalizing u with
  | zero =>
    rw [show u = y from h]
    exact ⟨le_refl _, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨c, hc, hcy⟩ := h
    obtain ⟨h1, h2⟩ := ih hcy
    rcases hlab u c hc with h3 | h3
    · rw [h3] at h1 h2
      exact ⟨h1, h2⟩
    · exact ⟨by omega, fun h4 => by omega⟩

open Classical in
/-- The vertex of `G` at a position of a chain. -/
private noncomputable def pos (len : W → ℕ → ℕ) (ent ext : W → ℕ → V) (G : V → V → Prop)
    (u : W × ℕ × ℕ) : V :=
  if h : ∃ v, Steps (Only G) u.2.2 (ent u.1 u.2.1) v ∧
      Steps (Only G) (len u.1 u.2.1 - u.2.2) v (ext u.1 u.2.1) then h.choose else ent u.1 u.2.1

private theorem pos_spec (hd : Draws E len G n lab ent ext) {a : W} {k q : ℕ} (hk : k ≤ n)
    (hq : q ≤ len a k) :
    Steps (Only G) q (ent a k) (pos len ent ext G (a, k, q)) ∧
      Steps (Only G) (len a k - q) (pos len ent ext G (a, k, q)) (ext a k) := by
  have hex : ∃ v, Steps (Only G) q (ent a k) v ∧ Steps (Only G) (len a k - q) v (ext a k) := by
    have := hd.run a k hk
    rw [show len a k = q + (len a k - q) by omega] at this
    exact steps_split this
  have : pos len ent ext G (a, k, q) = hex.choose := by
    simp only [pos, hex, ↓reduceDIte]
  rw [this]
  exact hex.choose_spec

private theorem pos_eq (hd : Draws E len G n lab ent ext) {a : W} {k q : ℕ} {v : V} (hk : k ≤ n)
    (hv : Steps (Only G) q (ent a k) v) (hq : q ≤ len a k) :
    pos len ent ext G (a, k, q) = v :=
  Only.steps_unique (pos_spec hd hk hq).1 hv

private theorem pos_zero (hd : Draws E len G n lab ent ext) (a : W) {k : ℕ} (hk : k ≤ n) :
    pos len ent ext G (a, k, 0) = ent a k :=
  pos_eq hd hk (show Steps (Only G) 0 (ent a k) (ent a k) from rfl) (Nat.zero_le _)

private theorem lab_pos (hd : Draws E len G n lab ent ext) {a : W} {k q : ℕ} (hk : k ≤ n)
    (hq : q ≤ len a k) : lab (pos len ent ext G (a, k, q)) = (a, k) := by
  obtain ⟨h1, h2⟩ := pos_spec hd hk hq
  have l1 := lab_steps hd.lab_edge (steps_of_only h1)
  have l2 := lab_steps hd.lab_edge (steps_of_only h2)
  rw [hd.lab_ent a k hk] at l1
  rw [hd.lab_ext a k hk] at l2
  exact l1.2 (by simpa using l2.1)

private theorem pos_ne (hd : Draws E len G n lab ent ext) {a : W} {k q q' : ℕ} (hk : k ≤ n)
    (h : q < q') (hq' : q' ≤ len a k) :
    pos len ent ext G (a, k, q) ≠ pos len ent ext G (a, k, q') := by
  intro he
  have h1 := (pos_spec hd (a := a) (q := q) hk (by omega)).2
  have h2 := (pos_spec hd hk hq').2
  rw [← he] at h2
  rw [show len a k - q = (len a k - q') + ((q' - q - 1) + 1) by omega] at h1
  obtain ⟨b, hb, hbe⟩ := steps_split h1
  rw [Only.steps_unique hb h2] at hbe
  obtain ⟨c, hc, hce⟩ := hbe
  obtain ⟨c', hc', rfl⟩ := (hd.out a k hk c).mp hc.1
  have := (lab_steps hd.lab_edge (steps_of_only hce)).1
  rw [hd.lab_ent c' (k + 1) (hd.bound _ _ _ hc'), hd.lab_ext a k hk] at this
  simp at this

private theorem pos_inj (hd : Draws E len G n lab ent ext) (u y : W × ℕ × ℕ)
    (hu : u.2.1 ≤ n ∧ u.2.2 ≤ len u.1 u.2.1) (hy : y.2.1 ≤ n ∧ y.2.2 ≤ len y.1 y.2.1)
    (h : pos len ent ext G u = pos len ent ext G y) : u = y := by
  obtain ⟨a, k, q⟩ := u
  obtain ⟨a', k', q'⟩ := y
  have hl := congrArg lab h
  rw [lab_pos hd hu.1 hu.2, lab_pos hd hy.1 hy.2] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
  rcases lt_trichotomy q q' with hlt | rfl | hlt
  · exact absurd h (pos_ne hd hu.1 hlt hy.2)
  · rfl
  · exact absurd h.symm (pos_ne hd hu.1 hlt hu.2)

private theorem pos_out (hd : Draws E len G n lab ent ext) (u : W × ℕ × ℕ)
    (hu : u.2.1 ≤ n ∧ u.2.2 ≤ len u.1 u.2.1) (w : V) :
    G (pos len ent ext G u) w ↔ ∃ y, ChainE E len u y ∧ w = pos len ent ext G y := by
  obtain ⟨a, k, q⟩ := u
  obtain ⟨hk, hu⟩ := hu
  simp only at hk hu
  rcases Nat.lt_or_ge q (len a k) with hq | hq
  · obtain ⟨h1, h2⟩ := pos_spec hd hk hu
    rw [show len a k - q = (len a k - q - 1) + 1 by omega] at h2
    obtain ⟨c, hc, hce⟩ := h2
    have hc' : pos len ent ext G (a, k, q + 1) = c := pos_eq hd hk (h1.tail hc) hq
    constructor
    · intro hw
      exact ⟨(a, k, q + 1), Or.inl ⟨rfl, rfl, hq, rfl⟩, (hc.2 w hw).trans hc'.symm⟩
    · rintro ⟨⟨a', k', q'⟩, hy | hy, rfl⟩
      · obtain ⟨h3, h4, -, h5⟩ := hy
        simp only at h3 h4 h5
        subst h3 h4 h5
        rw [hc']
        exact hc.1
      · have := hy.2.2.1
        simp only at this
        omega
  · have hql : q = len a k := le_antisymm hu hq
    subst hql
    have hpe : pos len ent ext G (a, k, len a k) = ext a k := by
      have := (pos_spec hd (a := a) hk (le_refl _)).2
      rw [Nat.sub_self] at this
      exact this
    rw [hpe, hd.out a k hk]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨(c, k + 1, 0), Or.inr ⟨hc, rfl, rfl, rfl⟩,
        (pos_zero hd c (hd.bound _ _ _ hc)).symm⟩
    · rintro ⟨⟨a', k', q'⟩, hy | hy, rfl⟩
      · have := hy.2.2.1
        simp only at this
        omega
      · obtain ⟨h3, h4, -, h5⟩ := hy
        simp only at h3 h4 h5
        subst h4 h5
        exact ⟨a', h3, pos_zero hd a' (hd.bound _ _ _ h3)⟩

private theorem chain_valid (hE : ∀ k a c, E k a c → k < n) (u y : W × ℕ × ℕ)
    (hu : u.2.1 ≤ n ∧ u.2.2 ≤ len u.1 u.2.1) (h : ChainE E len u y) :
    y.2.1 ≤ n ∧ y.2.2 ≤ len y.1 y.2.1 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, -, h4⟩
  · rw [h1, h2, h4]
    exact ⟨hu.1, h3⟩
  · rw [h4, h2]
    exact ⟨hE _ _ _ h1, Nat.zero_le _⟩

/-- **A graph that draws the chains is min-unique where the chain graph is.** -/
theorem Draws.minUniqueFrom (hd : Draws E len G n lab ent ext) {a₀ : W}
    (h : MinUniqueFrom (ChainE E len) (a₀, 0, 0)) : MinUniqueFrom G (ent a₀ 0) := by
  have := minUniqueFrom_sim (f := pos len ent ext G)
    (P := fun u => u.2.1 ≤ n ∧ u.2.2 ≤ len u.1 u.2.1)
    (chain_valid hd.bound) (pos_out hd) (pos_inj hd) (s := (a₀, 0, 0))
    ⟨Nat.zero_le _, Nat.zero_le _⟩ h
  rwa [pos_zero hd a₀ (Nat.zero_le _)] at this

/-- **Reachability of an entry** in a graph that draws the chains is
reachability in the chain graph. -/
theorem Draws.reach_ent_iff (hd : Draws E len G n lab ent ext) {a₀ c : W} {k : ℕ}
    (hk : k ≤ n) :
    Reach G (ent a₀ 0) (ent c k) ↔ Reach (ChainE E len) (a₀, 0, 0) (c, k, 0) := by
  have := reach_sim (f := pos len ent ext G)
    (P := fun u => u.2.1 ≤ n ∧ u.2.2 ≤ len u.1 u.2.1)
    (chain_valid hd.bound) (pos_out hd) (s := (a₀, 0, 0)) ⟨Nat.zero_le _, Nat.zero_le _⟩
    (w := ent c k)
  rw [pos_zero hd a₀ (Nat.zero_le _)] at this
  rw [this]
  constructor
  · rintro ⟨y, hy, hr, he⟩
    rw [← pos_zero hd c hk] at he
    rw [pos_inj hd _ _ ⟨hk, Nat.zero_le _⟩ hy he]
    exact hr
  · intro hr
    exact ⟨(c, k, 0), ⟨hk, Nat.zero_le _⟩, hr, (pos_zero hd c hk).symm⟩

end Gadget

end Isolation

end DescriptiveComplexity
