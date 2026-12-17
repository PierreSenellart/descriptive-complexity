/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Games.Ehrenfeucht

/-!
# Extension axioms

The `k`-th **extension axiom** of a relational structure
(`DescriptiveComplexity.ExtAxioms`) says that every way of adding one point to
fewer than `k` distinct points is realized: for each tuple `a` of `j < k`
distinct elements and each choice of the atomic facts that mention a new
point and points of `a` (`DescriptiveComplexity.NewAtom`), some element outside
`a` makes exactly those facts true.

Two structures satisfying the `k`-th extension axioms are `k`-round equivalent
(`DescriptiveComplexity.efEquiv_of_extAxioms`): the spoiler's move is either one
of the points already played, answered by its partner, or a new point, whose
facts over the position the other structure realizes by its own axioms. This
is the finite half of the classical proof of the 0-1 law ([Fagin
1976][fagin1976probabilities]): it needs no infinite random structure and no
completeness theorem, only the game.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure

variable {L : Language.{0, 0}}

/-- The relation symbols of a vocabulary, of all arities. -/
abbrev RelSym (L : Language.{0, 0}) : Type :=
  Σ l, L.Relations l

/-- An **atomic fact mentioning a new point**: a relation symbol and its
arguments, among `j` old points and the new one, `Fin.last j`, which occurs at
least once. -/
abbrev NewAtom (L : Language.{0, 0}) (j : ℕ) : Type :=
  {t : Σ s : RelSym L, Fin s.1 → Fin (j + 1) // ∃ p, t.2 p = Fin.last j}

variable {M N : Type} [L.Structure M] [L.Structure N]

/-- The fact `t` read at a tuple of `j + 1` points. -/
def NewAtom.Holds {j : ℕ} (t : NewAtom L j) (x : Fin (j + 1) → M) : Prop :=
  RelMap t.val.1.2 fun p => x (t.val.2 p)

/-- **The `k`-th extension axiom**: every extension of a tuple of fewer than
`k` distinct elements by one point is realized outside the tuple. -/
def ExtAxioms (L : Language.{0, 0}) (k : ℕ) (M : Type) [L.Structure M] : Prop :=
  ∀ j < k, ∀ a : Fin j → M, Function.Injective a → ∀ τ : NewAtom L j → Prop,
    ∃ c, c ∉ Set.range a ∧ ∀ t, t.Holds (Fin.snoc a c) ↔ τ t

/-- The extension axioms weaken. -/
theorem ExtAxioms.mono {k k' : ℕ} (h : ExtAxioms L k M) (hk : k' ≤ k) : ExtAxioms L k' M :=
  fun j hj => h j (lt_of_lt_of_le hj hk)

/-! ### The duplicator's strategy -/

/-- A legal position stays legal through a reindexing of its coordinates. -/
theorem PartialIso.comp {j j' : ℕ} {a : Fin j' → M} {b : Fin j' → N} (h : PartialIso L a b)
    (σ : Fin j → Fin j') : PartialIso L (a ∘ σ) (b ∘ σ) :=
  ⟨fun i i' => h.1 (σ i) (σ i'), fun l R g => h.2 l R (σ ∘ g)⟩

/-- Away from the new point, a `Fin.snoc` reads the old tuple. -/
theorem snoc_of_ne_last {α : Type} {j : ℕ} (a : Fin j → α) (c : α) {i : Fin (j + 1)}
    (h : i ≠ Fin.last j) : Fin.snoc (α := fun _ => α) a c i = a (i.castPred h) := by
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr h
  simp

/-- **A new point is answered by the extension axioms**: from a legal position
of fewer than `k` distinct points on each side, a point outside the left tuple
is matched by a point outside the right one, legally. -/
theorem exists_extend {k j : ℕ} (hN : ExtAxioms L k N) (hj : j < k) {a : Fin j → M}
    {b : Fin j → N} (ha : Function.Injective a) (hb : Function.Injective b)
    (h : PartialIso L a b) {c : M} (hc : c ∉ Set.range a) :
    ∃ d, d ∉ Set.range b ∧ PartialIso L (Fin.snoc a c) (Fin.snoc b d) := by
  obtain ⟨d, hd, hτ⟩ := hN j hj b hb fun t => t.Holds (Fin.snoc a c)
  have ha' := Fin.snoc_injective_of_injective ha hc
  have hb' := Fin.snoc_injective_of_injective hb hd
  refine ⟨d, hd, fun i i' => ⟨fun e => congrArg _ (ha' e), fun e => congrArg _ (hb' e)⟩,
    fun l R g => ?_⟩
  by_cases hg : ∃ p, g p = Fin.last j
  · exact (hτ ⟨⟨⟨l, R⟩, g⟩, hg⟩).symm
  · push Not at hg
    have e₁ : (fun p => Fin.snoc (α := fun _ => M) a c (g p)) =
        fun p => a ((g p).castPred (hg p)) :=
      funext fun p => snoc_of_ne_last a c (hg p)
    have e₂ : (fun p => Fin.snoc (α := fun _ => N) b d (g p)) =
        fun p => b ((g p).castPred (hg p)) :=
      funext fun p => snoc_of_ne_last b d (hg p)
    rw [e₁, e₂]
    exact h.2 l R fun p => (g p).castPred (hg p)

/-- One round, on one side: a position that is a reindexing of a legal position
of distinct points stays one after the spoiler's move, with at most one more
distinct point. -/
theorem exists_step {k j j' : ℕ} (hN : ExtAxioms L k N) (hj : j' < k) {a : Fin j' → M}
    {b : Fin j' → N} (ha : Function.Injective a) (hb : Function.Injective b)
    (h : PartialIso L a b) (σ : Fin j → Fin j') (c : M) :
    ∃ (d : N) (j'' : ℕ) (a' : Fin j'' → M) (b' : Fin j'' → N) (σ' : Fin (j + 1) → Fin j''),
      j'' ≤ j' + 1 ∧ Function.Injective a' ∧ Function.Injective b' ∧ PartialIso L a' b' ∧
        (Fin.snoc (a ∘ σ) c : Fin (j + 1) → M) = a' ∘ σ' ∧
        (Fin.snoc (b ∘ σ) d : Fin (j + 1) → N) = b' ∘ σ' := by
  by_cases hc : c ∈ Set.range a
  · obtain ⟨m, rfl⟩ := hc
    exact ⟨b m, j', a, b, Fin.snoc σ m, Nat.le_succ _, ha, hb, h,
      (Fin.comp_snoc a σ m).symm, (Fin.comp_snoc b σ m).symm⟩
  · obtain ⟨d, hd, h'⟩ := exists_extend hN hj ha hb h hc
    refine ⟨d, j' + 1, Fin.snoc a c, Fin.snoc b d, Fin.snoc (Fin.castSucc ∘ σ) (Fin.last j'),
      le_rfl, Fin.snoc_injective_of_injective ha hc, Fin.snoc_injective_of_injective hb hd, h',
      ?_, ?_⟩ <;>
    · rw [Fin.comp_snoc, ← Function.comp_assoc, Fin.snoc_comp_castSucc, Fin.snoc_last]

/-- **The invariant**: a reindexing of a legal position of `j'` distinct points
on each side survives `n` rounds as long as `j' + n ≤ k`. -/
theorem efStage_of_extAxioms {k : ℕ} (hM : ExtAxioms L k M) (hN : ExtAxioms L k N) :
    ∀ (n : ℕ) {j j' : ℕ} (a : Fin j' → M) (b : Fin j' → N) (σ : Fin j → Fin j'),
      Function.Injective a → Function.Injective b → PartialIso L a b → j' + n ≤ k →
        efStage L n (a ∘ σ) (b ∘ σ) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ σ _ _ h _; exact h.comp σ
  | succ n ih =>
    intro j j' a b σ ha hb h hk
    refine ⟨h.comp σ, fun c => ?_, fun d => ?_⟩
    · obtain ⟨d, j'', a', b', σ', hj'', ha', hb', h', e₁, e₂⟩ :=
        exists_step hN (by omega) ha hb h σ c
      exact ⟨d, e₁ ▸ e₂ ▸ ih a' b' σ' ha' hb' h' (by omega)⟩
    · obtain ⟨c, j'', b', a', σ', hj'', hb', ha', h', e₁, e₂⟩ :=
        exists_step hM (by omega) hb ha h.symm σ d
      exact ⟨c, e₁ ▸ e₂ ▸ ih a' b' σ' ha' hb' h'.symm (by omega)⟩

/-- **Structures satisfying the `k`-th extension axioms are `k`-round
equivalent**, over a vocabulary without nullary symbols: those mention no
point, so no extension axiom speaks of them (and with one, the 0-1 law
fails: the sentence asserting it holds with probability one half). -/
theorem efEquiv_of_extAxioms [IsEmpty (L.Relations 0)] {k : ℕ} (hM : ExtAxioms L k M)
    (hN : ExtAxioms L k N) : EFEquiv L M N k :=
  efStage_of_extAxioms hM hN k (default : Fin 0 → M) (default : Fin 0 → N) id
    (fun i => i.elim0) (fun i => i.elim0)
    ⟨fun i => i.elim0, fun l R g => by
      cases l with
      | zero => exact isEmptyElim R
      | succ l => exact (g 0).elim0⟩ (Nat.zero_add k).le

end DescriptiveComplexity
