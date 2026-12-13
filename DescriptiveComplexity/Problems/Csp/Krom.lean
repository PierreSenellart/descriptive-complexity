/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Horn
public import DescriptiveComplexity.Problems.TwoSat

/-!
# Bijunctive Boolean templates are in NL

Schaefer's majority case: the CSP of a Boolean template with majority as a
polymorphism is SO-Krom definable (`DescriptiveComplexity.CspKrom.prog`),
hence in NL, hence in PTIME. The definition guesses the set of variables sent
to `true`, and checks every clause with at most two literals that the relation
of a constraint satisfies in the template.

A relation closed under majority is the set of models of those clauses
(`DescriptiveComplexity.CspKrom.mem_of_kromValid`): a tuple satisfying them
agrees with some tuple of the relation on any two positions, and majority
extends agreement from every set of positions missing one element to the whole
set, three such tuples agreeing with it on at least two of any three
positions ([Chen 2006][chen2006rendezvous], Section 4).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure SchaeferOp

namespace CspKrom

open PPRed CspHorn

/-! ### Krom descriptions of Boolean relations -/

/-- A literal `xᵢ ≠ a` on a tuple of `Bool`, or the absent literal. -/
def LitT {n : ℕ} (l : Option (Fin n × Bool)) (t : Fin n → Bool) : Prop :=
  l.elim False fun p => t p.1 ≠ p.2

/-- The clause with two (possibly absent) literals holds in every tuple of
`R`. -/
def KromValid {n : ℕ} (R : (Fin n → Bool) → Prop) (l₁ l₂ : Option (Fin n × Bool)) : Prop :=
  ∀ t, R t → LitT l₁ t ∨ LitT l₂ t

/-- Majority, on three values. -/
def maj (a b c : Bool) : Bool := a && b || a && c || b && c

theorem maj_eq (a b c v : Bool) (h : (b = v ∧ c = v) ∨ (a = v ∧ c = v) ∨ (a = v ∧ b = v)) :
    maj a b c = v := by
  revert a b c v; decide

variable {n : ℕ} {R : (Fin n → Bool) → Prop}

theorem exists_clause (S : Finset (Fin n)) (hS : S.card ≤ 2) (x : Fin n → Bool) :
    ∃ l₁ l₂ : Option (Fin n × Bool),
      ∀ t, (LitT l₁ t ∨ LitT l₂ t) ↔ ∃ j ∈ S, t j ≠ x j := by
  classical
  rcases Nat.lt_or_ge S.card 2 with h | h
  · rcases Nat.lt_or_ge S.card 1 with h' | h'
    · have h0 : S.card = 0 := by omega
      obtain rfl := Finset.card_eq_zero.mp h0
      exact ⟨none, none, fun t => by simp [LitT]⟩
    · have h1 : S.card = 1 := by omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨some (i, x i), none, fun t => by simp [LitT]⟩
  · have h2 : S.card = 2 := by omega
    obtain ⟨i, j, -, rfl⟩ := Finset.card_eq_two.mp h2
    exact ⟨some (i, x i), some (j, x j), fun t => by simp [LitT]⟩

/-- **A relation closed under majority is the set of models of the clauses
with two literals it satisfies.** -/
theorem mem_of_kromValid
    (hR : ∀ a b c, R a → R b → R c → R fun j => maj (a j) (b j) (c j)) (x : Fin n → Bool)
    (hx : ∀ l₁ l₂, KromValid R l₁ l₂ → LitT l₁ x ∨ LitT l₂ x) : R x := by
  classical
  suffices ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m → ∃ t, R t ∧ ∀ j ∈ S, t j = x j by
    obtain ⟨t, ht, htx⟩ := this _ Finset.univ rfl
    exact (funext fun j => htx j (Finset.mem_univ j)) ▸ ht
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS
    rcases Nat.lt_or_ge 2 m with hm | hm
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (hS ▸ hm)
      have hlt : ∀ y ∈ S, (S.erase y).card < m := fun y hy => by
        rw [← hS]; exact Finset.card_erase_lt_of_mem hy
      obtain ⟨ta, hta, hxa⟩ := ih _ (hlt a ha) (S.erase a) rfl
      obtain ⟨tb, htb, hxb⟩ := ih _ (hlt b hb) (S.erase b) rfl
      obtain ⟨tc, htc, hxc⟩ := ih _ (hlt c hc) (S.erase c) rfl
      refine ⟨_, hR ta tb tc hta htb htc, fun j hj => maj_eq _ _ _ _ ?_⟩
      have e : ∀ y, j ≠ y → j ∈ S.erase y := fun y hy => Finset.mem_erase.mpr ⟨hy, hj⟩
      by_cases hja : j = a
      · subst hja
        exact Or.inl ⟨hxb j (e b hab), hxc j (e c hac)⟩
      · by_cases hjb : j = b
        · subst hjb
          exact Or.inr (Or.inl ⟨hxa j (e a hja), hxc j (e c hbc)⟩)
        · exact Or.inr (Or.inr ⟨hxa j (e a hja), hxb j (e b hjb)⟩)
    · by_contra hno
      push Not at hno
      obtain ⟨l₁, l₂, hl⟩ := exists_clause S (hS ▸ hm) x
      have := hx l₁ l₂ fun t ht => (hl t).mpr (hno t ht)
      obtain ⟨j, hj, hjx⟩ := (hl x).mp this
      exact hjx rfl

/-! ### The SO-Krom definition -/

variable {L : Language.{0, 0}} [Finite (RelSym L)]

/-- The literal `xᵢ ≠ a` at a position of a constraint, in the guessed set of
variables sent to `true`. -/
noncomputable def klit (R : RelSym L) (p : Fin R.1 × Bool) : KromLit block (arityBound L) :=
  ⟨atom (pos R p.1), !p.2⟩

open Classical in
/-- The clause of a constraint of `R` with two literals, guarded by its
validity in the template. -/
noncomputable def clause (B : L.Structure Bool) (R : RelSym L)
    (c : Option (Fin R.1 × Bool) × Option (Fin R.1 × Bool)) :
    KromClause (L.sum Language.order) block (arityBound L) where
  guard := if KromValid (RelMap R.2) c.1 c.2 then
      Relations.formula (inlSym R.2) fun j => Term.var (pos R j)
    else ⊥
  lit₁ := c.1.map (klit R)
  lit₂ := c.2.map (klit R)

/-- **The SO-Krom program**: every clause with two literals valid in the
template, at every constraint. -/
noncomputable def prog (B : L.Structure Bool) :
    KromProgram (L.sum Language.order) block (arityBound L) :=
  letI := Fintype.ofFinite (RelSym L)
  (Finset.univ : Finset (RelSym L)).toList.flatMap fun R =>
    (Finset.univ : Finset (Option (Fin R.1 × Bool) × Option (Fin R.1 × Bool))).toList.map
      (clause B R)

variable (B : L.Structure Bool)

theorem mem_prog {c : KromClause (L.sum Language.order) block (arityBound L)} :
    c ∈ prog B ↔ ∃ R cc, c = clause B R cc := by
  simp [prog, eq_comm]

variable {A : Type} [L.Structure A] [LinearOrder A]

omit [L.Structure A] [LinearOrder A] in
open Classical in
theorem slot_iff (R : RelSym L) (l : Option (Fin R.1 × Bool)) (ρ : block.Assignment A)
    (v : Fin (arityBound L) → A) :
    KromLit.slotHolds (l.map (klit R)) ρ v ↔
      LitT l fun j => decide (ρ () fun _ => v (pos R j)) := by
  rcases l with _ | ⟨i, a⟩
  · rfl
  · cases a <;> simp [KromLit.slotHolds, KromLit.Holds, klit, LitT, SOAtom.Holds, atom]

open Classical in
theorem clause_holds (R : RelSym L) (cc : Option (Fin R.1 × Bool) × Option (Fin R.1 × Bool))
    (ρ : block.Assignment A) (v : Fin (arityBound L) → A) :
    (clause B R cc).Holds ρ v ↔
      (KromValid (RelMap R.2) cc.1 cc.2 ∧ RelMap R.2 (fun j => v (pos R j))) →
        LitT cc.1 (fun j => decide (ρ () fun _ => v (pos R j))) ∨
          LitT cc.2 (fun j => decide (ρ () fun _ => v (pos R j))) := by
  classical
  have hg : (clause B R cc).guard.Realize v ↔
      KromValid (RelMap R.2) cc.1 cc.2 ∧ RelMap R.2 (fun j => v (pos R j)) := by
    simp only [clause]
    split_ifs with h
    · simp only [Formula.realize_rel, Term.realize_var, h, true_and]
      exact Iff.rfl
    · simp [h]
  rw [KromClause.Holds, hg]
  exact imp_congr_right fun _ => or_congr (slot_iff R cc.1 ρ v) (slot_iff R cc.2 ρ v)

end CspKrom

open CspKrom CspHorn PPRed in
/-- **The CSP of a Boolean template closed under majority is SO-Krom
definable.** -/
theorem csp_sigmaSOKromDefinable_of_maj {L : Language.{0, 0}} [L.IsRelational]
    [Finite (RelSym L)] (B : L.Structure Bool) (h : IsPolymorphism (L := L) Bool maj3) :
    SigmaSOKromDefinable (@CSP L _ Bool B) := by
  have hcl : ∀ (n : ℕ) (R : L.Relations n) a b c, RelMap R a → RelMap R b → RelMap R c →
      RelMap R fun j => maj (a j) (b j) (c j) := fun n R a b c ha hb hc => by
    have := h n R ![a, b, c] fun i => match i with | 0 => ha | 1 => hb | 2 => hc
    simpa [maj3, maj] using this
  refine ⟨block, arityBound L, prog B, fun A _ _ _ _ => ⟨fun ⟨f⟩ => ?_, fun ⟨ρ, hρ⟩ => ?_⟩⟩
  · refine ⟨fun _ w => f (w 0) = true, fun v c hc => ?_⟩
    obtain ⟨R, cc, rfl⟩ := (CspKrom.mem_prog B).mp hc
    refine (clause_holds B R cc _ v).mpr ?_
    rintro ⟨hval, hR⟩
    simpa [Function.comp_def] using hval _ (f.map_rel R.2 _ hR)
  · classical
    refine ⟨⟨fun a => decide (ρ () fun _ => a), fun f => isEmptyElim f, ?_⟩⟩
    intro n R x hx
    refine mem_of_kromValid (hcl n R) _ fun l₁ l₂ hval => ?_
    have := (clause_holds B ⟨n, R⟩ (l₁, l₂) ρ (ext ⟨n, R⟩ x)).mp
      (hρ (ext ⟨n, R⟩ x) _ ((CspKrom.mem_prog B).mpr ⟨⟨n, R⟩, _, rfl⟩))
    simp only [ext_pos] at this
    exact this ⟨hval, hx⟩

/-- **Schaefer's theorem, majority case**: the CSP of a Boolean template with
majority as a polymorphism is in NL. -/
theorem csp_mem_NL_of_maj {L : Language.{0, 0}} [L.IsRelational] [Finite (PPRed.RelSym L)]
    (B : L.Structure Bool) (h : IsPolymorphism (L := L) Bool maj3) : @CSP L _ Bool B ∈ NL :=
  csp_sigmaSOKromDefinable_of_maj B h

/-- **Schaefer's theorem, majority case**: the CSP of a Boolean template with
majority as a polymorphism is in PTIME. -/
theorem csp_mem_PTIME_of_maj {L : Language.{0, 0}} [L.IsRelational] [Finite (PPRed.RelSym L)]
    (B : L.Structure Bool) (h : IsPolymorphism (L := L) Bool maj3) : @CSP L _ Bool B ∈ PTIME :=
  NL_subset_PTIME (csp_mem_NL_of_maj B h)

end DescriptiveComplexity
