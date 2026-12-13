/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.BooleanClone
public import DescriptiveComplexity.Problems.Csp.Reduction
public import DescriptiveComplexity.Hierarchy

/-!
# Horn, dual-Horn, and constant Boolean templates are in PTIME

Four of Schaefer's tractable cases, by one SO-Horn definition
(`DescriptiveComplexity.CspHorn.prog`): guess the set `T` of variables sent to
a value `s`, and check every Horn clause in `T` that the relation of a
constraint satisfies in the template. With `s = true` these are Horn clauses,
with `s = false` dual-Horn clauses.

* A relation closed under conjunction is the set of models of the Horn clauses
  it satisfies (`DescriptiveComplexity.CspHorn.mem_of_hornValid`): a tuple
  outside it violates the clause whose body is its true positions, with no
  head if no tuple of the relation is above it, and with a head a position
  where the conjunction of those above it is true otherwise. Dually for
  disjunction with `s = false`.
* When a constant `c` is a polymorphism, every nonempty relation contains the
  constant tuple, and the clause with empty body and no head, which the
  program checks at every constraint, says the relation is nonempty.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure SchaeferOp

namespace CspHorn

open PPRed

/-! ### Horn descriptions of Boolean relations -/

/-- Conjunction when `s` is true, disjunction when it is false. -/
def op (s a b : Bool) : Bool := if s then a && b else a || b

theorem op_eq (s a b : Bool) : op s a b = s ↔ a = s ∧ b = s := by
  revert s a b; decide

/-- The Horn clause in the positions with value `s`, with that body and that
head (`none` for no head), holds in every tuple of `R`. -/
def HornValid {n : ℕ} (s : Bool) (R : (Fin n → Bool) → Prop) (body : Finset (Fin n))
    (head : Option (Fin n)) : Prop :=
  ∀ t, R t → (∀ j ∈ body, t j = s) → head.elim False fun h => t h = s

variable {s : Bool} {n : ℕ} {R : (Fin n → Bool) → Prop}

theorem exists_meet (hR : ∀ a b, R a → R b → R fun j => op s (a j) (b j))
    (U : Finset (Fin n → Bool)) (hU : U.Nonempty) (hUR : ∀ t ∈ U, R t) :
    ∃ m, R m ∧ ∀ j, m j = s ↔ ∀ t ∈ U, t j = s := by
  classical
  induction U using Finset.induction_on with
  | empty => exact absurd hU Finset.not_nonempty_empty
  | insert a U _ ih =>
    by_cases hU' : U.Nonempty
    · obtain ⟨m, hm, hmj⟩ := ih hU' fun t ht => hUR t (Finset.mem_insert_of_mem ht)
      refine ⟨fun j => op s (a j) (m j), hR _ _ (hUR a (Finset.mem_insert_self a U)) hm,
        fun j => ?_⟩
      rw [op_eq, hmj, Finset.forall_mem_insert]
    · rw [Finset.not_nonempty_iff_eq_empty] at hU'
      subst hU'
      exact ⟨a, hUR a (by simp), fun j => by simp⟩

/-- **A relation closed under `op s` is the set of models of the Horn
clauses in `s` it satisfies.** -/
theorem mem_of_hornValid (hR : ∀ a b, R a → R b → R fun j => op s (a j) (b j))
    (x : Fin n → Bool)
    (hx : ∀ body head, HornValid s R body head → (∀ j ∈ body, x j = s) →
      head.elim False fun h => x h = s) : R x := by
  classical
  by_contra hxR
  let body := Finset.univ.filter fun j => x j = s
  have hxb : ∀ j ∈ body, x j = s := fun j hj => (Finset.mem_filter.mp hj).2
  let U := Finset.univ.filter fun t => R t ∧ ∀ j ∈ body, t j = s
  have hmemU : ∀ t, t ∈ U ↔ R t ∧ ∀ j ∈ body, t j = s := fun t => by simp [U]
  by_cases hU : U.Nonempty
  · obtain ⟨m, hm, hmj⟩ := exists_meet hR U hU fun t ht => ((hmemU t).mp ht).1
    have hmb : ∀ j ∈ body, m j = s := fun j hj => (hmj j).mpr fun t ht => ((hmemU t).mp ht).2 j hj
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ x j := by
      by_contra h
      push Not at h
      exact hxR (funext h ▸ hm)
    have hxj : x j ≠ s := fun h =>
      hj (by rw [h]; exact hmb j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hmj' : m j = s := by cases s <;> cases hm' : m j <;> cases hx' : x j <;> simp_all
    exact hxj (hx body (some j) (fun t ht htb => (hmj j).mp hmj' t ((hmemU t).mpr ⟨ht, htb⟩))
      hxb)
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    exact hx body none (fun t ht htb => by
      have : t ∈ U := (hmemU t).mpr ⟨ht, htb⟩
      rw [hU] at this
      exact absurd this (Finset.notMem_empty t)) hxb

/-! ### The SO-Horn definition -/

/-- The guessed relation: the elements sent to `s`. -/
@[reducible] def block : SOBlock where
  ι := Unit
  arity _ := 1

/-- The atom “the `i`-th variable is sent to `s`”. -/
def atom {k : ℕ} (i : Fin k) : SOAtom block k := ⟨(), fun _ => i⟩

variable {L : Language.{0, 0}} [Finite (RelSym L)]

/-- A relation symbol of the template, in the ordered vocabulary. -/
abbrev inlSym {n : ℕ} (R : L.Relations n) : (L.sum Language.order).Relations n := Sum.inl R

/-- A position of a constraint, among the universally quantified variables. -/
noncomputable def pos (R : RelSym L) (j : Fin R.1) : Fin (arityBound L) :=
  Fin.castLE (lt_arityBound R).le j

open Classical in
/-- The clause of a constraint of `R` with a body and a head, guarded by its
validity in the template. -/
noncomputable def clause (B : L.Structure Bool) (s : Bool) (R : RelSym L)
    (c : Finset (Fin R.1) × Option (Fin R.1)) :
    HornClause (L.sum Language.order) block (arityBound L) where
  guard := if HornValid s (RelMap R.2) c.1 c.2 then
      Relations.formula (inlSym R.2) fun j => Term.var (pos R j)
    else ⊥
  body := c.1.toList.map fun j => atom (pos R j)
  head := c.2.map fun j => atom (pos R j)

/-- **The SO-Horn program**: every clause valid in the template, at every
constraint. -/
noncomputable def prog (B : L.Structure Bool) (s : Bool) :
    HornProgram (L.sum Language.order) block (arityBound L) :=
  letI := Fintype.ofFinite (RelSym L)
  (Finset.univ : Finset (RelSym L)).toList.flatMap fun R =>
    (Finset.univ : Finset (Finset (Fin R.1) × Option (Fin R.1))).toList.map (clause B s R)

variable (B : L.Structure Bool) (s : Bool)

theorem mem_prog {c : HornClause (L.sum Language.order) block (arityBound L)} :
    c ∈ prog B s ↔ ∃ R cc, c = clause B s R cc := by
  simp [prog, eq_comm]

variable {A : Type} [L.Structure A] [LinearOrder A]

theorem clause_holds (R : RelSym L) (cc : Finset (Fin R.1) × Option (Fin R.1))
    (ρ : block.Assignment A) (v : Fin (arityBound L) → A) :
    (clause B s R cc).Holds ρ v ↔
      (HornValid s (RelMap R.2) cc.1 cc.2 ∧ RelMap R.2 (fun j => v (pos R j)) ∧
        ∀ j ∈ cc.1, ρ () fun _ => v (pos R j)) →
        cc.2.elim False fun h => ρ () fun _ => v (pos R h) := by
  classical
  have hg : (clause B s R cc).guard.Realize v ↔
      HornValid s (RelMap R.2) cc.1 cc.2 ∧ RelMap R.2 (fun j => v (pos R j)) := by
    simp only [clause]
    split_ifs with h
    · simp only [Formula.realize_rel, Term.realize_var, h, true_and]
      exact Iff.rfl
    · simp [h]
  have hb : (∀ a ∈ (clause B s R cc).body, a.Holds ρ v) ↔
      ∀ j ∈ cc.1, ρ () fun _ => v (pos R j) := by
    simp [clause, SOAtom.Holds, atom]
  have hh : (clause B s R cc).HeadHolds ρ v ↔
      cc.2.elim False fun h => ρ () fun _ => v (pos R h) := by
    rcases cc with ⟨b, _ | h⟩ <;> rfl
  rw [HornClause.Holds, hg, hb, hh, and_assoc]

/-- A tuple of the instance, extended to all the universally quantified
variables. -/
noncomputable def ext [Nonempty A] (R : RelSym L) (x : Fin R.1 → A) : Fin (arityBound L) → A :=
  fun i => if h : (i : ℕ) < R.1 then x ⟨i, h⟩ else Classical.arbitrary A

omit [L.Structure A] [LinearOrder A] in
theorem ext_pos [Nonempty A] (R : RelSym L) (x : Fin R.1 → A) (j : Fin R.1) :
    ext R x (pos R j) = x j := by
  simp [ext, pos]

end CspHorn

open CspHorn PPRed in
/-- **The CSP of a Boolean template closed under conjunction (`s = true`) or
disjunction (`s = false`), or having a constant polymorphism, is SO-Horn
definable.** -/
theorem csp_sigmaSOHornDefinable {L : Language.{0, 0}} [L.IsRelational] [Finite (RelSym L)]
    (B : L.Structure Bool) (s : Bool)
    (h : (∀ (n : ℕ) (R : L.Relations n) a b, RelMap R a → RelMap R b →
        RelMap R fun j => op s (a j) (b j)) ∨ ∃ c, IsPolymorphism (L := L) Bool (const c)) :
    SigmaSOHornDefinable (@CSP L _ Bool B) := by
  refine ⟨block, arityBound L, prog B s, fun A _ _ _ _ => ⟨fun ⟨f⟩ => ?_, fun ⟨ρ, hρ⟩ => ?_⟩⟩
  · refine ⟨fun _ w => f (w 0) = s, fun v c hc => ?_⟩
    obtain ⟨R, cc, rfl⟩ := (mem_prog B s).mp hc
    refine (clause_holds B s R cc _ v).mpr ?_
    rintro ⟨hval, hR, hbody⟩
    have := hval _ (f.map_rel R.2 _ hR) hbody
    rcases cc with ⟨b, _ | hd⟩
    · exact this
    · exact this
  · have key : ∀ (R : RelSym L) (x : Fin R.1 → A), RelMap R.2 x → ∀ body head,
        HornValid s (RelMap R.2) body head → (∀ j ∈ body, ρ () fun _ => x j) →
        head.elim False fun h => ρ () fun _ => x h := by
      intro R x hx body head hval hbody
      have := (clause_holds B s R (body, head) ρ (ext R x)).mp
        (hρ (ext R x) _ ((mem_prog B s).mpr ⟨R, _, rfl⟩))
      simp only [ext_pos] at this
      exact this ⟨hval, hx, hbody⟩
    rcases h with hcl | ⟨c, hc⟩
    · classical
      refine ⟨⟨fun a => if ρ () (fun _ => a) then s else !s, fun f => isEmptyElim f, ?_⟩⟩
      intro n R x hx
      refine mem_of_hornValid (hcl n R) _ fun body head hval hbody => ?_
      have hiff : ∀ a : A, ((if ρ () (fun _ => a) then s else !s) = s) ↔ ρ () fun _ => a :=
        fun a => by split_ifs with h <;> simp [h]
      have := key ⟨n, R⟩ x hx body head hval fun j hj => (hiff _).mp (hbody j hj)
      rcases head with _ | hd
      · exact this
      · exact (hiff _).mpr this
    · refine ⟨⟨fun _ => c, fun f => isEmptyElim f, ?_⟩⟩
      intro n R x hx
      by_cases hne : ∃ t : Fin n → Bool, RelMap R t
      · obtain ⟨t, ht⟩ := hne
        exact hc n R (fun _ => t) fun _ => ht
      · exact (key ⟨n, R⟩ x hx ∅ none (fun t ht => absurd ⟨t, ht⟩ hne) fun _ h =>
          absurd h (Finset.notMem_empty _)).elim

open CspHorn in
/-- **Schaefer's theorem, four tractable cases**: the CSP of a Boolean
template with a constant, conjunction, or disjunction as a polymorphism is in
PTIME. -/
theorem csp_mem_PTIME_of_horn {L : Language.{0, 0}} [L.IsRelational]
    [Finite (PPRed.RelSym L)] (B : L.Structure Bool)
    (h : IsPolymorphism (L := L) Bool (const false) ∨ IsPolymorphism (L := L) Bool (const true) ∨
      IsPolymorphism (L := L) Bool and2 ∨ IsPolymorphism (L := L) Bool or2) :
    @CSP L _ Bool B ∈ PTIME := by
  have closed : ∀ {s : Bool} {g : (Fin 2 → Bool) → Bool}, (∀ x, g x = op s (x 0) (x 1)) →
      IsPolymorphism (L := L) Bool g → ∀ (n : ℕ) (R : L.Relations n) a b, RelMap R a →
        RelMap R b → RelMap R fun j => op s (a j) (b j) := by
    intro s g hg hpol n R a b ha hb
    have := hpol n R ![a, b] fun i => match i with | 0 => ha | 1 => hb
    simpa [hg] using this
  rcases h with h | h | h | h
  · exact csp_sigmaSOHornDefinable B true (Or.inr ⟨false, h⟩)
  · exact csp_sigmaSOHornDefinable B true (Or.inr ⟨true, h⟩)
  · exact csp_sigmaSOHornDefinable B true (Or.inl (closed (fun _ => rfl) h))
  · exact csp_sigmaSOHornDefinable B false (Or.inl (closed (fun _ => rfl) h))

end DescriptiveComplexity
