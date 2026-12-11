/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Hilbert10.Gadgets

/-!
# Numbering the nodes of a syntax tree by equations

The mathematics of the reduction of `DescriptiveComplexity.WFCODEHALT` to
`DescriptiveComplexity.HILBERT10`, with no formula and no interpretation in it.

`DescriptiveComplexity.Hilbert10.Guard` says at which nodes each kind of system is
drawn, and `DescriptiveComplexity.Hilbert10.Coded` what a solution of all of them
amounts to: three numbers per node – its unknown and the copies of those of
its children – in the relation of every system drawn there, the copies being
linked to the children. The theorem is
`DescriptiveComplexity.Hilbert10.wfCodehalt_iff_exists_coded`:

* from a solution, every node with unknown `encode c + 1` *draws the code `c`*
  (`DescriptiveComplexity.Hilbert10.Coded.decodesTo`, by induction on `c`): its unknown
  is not `0`, so it carries a mark and has the children the mark needs, the
  relation of the mark makes `c` have that constructor and numbers its
  arguments by the unknowns of the children, and the induction hypothesis
  applies to them. The root's unknown numbers a halting code, which the root
  therefore draws;
* conversely, on a well-formed instance a node draws at most one code, and
  numbering every node by the code it draws – `0` if none – solves every
  system. This is where well-formedness is needed: with two marks, or two
  first children, the equations of one reading would contradict the other.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Hilbert10

open FirstOrder

open Language Structure

open Nat.Partrec (Code)

open Nat.Partrec.Code (eval)

open Encodable Denumerable

/-! ### Where the systems are drawn -/

/-- The constructors with a first argument. -/
def Needs1 (t : CodeTag) : Prop := t = .pair ∨ t = .comp ∨ t = .prec ∨ t = .rfind

/-- The constructors with a second argument. -/
def Needs2 (t : CodeTag) : Prop := t = .pair ∨ t = .comp ∨ t = .prec

instance : DecidablePred Needs1 := fun t => by unfold Needs1; infer_instance

instance : DecidablePred Needs2 := fun t => by unfold Needs2; infer_instance

section Guards

variable {A : Type} [Language.code.Structure A]

/-- **A node that cannot draw a code**: it carries no mark, or a mark whose
constructor needs a child the node does not have. -/
def BadNode (x : A) : Prop :=
  (∀ t, ¬Mark t x) ∨ (∃ t, Needs1 t ∧ Mark t x ∧ ¬∃ a, CArg1 x a) ∨
    ∃ t, Needs2 t ∧ Mark t x ∧ ¬∃ b, CArg2 x b

/-- **Where each kind of system is drawn.** -/
def Guard : HGadget → A → Prop
  | .mark t, x => Mark t x
  | .zero, x => BadNode x
  | .root, x => CRoot x
  | .bad, _ => ¬CodeGood A

/-- **A solution of the systems of an instance**, with the auxiliary unknowns
of each system projected away: at every node, the relation of every system
drawn there, and the copies linked to the children. -/
structure Coded (E I1 I2 : A → ℕ) : Prop where
  /-- The relation of every system drawn at a node. -/
  gad : ∀ g x, Guard g x → gadgetRel g (E x) (I1 x) (I2 x)
  /-- The first copy is the unknown of the first child. -/
  link1 : ∀ x a, CArg1 x a → I1 x = E a
  /-- The second copy is the unknown of the second child. -/
  link2 : ∀ x b, CArg2 x b → I2 x = E b

/-! ### From a solution to a halting code -/

theorem Coded.decodesTo {E I1 I2 : A → ℕ} (h : Coded E I1 I2) :
    ∀ (c : Code) (x : A), E x = encode c + 1 → DecodesTo x c := by
  have facts : ∀ (c : Code) (x : A), E x = encode c + 1 →
      Mark (tagOf c) x ∧ ChildRel c (I1 x) (I2 x) ∧ ¬BadNode x := by
    intro c x hx
    have hbad : ¬BadNode x := fun hb => by
      have : E x = 0 := h.gad .zero x hb
      omega
    refine ⟨?_, ?_, hbad⟩
    · obtain ⟨t, ht⟩ := not_forall_not.mp fun hall => hbad (Or.inl hall)
      rcases h.gad (.mark t) x ht with h0 | ⟨c', hc', htag, -⟩
      · omega
      · obtain rfl : c' = c := encode_injective (by omega)
        rwa [htag]
    · obtain ⟨t, ht⟩ := not_forall_not.mp fun hall => hbad (Or.inl hall)
      rcases h.gad (.mark t) x ht with h0 | ⟨c', hc', -, hch⟩
      · omega
      · obtain rfl : c' = c := encode_injective (by omega)
        exact hch
  have arg1 : ∀ (t : CodeTag) (x : A), Needs1 t → Mark t x → ¬BadNode x → ∃ a, CArg1 x a :=
    fun t x hn hm hbad => by
      by_contra hna
      exact hbad (Or.inr (Or.inl ⟨t, hn, hm, hna⟩))
  have arg2 : ∀ (t : CodeTag) (x : A), Needs2 t → Mark t x → ¬BadNode x → ∃ b, CArg2 x b :=
    fun t x hn hm hbad => by
      by_contra hnb
      exact hbad (Or.inr (Or.inr ⟨t, hn, hm, hnb⟩))
  intro c
  induction c with
  | zero => exact fun x hx => (facts _ x hx).1
  | succ => exact fun x hx => (facts _ x hx).1
  | left => exact fun x hx => (facts _ x hx).1
  | right => exact fun x hx => (facts _ x hx).1
  | pair cf cg ihf ihg =>
    intro x hx
    obtain ⟨hm, ⟨h1, h2⟩, hbad⟩ := facts _ x hx
    obtain ⟨a, ha⟩ := arg1 .pair x (by simp [Needs1]) hm hbad
    obtain ⟨b, hb⟩ := arg2 .pair x (by simp [Needs2]) hm hbad
    exact ⟨hm, a, b, ha, hb, ihf a (by rw [← h.link1 x a ha, h1]),
      ihg b (by rw [← h.link2 x b hb, h2])⟩
  | comp cf cg ihf ihg =>
    intro x hx
    obtain ⟨hm, ⟨h1, h2⟩, hbad⟩ := facts _ x hx
    obtain ⟨a, ha⟩ := arg1 .comp x (by simp [Needs1]) hm hbad
    obtain ⟨b, hb⟩ := arg2 .comp x (by simp [Needs2]) hm hbad
    exact ⟨hm, a, b, ha, hb, ihf a (by rw [← h.link1 x a ha, h1]),
      ihg b (by rw [← h.link2 x b hb, h2])⟩
  | prec cf cg ihf ihg =>
    intro x hx
    obtain ⟨hm, ⟨h1, h2⟩, hbad⟩ := facts _ x hx
    obtain ⟨a, ha⟩ := arg1 .prec x (by simp [Needs1]) hm hbad
    obtain ⟨b, hb⟩ := arg2 .prec x (by simp [Needs2]) hm hbad
    exact ⟨hm, a, b, ha, hb, ihf a (by rw [← h.link1 x a ha, h1]),
      ihg b (by rw [← h.link2 x b hb, h2])⟩
  | rfind' cf ihf =>
    intro x hx
    obtain ⟨hm, h1, hbad⟩ := facts _ x hx
    obtain ⟨a, ha⟩ := arg1 .rfind x (by simp [Needs1]) hm hbad
    exact ⟨hm, a, ha, ihf a (by rw [← h.link1 x a ha, h1])⟩

/-- **A solution makes the instance a yes-instance.** -/
theorem Coded.wfCodehalt [Nonempty A] {E I1 I2 : A → ℕ} (h : Coded E I1 I2) :
    WFCODEHALT A := by
  have hgood : CodeGood A := by
    by_contra hbad
    exact h.gad .bad (Classical.arbitrary A) hbad
  obtain ⟨r, hr⟩ := hgood.root
  obtain ⟨c, hc, hd⟩ := h.gad .root r hr
  exact ⟨⟨r, c, hr, h.decodesTo c r hc, hd⟩, hgood⟩

/-! ### From a halting code to a solution -/

private theorem mark_of_decodesTo : ∀ (c : Code) (x : A), DecodesTo x c → Mark (tagOf c) x
  | .zero, _, h => h
  | .succ, _, h => h
  | .left, _, h => h
  | .right, _, h => h
  | .pair _ _, _, h => h.1
  | .comp _ _, _, h => h.1
  | .prec _ _, _, h => h.1
  | .rfind' _, _, h => h.1

private theorem arg1_of_decodesTo : ∀ (c : Code) (x : A), DecodesTo x c → Needs1 (tagOf c) →
    ∃ a, CArg1 x a
  | .zero, _, _, hn => absurd hn (by simp [Needs1, tagOf])
  | .succ, _, _, hn => absurd hn (by simp [Needs1, tagOf])
  | .left, _, _, hn => absurd hn (by simp [Needs1, tagOf])
  | .right, _, _, hn => absurd hn (by simp [Needs1, tagOf])
  | .pair _ _, _, ⟨_, a, _, ha, _⟩, _ => ⟨a, ha⟩
  | .comp _ _, _, ⟨_, a, _, ha, _⟩, _ => ⟨a, ha⟩
  | .prec _ _, _, ⟨_, a, _, ha, _⟩, _ => ⟨a, ha⟩
  | .rfind' _, _, ⟨_, a, ha, _⟩, _ => ⟨a, ha⟩

private theorem arg2_of_decodesTo : ∀ (c : Code) (x : A), DecodesTo x c → Needs2 (tagOf c) →
    ∃ b, CArg2 x b
  | .zero, _, _, hn => absurd hn (by simp [Needs2, tagOf])
  | .succ, _, _, hn => absurd hn (by simp [Needs2, tagOf])
  | .left, _, _, hn => absurd hn (by simp [Needs2, tagOf])
  | .right, _, _, hn => absurd hn (by simp [Needs2, tagOf])
  | .pair _ _, _, ⟨_, _, b, _, hb, _⟩, _ => ⟨b, hb⟩
  | .comp _ _, _, ⟨_, _, b, _, hb, _⟩, _ => ⟨b, hb⟩
  | .prec _ _, _, ⟨_, _, b, _, hb, _⟩, _ => ⟨b, hb⟩
  | .rfind' _, _, _, hn => absurd hn (by simp [Needs2, tagOf])

open Classical in
/-- **A yes-instance has a solution**: number every node by the code it
draws. -/
theorem exists_coded (h : WFCODEHALT A) : ∃ E I1 I2 : A → ℕ, Coded E I1 I2 := by
  obtain ⟨⟨r, cr, hr, hdr, hhalt⟩, hgood⟩ := h
  let E : A → ℕ := fun x => if hx : ∃ c, DecodesTo x c then encode hx.choose + 1 else 0
  have hE : ∀ (x : A) (c : Code), DecodesTo x c → E x = encode c + 1 := by
    intro x c hc
    have hx : ∃ c, DecodesTo x c := ⟨c, hc⟩
    simp only [E, hx, ↓reduceDIte]
    rw [decodesTo_unique hgood.wf _ _ x hx.choose_spec hc]
  have hE0 : ∀ x : A, (¬∃ c, DecodesTo x c) → E x = 0 := by
    intro x hx
    simp only [E, hx, ↓reduceDIte]
  let I1 : A → ℕ := fun x => if hx : ∃ a, CArg1 x a then E hx.choose else 0
  have hI1 : ∀ x a : A, CArg1 x a → I1 x = E a := by
    intro x a ha
    have hx : ∃ a, CArg1 x a := ⟨a, ha⟩
    simp only [I1, hx, ↓reduceDIte]
    rw [hgood.wf.arg1_fun x _ _ hx.choose_spec ha]
  let I2 : A → ℕ := fun x => if hx : ∃ b, CArg2 x b then E hx.choose else 0
  have hI2 : ∀ x b : A, CArg2 x b → I2 x = E b := by
    intro x b hb
    have hx : ∃ b, CArg2 x b := ⟨b, hb⟩
    simp only [I2, hx, ↓reduceDIte]
    rw [hgood.wf.arg2_fun x _ _ hx.choose_spec hb]
  have hchild : ∀ (c : Code) (x : A), DecodesTo x c → ChildRel c (I1 x) (I2 x) := by
    intro c x hc
    cases c with
    | zero => trivial
    | succ => trivial
    | left => trivial
    | right => trivial
    | pair cf cg =>
      obtain ⟨-, a, b, ha, hb, hf, hg⟩ := hc
      exact ⟨by rw [hI1 x a ha, hE a cf hf], by rw [hI2 x b hb, hE b cg hg]⟩
    | comp cf cg =>
      obtain ⟨-, a, b, ha, hb, hf, hg⟩ := hc
      exact ⟨by rw [hI1 x a ha, hE a cf hf], by rw [hI2 x b hb, hE b cg hg]⟩
    | prec cf cg =>
      obtain ⟨-, a, b, ha, hb, hf, hg⟩ := hc
      exact ⟨by rw [hI1 x a ha, hE a cf hf], by rw [hI2 x b hb, hE b cg hg]⟩
    | rfind' cf =>
      obtain ⟨-, a, ha, hf⟩ := hc
      change I1 x = encode cf + 1
      rw [hI1 x a ha, hE a cf hf]
  refine ⟨E, I1, I2, ⟨fun g x hg => ?_, hI1, hI2⟩⟩
  cases g with
  | mark t =>
    by_cases hx : ∃ c, DecodesTo x c
    · obtain ⟨c, hc⟩ := hx
      exact Or.inr ⟨c, hE x c hc, hgood.wf.exclusive x _ _ (mark_of_decodesTo c x hc) hg,
        hchild c x hc⟩
    · exact Or.inl (hE0 x hx)
  | zero =>
    refine hE0 x ?_
    rintro ⟨c, hc⟩
    have hm := mark_of_decodesTo c x hc
    rcases hg with hall | ⟨t, hn, ht, hna⟩ | ⟨t, hn, ht, hnb⟩
    · exact hall _ hm
    · rw [hgood.wf.exclusive x _ _ ht hm] at hn
      exact hna (arg1_of_decodesTo c x hc hn)
    · rw [hgood.wf.exclusive x _ _ ht hm] at hn
      exact hnb (arg2_of_decodesTo c x hc hn)
  | root =>
    obtain rfl : x = r := hgood.root_unique x r hg hr
    exact ⟨cr, hE x cr hdr, hhalt⟩
  | bad => exact absurd hgood hg

/-- **The instance is a yes-instance exactly when its systems have a
solution.** -/
theorem wfCodehalt_iff_exists_coded [Nonempty A] :
    WFCODEHALT A ↔ ∃ E I1 I2 : A → ℕ, Coded E I1 I2 :=
  ⟨exists_coded, fun ⟨_, _, _, h⟩ => h.wfCodehalt⟩

end Guards

end Hilbert10

end DescriptiveComplexity
