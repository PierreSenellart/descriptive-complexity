/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Equiv.Defs

/-!
# Unambiguous walks

A nondeterministic walk is *unambiguous* when it has at most one accepting
run: at most one path leads from a starting node to an accepting node. This is
the condition that separates the unambiguous classes (UP in polynomial time,
UL in logarithmic space) from their nondeterministic counterparts, and this
file states it for an arbitrary relation `r` on an arbitrary type, with a
predicate `S` for the starting nodes and a predicate `T` for the accepting
ones. Nothing here is first-order.

## Two forms of one condition

The textbook definition counts computation paths, so the primary definition
`DescriptiveComplexity.UnambiguousWalk` is about lists: an *accepting walk*
(`DescriptiveComplexity.IsAccWalk`) is a nonempty list of nodes chained by `r`, whose
head is a starting node and whose last node is accepting, and the walk is
unambiguous when any two accepting walks are equal.

Lists are a poor thing to reason about, so the definition is put to work
through an equivalent form that mentions none
(`DescriptiveComplexity.unambiguousWalk_iff`). Call a node *useful*
(`DescriptiveComplexity.UsefulNode`) when some starting node reaches it and it reaches
some accepting node: the useful nodes are exactly those that lie on an
accepting walk. The walk is unambiguous if and only if

* at most one starting node is useful,
* `r` is functional between useful nodes, and
* no useful accepting node has a useful successor.

The third condition is the one a definition by “at most one accepting
configuration is reachable” would miss: a walk that passes through an
accepting node and goes on to another has two accepting runs, one a prefix of
the other. The three together also exclude a cycle through a useful node, with
no separate clause: by functionality a useful node on a cycle never leaves it,
so the accepting node it reaches lies on the cycle and has a useful successor.

## Transfer

Unambiguity is inherited along an injective map of nodes that preserves steps
and endpoints (`DescriptiveComplexity.UnambiguousWalk.of_injective`), hence invariant
under a bijection that carries steps to steps and endpoints to endpoints
(`DescriptiveComplexity.unambiguousWalk_congr`). A walk that is deterministic
outright, starts in one place and stops where it accepts is unambiguous
(`DescriptiveComplexity.unambiguousWalk_of_functional`).
-/

@[expose] public section

namespace DescriptiveComplexity

open Relation

variable {α β : Type*} (r : α → α → Prop) (S T : α → Prop)

/-! ### Accepting walks -/

/-- An *accepting walk*: a nonempty list of nodes, each related to the next,
that starts at a starting node and ends at an accepting one. -/
def IsAccWalk (l : List α) : Prop :=
  l.IsChain r ∧ ∃ h : l ≠ [], S (l.head h) ∧ T (l.getLast h)

/-- **Unambiguity**: there is at most one accepting walk. -/
def UnambiguousWalk : Prop :=
  ∀ l l' : List α, IsAccWalk r S T l → IsAccWalk r S T l' → l = l'

/-- A node is *useful* when it lies between a starting node and an accepting
one: some starting node reaches it, and it reaches some accepting node. -/
def UsefulNode (a : α) : Prop :=
  (∃ s, S s ∧ ReflTransGen r s a) ∧ ∃ t, T t ∧ ReflTransGen r a t

variable {r S T}

/-- A walk given by its first node and the rest is accepting when it is a
chain from a starting node to an accepting one. -/
theorem isAccWalk_cons {a : α} {l : List α} :
    IsAccWalk r S T (a :: l) ↔
      (a :: l).IsChain r ∧ S a ∧ T ((a :: l).getLast (List.cons_ne_nil a l)) :=
  ⟨fun ⟨hc, _, hs, ht⟩ => ⟨hc, hs, ht⟩, fun ⟨hc, hs, ht⟩ => ⟨hc, List.cons_ne_nil a l, hs, ht⟩⟩

/-- **Some accepting walk exists exactly when an accepting node is reachable
from a starting node.** -/
theorem exists_isAccWalk_iff :
    (∃ l, IsAccWalk r S T l) ↔ ∃ u v, S u ∧ T v ∧ ReflTransGen r u v := by
  constructor
  · rintro ⟨l, hc, hne, hs, ht⟩
    exact ⟨_, _, hs, ht, List.relationReflTransGen_of_exists_isChain l hc hne⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    obtain ⟨l, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen huv
    exact ⟨u :: l, isAccWalk_cons.mpr ⟨hc, hu, hl ▸ hv⟩⟩

/-- Two walks glued along a step: a chain from a starting node, a step out of
its last node, and a chain from there to an accepting node. -/
private theorem isAccWalk_append {s a b : α} {p q : List α} (hs : S s)
    (hp : (s :: p).IsChain r) (hpa : (s :: p).getLast (List.cons_ne_nil s p) = a)
    (hab : r a b) (hq : (b :: q).IsChain r)
    (ht : T ((b :: q).getLast (List.cons_ne_nil b q))) :
    IsAccWalk r S T ((s :: p) ++ (b :: q)) := by
  refine ⟨hp.append hq ?_, by simp, ?_, ?_⟩
  · intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil s p), Option.mem_def,
      Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hpa]
    exact hab
  · simpa using hs
  · rw [List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil b q)]
    exact ht

/-! ### The list-free form -/

/-- Along two chains out of one node reachable from a starting node, both
ending at accepting nodes, the walk has no choice: the chains are equal. -/
private theorem chain_unique
    (hfun : ∀ a b c, UsefulNode r S T a → UsefulNode r S T b → UsefulNode r S T c →
      r a b → r a c → b = c)
    (hstop : ∀ a b, T a → UsefulNode r S T a → UsefulNode r S T b → ¬ r a b) :
    ∀ (l l' : List α) (a : α), (∃ s, S s ∧ ReflTransGen r s a) →
      (a :: l).IsChain r → (a :: l').IsChain r →
      T ((a :: l).getLast (List.cons_ne_nil a l)) →
      T ((a :: l').getLast (List.cons_ne_nil a l')) → l = l' := by
  -- the next node of a chain that ends at an accepting node is useful
  have hnext : ∀ (a b : α) (m : List α), (∃ s, S s ∧ ReflTransGen r s a) →
      (a :: b :: m).IsChain r → T ((a :: b :: m).getLast (List.cons_ne_nil a (b :: m))) →
      r a b ∧ UsefulNode r S T b ∧ UsefulNode r S T a := by
    intro a b m ⟨s, hs, hsa⟩ hc ht
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast_cons_cons] at ht
    have hbt := List.relationReflTransGen_of_exists_isChain_cons m hc.2 rfl
    exact ⟨hc.1, ⟨⟨s, hs, hsa.tail hc.1⟩, _, ht, hbt⟩, ⟨s, hs, hsa⟩, _, ht, hbt.head hc.1⟩
  intro l
  induction l with
  | nil =>
    intro l' a ha _ hc' ht ht'
    cases l' with
    | nil => rfl
    | cons b m =>
      obtain ⟨hab, hb, -⟩ := hnext a b m ha hc' ht'
      exact (hstop a b ht ⟨ha, a, ht, ReflTransGen.refl⟩ hb hab).elim
  | cons b m ih =>
    intro l' a ha hc hc' ht ht'
    obtain ⟨hab, hb, hau⟩ := hnext a b m ha hc ht
    cases l' with
    | nil => exact (hstop a b ht' hau hb hab).elim
    | cons c m' =>
      obtain ⟨hac, hcu, -⟩ := hnext a c m' ha hc' ht'
      have hbc : b = c := hfun a b c hau hb hcu hab hac
      subst hbc
      rw [List.isChain_cons_cons] at hc hc'
      rw [List.getLast_cons_cons] at ht ht'
      rw [ih m' b hb.1 hc.2 hc'.2 ht ht']

/-- **Unambiguity without lists**: at most one accepting walk exists exactly
when at most one starting node is useful, the relation is functional between
useful nodes, and no useful accepting node has a useful successor. -/
theorem unambiguousWalk_iff :
    UnambiguousWalk r S T ↔
      (∀ a b, S a → S b → UsefulNode r S T a → UsefulNode r S T b → a = b) ∧
      (∀ a b c, UsefulNode r S T a → UsefulNode r S T b → UsefulNode r S T c →
        r a b → r a c → b = c) ∧
      (∀ a b, T a → UsefulNode r S T a → UsefulNode r S T b → ¬ r a b) := by
  constructor
  · intro h
    refine ⟨fun a b ha hb hau hbu => ?_, fun a b c hau hbu hcu hab hac => ?_,
      fun a b ha hau hbu hab => ?_⟩
    · obtain ⟨-, t, ht, hat⟩ := hau
      obtain ⟨-, t', ht', hbt⟩ := hbu
      obtain ⟨p, hp, hpl⟩ := List.exists_isChain_cons_of_relationReflTransGen hat
      obtain ⟨p', hp', hpl'⟩ := List.exists_isChain_cons_of_relationReflTransGen hbt
      exact (List.cons.inj (h _ _ (isAccWalk_cons.mpr ⟨hp, ha, hpl ▸ ht⟩)
        (isAccWalk_cons.mpr ⟨hp', hb, hpl' ▸ ht'⟩))).1
    · obtain ⟨⟨s, hs, hsa⟩, -⟩ := hau
      obtain ⟨-, t, ht, hbt⟩ := hbu
      obtain ⟨-, t', ht', hct⟩ := hcu
      obtain ⟨p, hp, hpl⟩ := List.exists_isChain_cons_of_relationReflTransGen hsa
      obtain ⟨q, hq, hql⟩ := List.exists_isChain_cons_of_relationReflTransGen hbt
      obtain ⟨q', hq', hql'⟩ := List.exists_isChain_cons_of_relationReflTransGen hct
      exact (List.cons.inj (List.append_cancel_left
        (h _ _ (isAccWalk_append hs hp hpl hab hq (hql ▸ ht))
          (isAccWalk_append hs hp hpl hac hq' (hql' ▸ ht'))))).1
    · obtain ⟨⟨s, hs, hsa⟩, -⟩ := hau
      obtain ⟨-, t, ht, hbt⟩ := hbu
      obtain ⟨p, hp, hpl⟩ := List.exists_isChain_cons_of_relationReflTransGen hsa
      obtain ⟨q, hq, hql⟩ := List.exists_isChain_cons_of_relationReflTransGen hbt
      have := h _ _ (isAccWalk_cons.mpr ⟨hp, hs, hpl ▸ ha⟩)
        (isAccWalk_append hs hp hpl hab hq (hql ▸ ht))
      exact List.cons_ne_nil b q (List.self_eq_append_right.mp this)
  · rintro ⟨hsrc, hfun, hstop⟩ l l' ⟨hc, hne, hs, ht⟩ ⟨hc', hne', hs', ht'⟩
    cases l with
    | nil => exact (hne rfl).elim
    | cons a m =>
      cases l' with
      | nil => exact (hne' rfl).elim
      | cons a' m' =>
        rw [List.head_cons] at hs hs'
        have hau : UsefulNode r S T a :=
          ⟨⟨a, hs, ReflTransGen.refl⟩, _, ht,
            List.relationReflTransGen_of_exists_isChain_cons m hc rfl⟩
        have hau' : UsefulNode r S T a' :=
          ⟨⟨a', hs', ReflTransGen.refl⟩, _, ht',
            List.relationReflTransGen_of_exists_isChain_cons m' hc' rfl⟩
        have haa : a = a' := hsrc a a' hs hs' hau hau'
        subst haa
        rw [chain_unique hfun hstop m m' a hau.1 hc hc' ht ht']

/-- **A deterministic walk from one starting node that stops where it accepts
is unambiguous.** -/
theorem unambiguousWalk_of_functional (hsrc : ∀ a b, S a → S b → a = b)
    (hfun : ∀ a b c, r a b → r a c → b = c) (hstop : ∀ a b, T a → ¬ r a b) :
    UnambiguousWalk r S T :=
  unambiguousWalk_iff.mpr ⟨fun a b ha hb _ _ => hsrc a b ha hb,
    fun a b c _ _ _ hab hac => hfun a b c hab hac, fun a b ha _ _ => hstop a b ha⟩

/-! ### Transfer -/

variable {r' : β → β → Prop} {S' T' : β → Prop}

/-- A chain that starts inside a set every step leads into stays inside it. -/
private theorem forall_mem_of_isChain {P : α → Prop} (hstep : ∀ a b, r a b → P b) :
    ∀ (l : List α) (a : α), (a :: l).IsChain r → P a → ∀ b ∈ a :: l, P b := by
  intro l
  induction l with
  | nil =>
    intro a _ ha b hb
    rw [List.mem_singleton.mp hb]
    exact ha
  | cons c l ih =>
    intro a hc ha b hb
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih c hc.2 (hstep _ _ hc.1) b hb

/-- A map that is injective on a set is injective on the lists drawn from
it. -/
private theorem map_inj_of_injOn {P : α → Prop} {f : α → β}
    (hf : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ l l' : List α, (∀ a ∈ l, P a) → (∀ a ∈ l', P a) → l.map f = l'.map f → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ h
    exact (List.map_eq_nil_iff.mp h.symm).symm
  | cons a l ih =>
    intro l' hl hl' h
    cases l' with
    | nil => exact absurd h (by simp)
    | cons a' l' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      rw [hf a a' (hl a List.mem_cons_self) (hl' a' List.mem_cons_self) h.1,
        ih l' (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          (fun b hb => hl' b (List.mem_cons_of_mem _ hb)) h.2]

/-- **Unambiguity is inherited along a map of nodes that is injective where
the walk goes**: the map preserves steps and endpoints, and is injective on a
set that holds every starting node and both ends of every step, so that
distinct accepting walks have distinct images. -/
theorem UnambiguousWalk.of_injOn (h : UnambiguousWalk r' S' T') (f : α → β) (P : α → Prop)
    (hf : ∀ a b, P a → P b → f a = f b → a = b)
    (hstep : ∀ a b, r a b → P b ∧ r' (f a) (f b))
    (hsrc : ∀ a, S a → P a ∧ S' (f a)) (htgt : ∀ a, T a → T' (f a)) :
    UnambiguousWalk r S T := by
  have hmap : ∀ l, IsAccWalk r S T l → IsAccWalk r' S' T' (l.map f) := by
    rintro l ⟨hc, hne, hs, ht⟩
    refine ⟨List.isChain_map_of_isChain f (fun a b hab => (hstep a b hab).2) hc,
      by simpa using hne, ?_, ?_⟩
    · rw [List.head_map]
      exact (hsrc _ hs).2
    · rw [List.getLast_map]
      exact htgt _ ht
  have hP : ∀ l, IsAccWalk r S T l → ∀ a ∈ l, P a := by
    rintro l ⟨hc, hne, hs, -⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons a m =>
      exact forall_mem_of_isChain (fun a b hab => (hstep a b hab).1) m a hc (hsrc _ hs).1
  exact fun l l' hl hl' =>
    map_inj_of_injOn hf l l' (hP l hl) (hP l' hl') (h _ _ (hmap l hl) (hmap l' hl'))

/-- **Unambiguity is inherited along an injective map of nodes** that
preserves steps and endpoints: distinct accepting walks have distinct
images. -/
theorem UnambiguousWalk.of_injective (h : UnambiguousWalk r' S' T') (f : α → β)
    (hf : Function.Injective f) (hstep : ∀ a b, r a b → r' (f a) (f b))
    (hsrc : ∀ a, S a → S' (f a)) (htgt : ∀ a, T a → T' (f a)) :
    UnambiguousWalk r S T :=
  h.of_injOn f (fun _ => True) (fun _ _ _ _ hab => hf hab)
    (fun a b hab => ⟨trivial, hstep a b hab⟩) (fun a ha => ⟨trivial, hsrc a ha⟩) htgt

/-- **Unambiguity is invariant under a bijection of nodes** carrying steps to
steps and endpoints to endpoints. -/
theorem unambiguousWalk_congr (e : α ≃ β) (hstep : ∀ a b, r a b ↔ r' (e a) (e b))
    (hsrc : ∀ a, S a ↔ S' (e a)) (htgt : ∀ a, T a ↔ T' (e a)) :
    UnambiguousWalk r S T ↔ UnambiguousWalk r' S' T' := by
  refine ⟨fun h => h.of_injective e.symm e.symm.injective (fun a b hab => ?_) (fun a ha => ?_)
    fun a ha => ?_, fun h => h.of_injective e e.injective (fun a b => (hstep a b).mp)
    (fun a => (hsrc a).mp) fun a => (htgt a).mp⟩
  · rwa [hstep, e.apply_symm_apply, e.apply_symm_apply]
  · rwa [hsrc, e.apply_symm_apply]
  · rwa [htgt, e.apply_symm_apply]

end DescriptiveComplexity
