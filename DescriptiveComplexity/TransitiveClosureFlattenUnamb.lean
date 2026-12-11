/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.TransitiveClosureFlatten
public import DescriptiveComplexity.UnambiguousWalk
import all DescriptiveComplexity.TransitiveClosureFlatten
import all DescriptiveComplexity.TransitiveClosureDecide

/-!
# Flattening keeps a walk unambiguous

The flat walk of `DescriptiveComplexity.ParamTCSpec.flat` suspends an outer walk
at a node, runs the decider of the step to a candidate successor, and resumes
at the candidate where the decider says `yes`. When the candidate is *guessed*,
the flat walk has exactly the accepting runs of the outer one, provided the
deciders are functional: a wrong guess leads to a `no` and is stuck, and a
right one is followed by the single run of its decider.

`DescriptiveComplexity.ParamTCSpec.flat_unambiguous` is that statement,
between two given nodes of the outer walk: if the outer walk has at most one
run from the first to the second, so has the flat walk between their
encodings. It is what lets unambiguous logarithmic space be closed under
reductions that compute in logarithmic space.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace ParamTCSpec

variable {L : Language.{0, 0}} {B : SOBlock}
variable (S : ParamTCSpec ((L.sum Language.order).sum B.lang))
variable (D : S.Mode → S.Mode → Decider L ((Fin S.k ⊕ Fin S.k) ⊕ Fin S.par))

section Unambiguous

variable {A : Type} [L.Structure A] [LinearOrder A]
  [instE : ((L.sum Language.order).sum B.lang).Structure A] {z : Fin S.par → A} [Nonempty A]

omit instE in
/-- When guessing, a step between decider nodes is a step of one decider. -/
private theorem run_of_stepAt {p p' : S.Mode × S.Mode} {d : (D p.1 p.2).Mode}
    {d' : (D p'.1 p'.2).Mode} {t t' : S.FlatCoord D → A}
    (h : (S.flat D false).StepAt z (Sum.inr ⟨p, d⟩, t) (Sum.inr ⟨p', d'⟩, t')) :
    ∃ h : p = p', (D p.1 p.2).StepAt (dpar t z) (d, tsl t p)
        (cast (congrArg (fun q : S.Mode × S.Mode => (D q.1 q.2).Mode) h.symm) d', tsl t' p) ∧
      ∀ c, ¬S.InSlice D p c → t' c = t c := by
  by_cases hp : p = p'
  · subst hp
    rcases (S.flat_stepAt_inr_inr_same D z p d d' t t').mp h with ⟨hs, hc⟩ | ⟨hdet, -⟩
    · exact ⟨rfl, hs, hc⟩
    · exact Bool.noConfusion hdet
  · exact Bool.noConfusion ((S.flat_stepAt_inr_inr_ne D z hp d d' t t').mp h).1

/-- **The first outer node after entering a decider**: when guessing, a decider
entered at its start leads to an outer node only through a `yes`, so the step
it decides holds and the walk passes through the encoding of the candidate. -/
private theorem flat_first_outer (hD : S.DecidesSteps D z) {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a)
    (p : S.Mode × S.Mode) (t₀ : S.FlatCoord D → A) {n : S.Mode} {t'' : S.FlatCoord D → A}
    (h : (S.flat D false).ReachAt z (Sum.inr ⟨p, (D p.1 p.2).start⟩, t₀) (Sum.inl n, t'')) :
    S.StepAt z (p.1, tx t₀) (p.2, ty t₀) ∧
      (S.flat D false).ReachAt z (S.flatEnc D false a₀ (p.2, ty t₀)) (Sum.inl n, t'') := by
  have key := reach_invariant
    (P := fun c : (S.flat D false).Node A =>
      (∃ (d : (D p.1 p.2).Mode) (t : S.FlatCoord D → A), c = (Sum.inr ⟨p, d⟩, t) ∧
        tx t = tx t₀ ∧ ty t = ty t₀ ∧
        ∃ u₀, (D p.1 p.2).ReachAt (dpar t₀ z) ((D p.1 p.2).start, u₀) (d, tsl t p)) ∨
      (S.StepAt z (p.1, tx t₀) (p.2, ty t₀) ∧
        (S.flat D false).ReachAt z (S.flatEnc D false a₀ (p.2, ty t₀)) c))
    (fun c b hc hcb => ?_) h
    (Or.inl ⟨_, t₀, rfl, rfl, rfl, _, Relation.ReflTransGen.refl⟩)
  · rcases key with ⟨d, t, he, -⟩ | hk
    · exact absurd (congrArg Prod.fst he) Sum.inl_ne_inr
    · exact hk
  · rcases hc with ⟨d, t, rfl, hx, hy, u₀, hd⟩ | ⟨hst, hr⟩
    · have hpar : dpar t z = dpar t₀ z := by
        rw [← S.dpar_eq D z t, ← S.dpar_eq D z t₀, hx, hy]
      obtain ⟨mb, tb⟩ := b
      rcases mb with n' | ⟨p', d'⟩
      · obtain ⟨hp, he, hxb, hyb, hsb⟩ := (S.flat_stepAt_inr_inl D z p d n' t tb).mp hcb
        rw [hpar] at he
        have hst : S.StepAt z (p.1, tx t₀) (p.2, ty t₀) := by
          have hd' := hd
          have he' := he
          rw [← S.dpar_eq D z t₀] at hd' he'
          exact ((hD p (tx t₀) (ty t₀) _).1).mp ⟨_, hd', he'⟩
        refine Or.inr ⟨hst, ?_⟩
        have hb : ((Sum.inl n' : S.FlatMode D), tb) = S.flatEnc D false a₀ (p.2, ty t₀) := by
          refine Prod.ext (congrArg Sum.inl hp.symm) (S.tuple_ext D ?_ ?_ ?_)
          · exact hxb.trans hy
          · exact funext fun i => bot_unique (hyb i) hbot
          · exact fun q => funext fun c => bot_unique (hsb ⟨q, c⟩) hbot
        rw [hb]
      · obtain ⟨hp, hs, hcopy⟩ := S.run_of_stepAt D hcb
        subst hp
        have hxb : tx tb = tx t :=
          funext fun i => hcopy _ (by rintro ⟨d, h⟩; exact absurd h Sum.inl_ne_inr)
        have hyb : ty tb = ty t :=
          funext fun i => hcopy _ (by rintro ⟨d, h⟩; exact absurd h Sum.inl_ne_inr)
        refine Or.inl ⟨d', tb, rfl, hxb.trans hx, hyb.trans hy, u₀, ?_⟩
        rw [hpar] at hs
        exact hd.tail hs
    · exact Or.inr ⟨hst, hr.tail hcb⟩

/-- **Flattening keeps a walk unambiguous**: with functional deciders that
decide its steps, the guessing flat walk has at most one run between the
encodings of two nodes when the outer walk has at most one between them. -/
theorem flat_unambiguous (hD : S.DecidesSteps D z)
    (hDf : ∀ p : S.Mode × S.Mode, (D p.1 p.2).Functional A) {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a)
    (s t : S.Node A) (h : UnambiguousWalk (S.StepAt z) (· = s) (· = t)) :
    UnambiguousWalk ((S.flat D false).StepAt z) (· = S.flatEnc D false a₀ s)
      (· = S.flatEnc D false a₀ t) := by
  obtain ⟨-, hfun, hstop⟩ := unambiguousWalk_iff.mp h
  -- an outer node the flat walk reaches from the source is reached by the outer walk
  have hfrom : ∀ (m : S.Mode) (tc : S.FlatCoord D → A),
      (S.flat D false).ReachAt z (S.flatEnc D false a₀ s) (Sum.inl m, tc) →
      S.ReachAt z s (m, tx tc) := by
    intro m tc hr
    rcases S.flatInv_of_reachAt D hD a₀ s hr with ⟨m', t', he, hr'⟩ | ⟨p, d, t', he, -⟩
    · obtain ⟨hm, ht⟩ := Prod.mk.inj he
      rw [Sum.inl.inj hm, ht]
      exact hr'
    · exact absurd (congrArg Prod.fst he) Sum.inl_ne_inr
  -- a decider entered at its start that leads to the target decides a step that holds
  have hto : ∀ (p : S.Mode × S.Mode) (tb : S.FlatCoord D → A),
      (S.flat D false).ReachAt z (Sum.inr ⟨p, (D p.1 p.2).start⟩, tb)
        (S.flatEnc D false a₀ t) →
      S.StepAt z (p.1, tx tb) (p.2, ty tb) ∧ S.ReachAt z (p.2, ty tb) t := by
    intro p tb hr
    obtain ⟨hst, hr'⟩ := S.flat_first_outer D hD hbot p tb hr
    exact ⟨hst, S.reachAt_of_flat_reachAt D hD a₀ _ _ hr'⟩
  refine unambiguousWalk_iff.mpr ⟨fun a b ha hb _ _ => ha.trans hb.symm, ?_, ?_⟩
  · rintro ⟨ma, ta⟩ ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ ⟨⟨_, rfl, hsa⟩, -⟩ ⟨-, _, rfl, h1t⟩ ⟨-, _, rfl, h2t⟩ h₁ h₂
    rcases ma with m | ⟨p, d⟩
    · rcases m₁ with n₁ | ⟨p₁, d₁⟩
      · exact absurd h₁ (S.flat_not_stepAt_inl_inl D z m n₁ ta t₁)
      rcases m₂ with n₂ | ⟨p₂, d₂⟩
      · exact absurd h₂ (S.flat_not_stepAt_inl_inl D z m n₂ ta t₂)
      obtain ⟨hp₁, hd₁, -, hx₁, hs₁⟩ := (S.flat_stepAt_inl_inr D z m p₁ d₁ ta t₁).mp h₁
      obtain ⟨hp₂, hd₂, -, hx₂, hs₂⟩ := (S.flat_stepAt_inl_inr D z m p₂ d₂ ta t₂).mp h₂
      subst hd₁
      subst hd₂
      obtain ⟨hst₁, hr₁⟩ := hto p₁ t₁ h1t
      obtain ⟨hst₂, hr₂⟩ := hto p₂ t₂ h2t
      rw [hp₁, hx₁] at hst₁
      rw [hp₂, hx₂] at hst₂
      have hs0 := hfrom m ta hsa
      have hB : ((p₁.2, ty t₁) : S.Node A) = (p₂.2, ty t₂) :=
        hfun (m, tx ta) _ _ ⟨⟨s, rfl, hs0⟩, t, rfl, Relation.ReflTransGen.head hst₁ hr₁⟩
          ⟨⟨s, rfl, hs0.tail hst₁⟩, t, rfl, hr₁⟩ ⟨⟨s, rfl, hs0.tail hst₂⟩, t, rfl, hr₂⟩
          hst₁ hst₂
      obtain ⟨hn, hy⟩ := Prod.mk.inj hB
      have hp : p₁ = p₂ := Prod.ext (hp₁.trans hp₂.symm) hn
      subst hp
      rw [S.tuple_ext D (hx₁.trans hx₂.symm) hy
        fun q => funext fun c => bot_unique (hs₁ ⟨q, c⟩) (hs₂ ⟨q, c⟩)]
    · rcases m₁ with n₁ | ⟨p₁, d₁⟩ <;> rcases m₂ with n₂ | ⟨p₂, d₂⟩
      · obtain ⟨hn₁, -, hx₁, hy₁, hs₁⟩ := (S.flat_stepAt_inr_inl D z p d n₁ ta t₁).mp h₁
        obtain ⟨hn₂, -, hx₂, hy₂, hs₂⟩ := (S.flat_stepAt_inr_inl D z p d n₂ ta t₂).mp h₂
        rw [← hn₁, ← hn₂, S.tuple_ext D (hx₁.trans hx₂.symm)
          (funext fun i => bot_unique (hy₁ i) (hy₂ i))
          fun q => funext fun c => bot_unique (hs₁ ⟨q, c⟩) (hs₂ ⟨q, c⟩)]
      · obtain ⟨-, he₁, -⟩ := (S.flat_stepAt_inr_inl D z p d n₁ ta t₁).mp h₁
        obtain ⟨hp', hs, -⟩ := S.run_of_stepAt D h₂
        subst hp'
        exact absurd he₁ ((hDf p).not_exit_of_step hs)
      · obtain ⟨-, he₂, -⟩ := (S.flat_stepAt_inr_inl D z p d n₂ ta t₂).mp h₂
        obtain ⟨hp', hs, -⟩ := S.run_of_stepAt D h₁
        subst hp'
        exact absurd he₂ ((hDf p).not_exit_of_step hs)
      · obtain ⟨hp₁, hs₁, hc₁⟩ := S.run_of_stepAt D h₁
        obtain ⟨hp₂, hs₂, hc₂⟩ := S.run_of_stepAt D h₂
        subst hp₁
        subst hp₂
        obtain ⟨hd, hsl⟩ := Prod.mk.inj ((hDf p).step_unique hs₁ hs₂)
        have ht : t₁ = t₂ := by
          funext c
          by_cases hc : S.InSlice D p c
          · obtain ⟨e, rfl⟩ := hc
            exact congrFun hsl e
          · rw [hc₁ c hc, hc₂ c hc]
        rw [ht]
        exact congrArg (fun d => ((Sum.inr ⟨p, d⟩ : S.FlatMode D), t₂)) hd
  · rintro _ ⟨mb, tb⟩ rfl ⟨⟨_, rfl, hst⟩, -⟩ ⟨-, _, rfl, hbt⟩ hab
    rcases mb with n | ⟨p, d⟩
    · exact absurd hab (S.flat_not_stepAt_inl_inl D z t.1 n _ tb)
    obtain ⟨hp, hd, -, hx, -⟩ := (S.flat_stepAt_inl_inr D z t.1 p d _ tb).mp hab
    subst hd
    obtain ⟨hstep, hr⟩ := hto p tb hbt
    have hx' : tx tb = t.2 := hx
    rw [hp, hx'] at hstep
    have hs0 : S.ReachAt z s t := S.reachAt_of_flat_reachAt D hD a₀ s t hst
    exact hstop t (p.2, ty tb) rfl ⟨⟨s, rfl, hs0⟩, t, rfl, Relation.ReflTransGen.refl⟩
      ⟨⟨s, rfl, hs0.tail hstep⟩, t, rfl, hr⟩ hstep

end Unambiguous

end ParamTCSpec

end DescriptiveComplexity
