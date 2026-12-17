/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.Amplify
public import DescriptiveComplexity.Counting.Indicator
public import DescriptiveComplexity.Counting.DecisionClasses
public import Mathlib.Algebra.BigOperators.Ring.Finset
import all DescriptiveComplexity.Counting.Class
import all DescriptiveComplexity.Counting.SharpP

/-!
# Acceptance counts are witness counts, and `BPP ⊆ PP`

The acceptance count of a problem of PTIME is the number of witnesses of an
existential second-order sentence
(`DescriptiveComplexity.exists_witnessCount_eq_acceptCount`): the indicator of
the problem is in `#P` (`DescriptiveComplexity.indicator_mem_FP`, through FP),
its witnesses being unique – the stage comparison of the least fixed point –
so guessing the assignment of the block together with that witness counts the
accepted assignments exactly. The order of the indicator's definition is the
order of the instance, and the two blocks are merged into one.

Bounded error is then a comparison of two witness counts, the acceptance
count and the number of all assignments, so
`BPP ⊆ PP` (`DescriptiveComplexity.BPP_subset_PP`), through
`DescriptiveComplexity.countClass_subset_of_poly`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Collapsing the two orders and merging the two blocks -/

section Collapse

variable (L : Language.{0, 0}) (B B' : SOBlock)

/-- The vocabulary of a kernel over the ordered expansion of the expansion of
`L.sum order` by `B`, by a block `B'`, read over the ordered expansion of `L`
by the merged block: both orders become the one order. -/
def collapseMerge :
    (((L.sum Language.order).sum B.lang).sum Language.order).sum B'.lang →ᴸ
      (L.sum Language.order).sum (SOBlock.cons B B').lang where
  onFunction := fun {_} f =>
    match f with
    | Sum.inl (Sum.inl (Sum.inl f)) => Sum.inl f
    | Sum.inl (Sum.inl (Sum.inr f)) => isEmptyElim f
    | Sum.inl (Sum.inr f) => isEmptyElim f
    | Sum.inr f => isEmptyElim f
  onRelation := fun {_} r =>
    match r with
    | Sum.inl (Sum.inl (Sum.inl r)) => Sum.inl r
    | Sum.inl (Sum.inl (Sum.inr r)) => Sum.inr ⟨Sum.inl r.val, r.property⟩
    | Sum.inl (Sum.inr r) => Sum.inl (Sum.inr r)
    | Sum.inr r => Sum.inr ⟨Sum.inr r.val, r.property⟩

variable {L B B'} {A : Type} [instL : L.Structure A] [LinearOrder A]
  (ρ : B.Assignment A) (ρ' : B'.Assignment A)

theorem collapseMerge_isExpansionOn :
    @LHom.IsExpansionOn _ _ (collapseMerge L B B') A
      (@sumStructure _ B'.lang A
        (@sumOrderStructure ((L.sum Language.order).sum B.lang) A
          (@sumStructure _ B.lang A (sumOrderStructure L A) (B.structure ρ)) _)
        (B'.structure ρ'))
      (@sumStructure _ (SOBlock.cons B B').lang A (sumOrderStructure L A)
        ((SOBlock.cons B B').structure (consAssign ρ ρ'))) := by
  let := B.structure ρ
  let := B'.structure ρ'
  let := (SOBlock.cons B B').structure (consAssign ρ ρ')
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with ((f | f) | f) | f
    · rfl
    · exact isEmptyElim f
    · exact isEmptyElim f
    · exact isEmptyElim f
  · intro n r x
    rcases r with ((r | r) | r) | r <;> rfl

end Collapse

/-! ### The acceptance count of a problem of PTIME -/

open Classical in
/-- Counting assignments of a merged block, fiber by fiber over the first
block. -/
theorem card_cons_subtype (B B' : SOBlock) (A : Type) [Finite A]
    (R : (SOBlock.cons B B').Assignment A → Prop) :
    letI := Fintype.ofFinite (B.Assignment A)
    Nat.card {μ // R μ} = ∑ ρ : B.Assignment A, Nat.card {ρ' // R (consAssign ρ ρ')} := by
  let := Fintype.ofFinite (B.Assignment A)
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    ((Equiv.subtypeEquiv (consAssignEquiv B B' A).symm fun _ => Iff.rfl).symm.trans
      (Equiv.subtypeProdEquivSigmaSubtype fun ρ ρ' => R (consAssign ρ ρ')))

section Count

variable {L : Language.{0, 0}} [L.IsRelational]

/-- **The acceptance count of a problem of PTIME is a witness count**, over the
ordered expansion: the indicator of the problem has exactly one witness on its
yes-instances and none elsewhere, and the merged block guesses the assignment
with that witness. -/
theorem exists_witnessCount_eq_acceptCount {B : SOBlock}
    {Q : DecisionProblem ((L.sum Language.order).sum B.lang)} (hQ : Q ∈ PTIME) :
    ∃ (B'' : SOBlock) (φ : ((L.sum Language.order).sum B''.lang).Sentence),
      ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
        witnessCount B'' φ A = acceptCount B Q A := by
  classical
  obtain ⟨B', φ, hφ⟩ := (mem_sharpP_iff _).mp (FP_subset_sharpP (indicator_mem_FP hQ))
  refine ⟨SOBlock.cons B B', (collapseMerge L B B').onSentence φ, fun A _ _ _ _ => ?_⟩
  let := Fintype.ofFinite (B.Assignment A)
  -- the witnesses of the merged kernel, as pairs, then as a sigma type over `ρ`
  have hfib : ∀ ρ : B.Assignment A,
      Nat.card {ρ' : B'.Assignment A //
        @Sentence.Realize _ A
          (@sumStructure (L.sum Language.order) (SOBlock.cons B B').lang A _
            ((SOBlock.cons B B').structure (consAssign ρ ρ')))
          ((collapseMerge L B B').onSentence φ)} =
        if @DecisionProblem.Holds _ _ Q A
          (@sumStructure (L.sum Language.order) B.lang A _ (B.structure ρ)) then 1 else 0 := by
    intro ρ
    let := B.structure ρ
    have h := hφ A
    rw [DecisionProblem.indicator_apply] at h
    rw [h, witnessCount]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ' => ?_)
    let := B'.structure ρ'
    let := (SOBlock.cons B B').structure (consAssign ρ ρ')
    have := collapseMerge_isExpansionOn (L := L) ρ ρ'
    exact LHom.realize_onSentence A (collapseMerge L B B') φ
  rw [witnessCount, acceptCount, card_cons_subtype, Finset.sum_congr rfl fun ρ _ => hfib ρ,
    Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [L.IsRelational] in
/-- The witnesses of the kernel `⊤` are all the assignments. -/
theorem witnessCount_top (B : SOBlock) (A : Type) [L.Structure A] :
    witnessCount B (⊤ : (L.sum B.lang).Sentence) A = Nat.card (B.Assignment A) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun ρ =>
    @Sentence.realize_top _ A (@sumStructure L B.lang A _ (B.structure ρ)))

end Count

/-! ### `BPP ⊆ PP` -/

/-- **BPP ⊆ PP** ([Gill 1977][gill1977computational]): the answer of a
bounded-error definition is a comparison of the acceptance count with the
number of all assignments, both witness counts. -/
theorem BPP_subset_PP : BPP ⊆ PP := by
  intro L _ P hP
  obtain ⟨B, Q, hQ, hφ⟩ := hP
  obtain ⟨B'', φ, hw⟩ := exists_witnessCount_eq_acceptCount hQ
  have hmem : P ∈ countClass (fun _ _ => True) (fun c d => 2 * d ≤ 3 * c) :=
    ⟨B'', φ, B, ⊤, fun A _ _ _ _ => ⟨trivial, by
      rw [hw A, witnessCount_top]
      exact (hφ A).2⟩⟩
  refine countClass_subset_of_poly (.add (.add .fst (.add .fst .fst)) .one) (.add .snd .snd)
    (fun _ _ _ => trivial) (fun c d _ => ?_) hmem
  simp only [CountPoly.eval]
  omega

/-- **RP ⊆ PP**, through BPP. -/
theorem RP_subset_PP : RP ⊆ PP :=
  fun _ _ _ h => BPP_subset_PP (RP_subset_BPP h)

end DescriptiveComplexity
