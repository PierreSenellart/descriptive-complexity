/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.SharpP
public import DescriptiveComplexity.OrderedComposition
public import DescriptiveComplexity.Hierarchy
public import Mathlib.SetTheory.Cardinal.NatCard
import all DescriptiveComplexity.SecondOrderPull

/-!
# Randomized classes, as operators on a deterministic class

A probabilistic machine is a deterministic one reading a random string. Here
the random string is an assignment `ρ` of a second-order block `B`, and the
deterministic machine is a problem `Q` of a class `𝒞` over the instance
expanded by `ρ`: the **acceptance count**
(`DescriptiveComplexity.acceptCount`) is the number of assignments `ρ` with
`Q (A, ρ)`, and the probability of acceptance is that count divided by the
number of all assignments. A randomized class asks a relation `R` of these two
numbers, under a promise `S` on them
(`DescriptiveComplexity.ProbDefinable`), and is
`DescriptiveComplexity.probClass S R 𝒞`. This is Schöning's operator form of
the probabilistic classes; the classes are Gill's
([Gill 1977][gill1977computational]).

* `DescriptiveComplexity.ComplexityClass.oneSided`, `R·𝒞`: the probability is
  zero or at least one half, and the answer is whether it is nonzero.
* `DescriptiveComplexity.ComplexityClass.boundedError`, `BP·𝒞`: the
  probability is at most one third or at least two thirds, and the answer is
  whether it is at least two thirds.
* `DescriptiveComplexity.RP` is `R·PTIME`, `DescriptiveComplexity.coRP` its
  complement, `DescriptiveComplexity.ZPP` the intersection of the two, and
  `DescriptiveComplexity.BPP` is `BP·PTIME`.

Two things fix the shape of the definition. The denominator is the number of
assignments of the *same* block as the numerator; two unrelated counts, as in
`DescriptiveComplexity.countClass`, would let the denominator be `1`, and
`R·𝒞` would then be NP. And `Q` is a problem of `𝒞`, not a first-order kernel
as for NP: the run of the machine, guessed as more second-order variables,
would change the denominator. With `Q` in PTIME, the definition is that of a
probabilistic polynomial-time machine, by the Immerman–Vardi theorem.

As for the counting classes, `Q` reads the instance together with a linear
order, and the promise and the answer have to hold for every order: a
probabilistic machine has bounded error on every encoding of its input. The
order is what makes the classes closed under ordered reductions
(`DescriptiveComplexity.ProbDefinable.of_orderedReduction`): the block is
pulled back through the interpretation, its assignments on the interpreted
universe corresponding bijectively to those of the pulled block on the
instance (`DescriptiveComplexity.acceptCount_map`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Acceptance counts -/

section Count

variable {L : Language.{0, 0}} [L.IsRelational]

/-- A decision problem read through an interpretation. -/
def DecisionProblem.pullback {L' : Language.{0, 0}} [L'.IsRelational] {Tag : Type} {dim : ℕ}
    (Q : DecisionProblem L') (I : FOInterpretation L L' Tag dim) : DecisionProblem L where
  Holds A _ := Q (I.Map A)
  iso_invariant e := Q.iso_invariant (I.mapLEquiv e)

/-- A decision problem read through an interpretation reduces to the problem
itself, by that interpretation. -/
def DecisionProblem.pullbackReduction {L' : Language.{0, 0}} [L'.IsRelational] {Tag : Type}
    [Finite Tag] [Nonempty Tag] {dim : ℕ} (Q : DecisionProblem L')
    (I : FOInterpretation L L' Tag dim) : Q.pullback I ≤ᶠᵒ Q where
  Tag := Tag
  dim := dim
  toInterpretation := I
  correct _ _ _ _ := Iff.rfl

/-- **The acceptance count**: the number of assignments `ρ` of the block `B`
for which the problem `Q` holds of the structure `A` expanded by `ρ`. -/
noncomputable def acceptCount (B : SOBlock) (Q : DecisionProblem (L.sum B.lang)) (A : Type)
    [inst : L.Structure A] : ℕ :=
  Nat.card {ρ : B.Assignment A //
    @DecisionProblem.Holds _ _ Q A (@sumStructure L B.lang A inst (B.structure ρ))}

/-- The acceptance count does not distinguish isomorphic structures. -/
theorem acceptCount_iso (B : SOBlock) (Q : DecisionProblem (L.sum B.lang)) {A A' : Type}
    [L.Structure A] [L.Structure A'] (e : A ≃[L] A') :
    acceptCount B Q A = acceptCount B Q A' :=
  Nat.card_congr (Equiv.subtypeEquiv (B.mapAssignEquiv e.toEquiv) fun ρ =>
    @DecisionProblem.iso_invariant _ _ Q A A' (@sumStructure L B.lang A _ (B.structure ρ))
      (@sumStructure L B.lang A' _ (B.structure (B.mapAssign e.toEquiv ρ)))
      (B.extendEquiv e ρ))

/-- The number of assignments of a block does not depend on the universe
beyond its cardinality. -/
theorem card_assignment_congr (B : SOBlock) {A A' : Type} (e : A ≃ A') :
    Nat.card (B.Assignment A) = Nat.card (B.Assignment A') :=
  Nat.card_congr (B.mapAssignEquiv e)

/-- The acceptance count is at most the number of assignments. -/
theorem acceptCount_le (B : SOBlock) (Q : DecisionProblem (L.sum B.lang)) (A : Type)
    [L.Structure A] [Finite A] : acceptCount B Q A ≤ Nat.card (B.Assignment A) :=
  Finite.card_subtype_le _

variable {L₂ : Language.{0, 0}} [L₂.IsRelational] {Tag : Type} [Finite Tag] {d : ℕ}

/-- **The acceptance count through an interpretation**: counting on the
interpreted structure is counting the pulled block on the instance, for the
problem read through the interpretation extended along the block. -/
theorem acceptCount_map (I : FOInterpretation L L₂ Tag d) (B : SOBlock)
    (Q : DecisionProblem (L₂.sum B.lang)) (A : Type) [instA : L.Structure A] :
    acceptCount B Q (I.Map A) = acceptCount (B.pull Tag d) (Q.pullback (I.extendSO B)) A := by
  refine Nat.card_congr (Equiv.subtypeEquiv (B.pullAssignEquiv Tag d A) fun ρ => ?_)
  let := (B.pull Tag d).structure (B.pullAssign ρ)
  exact (@DecisionProblem.iso_invariant _ _ Q ((I.extendSO B).Map A) (I.Map A)
    (FOInterpretation.mapStructure (I.extendSO B) A)
    (@sumStructure L₂ B.lang (I.Map A) (I.mapStructure A) (B.structure ρ))
    (I.extendSOEquiv B A ρ)).symm

omit [L.IsRelational] [L₂.IsRelational] in
/-- The number of assignments through an interpretation: those of the pulled
block on the instance. -/
theorem card_assignment_map (I : FOInterpretation L L₂ Tag d) (B : SOBlock) (A : Type) :
    Nat.card (B.Assignment (I.Map A)) = Nat.card ((B.pull Tag d).Assignment A) :=
  Nat.card_congr (B.pullAssignEquiv Tag d A)

end Count

/-! ### Problems defined by a probability -/

section Definable

variable {L : Language.{0, 0}} [L.IsRelational]

/-- A decision problem is **defined by the relation `R` between the acceptance
count and the number of assignments, under the promise `S`, over the class
`𝒞`**, if some block `B` and some problem `Q` of `𝒞` over the ordered
expansion by `B` satisfy, on nonempty finite ordered structures, `S` of the
two numbers, and the problem holds exactly when they satisfy `R`. -/
def ProbDefinable (S R : ℕ → ℕ → Prop) (C : ComplexityClass) (P : DecisionProblem L) : Prop :=
  ∃ (B : SOBlock) (Q : DecisionProblem ((L.sum Language.order).sum B.lang)), Q ∈ C ∧
    ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
      S (acceptCount B Q A) (Nat.card (B.Assignment A)) ∧
        (P A ↔ R (acceptCount B Q A) (Nat.card (B.Assignment A)))

variable {S R : ℕ → ℕ → Prop} {C : ComplexityClass}

/-- The definition only depends on the finite instances of the problem. -/
theorem ProbDefinable.congr {P P' : DecisionProblem L}
    (h : ∀ (A : Type) [L.Structure A] [Finite A], P A ↔ P' A) (hP : ProbDefinable S R C P) :
    ProbDefinable S R C P' := by
  obtain ⟨B, Q, hQ, hφ⟩ := hP
  exact ⟨B, Q, hQ, fun A _ _ _ _ => ⟨(hφ A).1, (h A).symm.trans (hφ A).2⟩⟩

variable {L' : Language.{0, 0}} [L'.IsRelational] {P : DecisionProblem L}
  {P' : DecisionProblem L'}

/-- **Closure under ordered first-order reductions**: the block is pulled back
through the interpretation extended with the lexicographic order, and the
problem of `𝒞` is read through the interpretation extended along the block,
which is a first-order reduction to it. Both numbers are preserved. -/
theorem ProbDefinable.of_orderedReduction (f : P ≤ᶠᵒ[≤] P') (h : ProbDefinable S R C P') :
    ProbDefinable S R C P := by
  obtain ⟨B, Q, hQ, hφ⟩ := h
  let := f.tagFinite
  let := f.tagNonempty
  let : LinearOrder f.Tag := finiteLinearOrder f.Tag
  refine ⟨B.pull f.Tag f.dim, Q.pullback (f.toInterpretation.ordExtend.extendSO B),
    C.mem_of_foReduction (Q.pullbackReduction _) hQ, ?_⟩
  intro A _ _ _ _
  let := f.toInterpretation.mapLinearOrder A
  have : Finite (f.toInterpretation.Map A) := f.toInterpretation.map_finite A
  have : Nonempty (f.toInterpretation.Map A) := f.toInterpretation.map_nonempty A
  have h1 := acceptCount_map f.toInterpretation.ordExtend B Q A
  rw [acceptCount_iso B Q (f.toInterpretation.ordExtendLEquiv A)] at h1
  have h2 := card_assignment_map f.toInterpretation.ordExtend B A
  rw [← h1, ← h2, f.correct A]
  exact hφ (f.toInterpretation.Map A)

/-- Closure under first-order reductions. -/
theorem ProbDefinable.of_foReduction (f : P ≤ᶠᵒ P') (h : ProbDefinable S R C P') :
    ProbDefinable S R C P :=
  h.of_orderedReduction f.toOrdered

end Definable

/-! ### The classes -/

/-- **The class of the problems defined by the relation `R` between the
acceptance count and the number of assignments, under the promise `S`, over
the class `𝒞`**, with cofinal hardness. -/
noncomputable def probClass (S R : ℕ → ℕ → Prop) (C : ComplexityClass) : ComplexityClass :=
  ComplexityClass.ofMem (ProbDefinable S R C)
    (fun f h => h.of_foReduction f)
    (fun f h => h.of_orderedReduction f)
    (fun h => ⟨fun hP => hP.congr h, fun hQ => hQ.congr fun A _ _ => (h A).symm⟩)

theorem mem_probClass_iff {S R : ℕ → ℕ → Prop} {C : ComplexityClass} {L : Language.{0, 0}}
    [L.IsRelational] (P : DecisionProblem L) : P ∈ probClass S R C ↔ ProbDefinable S R C P :=
  Iff.rfl

/-- **`R·𝒞`, one-sided error**: the probability of acceptance is zero or at
least one half, and the answer is whether it is nonzero. -/
noncomputable def ComplexityClass.oneSided (C : ComplexityClass) : ComplexityClass :=
  probClass (fun c t => c = 0 ∨ t ≤ 2 * c) (fun c _ => c ≠ 0) C

theorem mem_oneSided_iff {C : ComplexityClass} {L : Language.{0, 0}} [L.IsRelational]
    (P : DecisionProblem L) :
    P ∈ C.oneSided ↔ ProbDefinable (fun c t => c = 0 ∨ t ≤ 2 * c) (fun c _ => c ≠ 0) C P :=
  Iff.rfl

/-- **`BP·𝒞`, bounded two-sided error**: the probability of acceptance is at
most one third or at least two thirds, and the answer is whether it is at
least two thirds. -/
noncomputable def ComplexityClass.boundedError (C : ComplexityClass) : ComplexityClass :=
  probClass (fun c t => 3 * c ≤ t ∨ 2 * t ≤ 3 * c) (fun c t => 2 * t ≤ 3 * c) C

theorem mem_boundedError_iff {C : ComplexityClass} {L : Language.{0, 0}} [L.IsRelational]
    (P : DecisionProblem L) :
    P ∈ C.boundedError ↔
      ProbDefinable (fun c t => 3 * c ≤ t ∨ 2 * t ≤ 3 * c) (fun c t => 2 * t ≤ 3 * c) C P :=
  Iff.rfl

/-- **RP**: randomized polynomial time with one-sided error. -/
noncomputable def RP : ComplexityClass :=
  PTIME.oneSided

/-- **coRP**: the complements of the problems of RP. -/
noncomputable def coRP : ComplexityClass :=
  RP.compl

/-- **ZPP**, zero-error probabilistic polynomial time, taken as `RP ∩ coRP`.
Classically ZPP is defined by machines whose expected running time is
polynomial, and that this is `RP ∩ coRP` is a theorem of
[Gill 1977][gill1977computational]; expected time has no counterpart here. -/
noncomputable def ZPP : ComplexityClass :=
  .ofMem (fun P => P ∈ RP ∧ P ∈ coRP)
    (fun f h => ⟨RP.mem_of_foReduction f h.1, coRP.mem_of_foReduction f h.2⟩)
    (fun f h => ⟨RP.mem_of_orderedReduction f h.1, coRP.mem_of_orderedReduction f h.2⟩)
    (fun h => and_congr (RP.mem_congr_finite h) (coRP.mem_congr_finite h))

/-- **BPP**: randomized polynomial time with bounded two-sided error. -/
noncomputable def BPP : ComplexityClass :=
  PTIME.boundedError

end DescriptiveComplexity
