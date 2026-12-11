/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.FP
public import DescriptiveComplexity.Counting.Class
public import DescriptiveComplexity.Counting.Relativized
public import DescriptiveComplexity.OrderWalk

/-!
# Counting reductions with several oracle calls, and the class `FP^#P`

A parsimonious, a subtractive or a one-call reduction asks its target a bounded
number of questions. The reductions of this file ask **polynomially many**, one
for each tuple of parameters, and combine the answers by a function of FP.

## One step

A `DescriptiveComplexity.TuringStep C D` consists of

* **query families**: relativized ordered first-order interpretations with `k`
  *parameters*, so that each tuple `p̄` of `k` elements of the instance defines
  an instance of `D`. A parameter is a unary relation holding of exactly one
  element (`DescriptiveComplexity.paramLang`), which lets the interpretations
  be ordinary `DescriptiveComplexity.RelFOInterpretation`s;
* a **width**, two numbers `c` and `m`: the answers are read on their
  `c * |A| ^ m` low binary digits, in `c` groups addressed by `m`-tuples. The
  groups are what leaves more than one digit at a one-element instance;
* a **post-processing**: a definition in QFO(LFP), the logic of FP
  (`DescriptiveComplexity.QLFPDef`), over the vocabulary of `C` expanded with
  `c` relations of arity `k + m` for each family
  (`DescriptiveComplexity.ansLang`), where `Ans_τ(p̄, b̄)` says that the digit
  whose rank is that of `(τ, b̄)`, groups first and tuples lexicographically,
  of the answer at the parameter `p̄` is `1`
  (`DescriptiveComplexity.ansStructure`). This is the addressing of
  `DescriptiveComplexity.DigitLFPDef`.

The step is correct when the count of `C` is the value of the post-processing
on the instance expanded with the answers, whatever the linear order. An
oracle is thus a relation added to the vocabulary: no logic has new syntax,
and “computable in polynomial time from the answers” is definability in the
logic that defines FP. The post-processing is a definition and not a problem
of FP because what the answer relations mean depends on the order: the same
relations read along another order are the digits of other numbers, so no
order-invariant function of the expanded instance computes the count.

Every question is asked before the post-processing reads an answer: one step
is a polynomial-time reduction with *parallel* queries.

## Reducibility

`DescriptiveComplexity.TuringReducible C D`, notation `C ≤ᵀ D`, is a finite
chain of steps and of relativized ordered parsimonious reductions. Chains
concatenate, so the relation is transitive
(`DescriptiveComplexity.TuringReducible.trans`), and a chain of `r` steps is a
reduction with `r` rounds of queries, each round depending on the answers to
the rounds before it.

## The class

`DescriptiveComplexity.FPSharpP` is the class of the counting problems that
reduce in this sense to a problem of `#P`. Unlike `#P`, it is closed under the
reductions that define it
(`DescriptiveComplexity.CountingClass.fpSharpP_mem_of_turing`), so that
`DescriptiveComplexity.CountingClass.TuringHard` and
`DescriptiveComplexity.CountingClass.TuringComplete` are an honest notion of
completeness for it; and a problem is hard for it exactly when it is hard for
`#P` (`DescriptiveComplexity.CountingClass.turingHard_fpSharpP_iff`), which is
the “`#P`-hard under Turing reductions” of the literature.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### Parameters and answers as relations -/

/-- The relation symbols of `DescriptiveComplexity.paramLang`: one unary mark
for each parameter. -/
inductive ParamRel (k : ℕ) : ℕ → Type
  /-- The mark of the `i`-th parameter. -/
  | mark (i : Fin k) : ParamRel k 1

/-- The vocabulary of `k` parameters: `k` unary relations, each meant to hold
of exactly one element. -/
def paramLang (k : ℕ) : Language.{0, 0} :=
  ⟨fun _ => Empty, ParamRel k⟩

instance (k : ℕ) : (paramLang k).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The structure in which the `i`-th mark holds of `p i` and of nothing
else. -/
@[instance_reducible]
def paramStructure {A : Type} {k : ℕ} (p : Fin k → A) : (paramLang k).Structure A where
  funMap := fun f => nomatch f
  RelMap := fun R x =>
    match R, x with
    | .mark i, x => x 0 = p i

/-- The relation symbols of `DescriptiveComplexity.ansLang`: for each query
family and each group of digits, one relation of arity `k + m`. -/
inductive AnsRel (ι : Type) (c k m : ℕ) : ℕ → Type
  /-- The digits of the group `τ` of the answers to the queries of the family
  `i`. -/
  | ans (i : ι) (τ : Fin c) : AnsRel ι c k m (k + m)

/-- The vocabulary of the answers to query families indexed by `ι`, with `k`
parameters, read on `c` groups of digits addressed by `m`-tuples. -/
def ansLang (ι : Type) (c k m : ℕ) : Language.{0, 0} :=
  ⟨fun _ => Empty, AnsRel ι c k m⟩

instance (ι : Type) (c k m : ℕ) : (ansLang ι c k m).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The structure holding the binary digits of a family of numbers indexed by
`k`-tuples: `Ans_τ(p̄, b̄)` holds when the digit of weight `2 ^ r` of the
number at `p̄` is `1`, where `r` is the rank of `(τ, b̄)`, the groups coming
first and the `m`-tuples being ordered lexicographically. Digits of weight
`2 ^ (c * |A| ^ m)` and above are not represented. -/
@[instance_reducible]
noncomputable def ansStructure {ι : Type} {A : Type} [LinearOrder A] {k : ℕ} (c m : ℕ)
    (ans : ι → (Fin k → A) → ℕ) : (ansLang ι c k m).Structure A where
  funMap := fun f => nomatch f
  RelMap := fun R x =>
    match R, x with
    | .ans i τ, x =>
      (ans i fun j => x (Fin.castAdd m j)).testBit
        (orank (toLex (τ, toLex fun j : Fin m => x (Fin.natAdd k j)) :
          Fin c ×ₗ Lex (Fin m → A))) = true

variable {L L' : Language.{0, 0}}

/-- The answer of the oracle for `D` at the instance a query family defines
from the parameters `p`. -/
noncomputable def oracleAnswer [L'.IsRelational] (D : CountingProblem L') {k : ℕ} {Tag : Type}
    {dim : ℕ} (I : RelFOInterpretation ((L.sum Language.order).sum (paramLang k)) L' Tag dim)
    (A : Type) [L.Structure A] [LinearOrder A] (p : Fin k → A) : ℕ :=
  letI := paramStructure p
  D (I.MapRel A)

/-! ### One step -/

/-- One round of queries: polynomially many questions asked of the oracle for
`D`, at instances defined first-order from the input and a tuple of
parameters, and a definition in QFO(LFP) computing the count of `C` from the
input and the binary digits of the answers. -/
structure TuringStep [L.IsRelational] [L'.IsRelational] (C : CountingProblem L)
    (D : CountingProblem L') where
  /-- The query families. -/
  ι : Type
  /-- There are finitely many query families. -/
  [ιFinite : Finite ι]
  /-- The number of parameters of a query. -/
  k : ℕ
  /-- The number of groups of digits on which an answer is read. -/
  c : ℕ
  /-- The length of the tuples addressing the digits of a group. -/
  m : ℕ
  /-- The tags of each query family. -/
  Tag : ι → Type
  /-- Tags are finite, so that finite structures map to finite structures. -/
  [tagFinite : ∀ i, Finite (Tag i)]
  /-- The dimension of each query family. -/
  dim : ι → ℕ
  /-- The query families: relativized interpretations over the ordered
  expansion and the parameters. -/
  query : ∀ i, RelFOInterpretation ((L.sum Language.order).sum (paramLang k)) L' (Tag i) (dim i)
  /-- Every query is at a nonempty instance. -/
  dom_nonempty : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
    (i : ι) (p : Fin k → A),
    letI := paramStructure p
    ∃ (t : Tag i) (w : Fin (dim i) → A), ((query i).domFormula t).Realize w
  /-- The post-processing: a definition in QFO(LFP) over the vocabulary
  expanded with the answers. -/
  post : QLFPDef (L.sum (ansLang ι c k m))
  /-- The count of the source is the value of the post-processing on the
  instance expanded with the answers, whatever the linear order. -/
  correct : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
    letI := ansStructure c m fun i => oracleAnswer D (query i) A
    C A = post.value A

/-- Replacing the source of a step by a counting problem with the same values
on finite structures. -/
def TuringStep.congrSource [L.IsRelational] [L'.IsRelational] {C C' : CountingProblem L}
    {D : CountingProblem L'} (h : ∀ (A : Type) [L.Structure A] [Finite A], C A = C' A)
    (f : TuringStep C D) : TuringStep C' D :=
  letI := f.ιFinite
  letI := f.tagFinite
  { ι := f.ι
    k := f.k
    c := f.c
    m := f.m
    Tag := f.Tag
    dim := f.dim
    query := f.query
    dom_nonempty := f.dom_nonempty
    post := f.post
    correct := fun A _ _ _ _ => (h A).symm.trans (f.correct A) }

/-! ### Reducibility -/

/-- **Turing reducibility of counting problems**, `C ≤ᵀ D`: a finite chain of
rounds of queries (`DescriptiveComplexity.TuringStep`) and of relativized
ordered parsimonious reductions. -/
inductive TuringReducible : ∀ {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational],
    CountingProblem L → CountingProblem L' → Prop
  /-- The empty chain. -/
  | refl {L : Language.{0, 0}} [L.IsRelational] (C : CountingProblem L) :
      TuringReducible C C
  /-- A round of queries, then a chain. -/
  | step {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
      [L₃.IsRelational] {C : CountingProblem L₁} {D : CountingProblem L₂}
      {E : CountingProblem L₃} (f : TuringStep C D)
      (h : TuringReducible D E) : TuringReducible C E
  /-- A parsimonious step, then a chain. -/
  | parsimonious {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
      [L₃.IsRelational] {C : CountingProblem L₁} {D : CountingProblem L₂}
      {E : CountingProblem L₃} (f : C ≤ʳᵖ[≤] D)
      (h : TuringReducible D E) : TuringReducible C E

@[inherit_doc]
scoped notation:50 C:51 " ≤ᵀ " D:51 => TuringReducible C D

section Reducible

variable {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational] [L₃.IsRelational]
variable {C : CountingProblem L₁} {D : CountingProblem L₂} {E : CountingProblem L₃}

/-- A round of queries is a Turing reduction. -/
theorem TuringStep.turingReducible (f : TuringStep C D) : C ≤ᵀ D :=
  .step f (.refl D)

/-- A relativized parsimonious reduction is a Turing reduction. -/
theorem RelOrderedParsimoniousReduction.turingReducible (f : C ≤ʳᵖ[≤] D) : C ≤ᵀ D :=
  .parsimonious f (.refl D)

/-- An ordered parsimonious reduction is a Turing reduction. -/
theorem OrderedParsimoniousReduction.turingReducible (f : C ≤ᵖ[≤] D) : C ≤ᵀ D :=
  f.toRel.turingReducible

/-- A parsimonious reduction is a Turing reduction. -/
theorem ParsimoniousReduction.turingReducible (f : C ≤ᵖ D) : C ≤ᵀ D :=
  f.toOrdered.turingReducible

/-- **Turing reducibility is transitive**: chains concatenate. -/
theorem TuringReducible.trans (h₁ : C ≤ᵀ D) (h₂ : D ≤ᵀ E) : C ≤ᵀ E := by
  induction h₁ with
  | refl _ => exact h₂
  | step f _ ih => exact .step f (ih h₂)
  | parsimonious f _ ih => exact .parsimonious f (ih h₂)

/-- Replacing the source of a Turing reduction by a counting problem with the
same values on finite structures. -/
theorem TuringReducible.congrSource {C' : CountingProblem L₁}
    (h : ∀ (A : Type) [L₁.Structure A] [Finite A], C A = C' A) (g : C ≤ᵀ D) : C' ≤ᵀ D :=
  ((ParsimoniousReduction.refl C).toOrdered.toRel.congrSource h).turingReducible.trans g

end Reducible

/-! ### Hardness, completeness, and the class `FP^#P` -/

namespace CountingClass

variable (K : CountingClass) {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational]

/-- A counting problem is in the **Turing closure** of a class when it Turing
reduces to a problem of the class. -/
def TuringMem (C : CountingProblem L) : Prop :=
  ∃ (L'' : Language.{0, 0}) (_ : L''.IsRelational) (D : CountingProblem L''), D ∈ K ∧ C ≤ᵀ D

/-- A counting problem is **Turing hard** for a class when every problem of
the class Turing reduces to it. -/
def TuringHard (C : CountingProblem L) : Prop :=
  ∀ {L'' : Language.{0, 0}} [L''.IsRelational] (D : CountingProblem L''), D ∈ K → D ≤ᵀ C

/-- A counting problem is **Turing complete** for a class when it is in the
Turing closure of the class and Turing hard for it. -/
def TuringComplete (C : CountingProblem L) : Prop :=
  K.TuringMem C ∧ K.TuringHard C

variable {K}

/-- A problem of a class is in its Turing closure. -/
theorem TuringMem.of_mem {C : CountingProblem L} (h : C ∈ K) : K.TuringMem C :=
  ⟨L, inferInstance, C, h, .refl C⟩

/-- **The Turing closure is closed under Turing reductions.** -/
theorem TuringMem.of_turing {C : CountingProblem L} {D : CountingProblem L'} (f : C ≤ᵀ D)
    (h : K.TuringMem D) : K.TuringMem C := by
  obtain ⟨L'', _, E, hE, g⟩ := h
  exact ⟨L'', inferInstance, E, hE, f.trans g⟩

/-- Turing hardness travels forward along Turing reductions. -/
theorem TuringHard.of_turing {C : CountingProblem L} {D : CountingProblem L'} (f : C ≤ᵀ D)
    (h : K.TuringHard C) : K.TuringHard D :=
  fun E hE => (h E hE).trans f

/-- A parsimoniously hard problem is Turing hard. -/
theorem TuringHard.of_parsimoniousHard {C : CountingProblem L}
    (h : ∀ {L'' : Language.{0, 0}} [L''.IsRelational] (D : CountingProblem L''),
      D ∈ K → Nonempty (D ≤ʳᵖ[≤] C)) : K.TuringHard C :=
  fun D hD => (h D hD).some.turingReducible

/-- A problem Turing hard for a class is Turing hard for its Turing closure:
the two notions of hardness coincide. -/
theorem turingHard_iff_closure {C : CountingProblem L} :
    K.TuringHard C ↔
      ∀ {L'' : Language.{0, 0}} [L''.IsRelational] (D : CountingProblem L''),
        K.TuringMem D → D ≤ᵀ C := by
  refine ⟨fun h L'' _ D hD => ?_, fun h L'' _ D hD => h D (.of_mem hD)⟩
  obtain ⟨L₀, _, E, hE, g⟩ := hD
  exact g.trans (h E hE)

end CountingClass

/-- **The class `FP^#P`**: the counting problems computable in polynomial time
with an oracle for a problem of `#P`, i.e., the Turing closure of `#P`. It is
closed under Turing reductions
(`DescriptiveComplexity.CountingClass.fpSharpP_mem_of_turing`), hence under
parsimonious ones. -/
noncomputable def FPSharpP : CountingClass :=
  .ofMem (fun C => SharpP.TuringMem C)
    (fun f h => .of_turing f.turingReducible h)
    (fun h => ⟨.of_turing (.congrSource h (.refl _)),
      .of_turing (.congrSource (fun A _ _ => (h A).symm) (.refl _))⟩)

namespace CountingClass

variable {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational]

/-- Membership in `FP^#P`, unfolded. -/
theorem mem_fpSharpP_iff (C : CountingProblem L) : C ∈ FPSharpP ↔ SharpP.TuringMem C :=
  Iff.rfl

/-- `#P` is included in `FP^#P`. -/
theorem sharpP_subset_fpSharpP : SharpP ⊆ FPSharpP :=
  fun _ _ _ h => TuringMem.of_mem h

/-- **`FP^#P` is closed under Turing reductions.** -/
theorem fpSharpP_mem_of_turing {C : CountingProblem L} {D : CountingProblem L'} (f : C ≤ᵀ D)
    (h : D ∈ FPSharpP) : C ∈ FPSharpP :=
  TuringMem.of_turing f h

/-- **Hardness for `FP^#P` is hardness for `#P`**, under Turing reductions. -/
theorem turingHard_fpSharpP_iff (C : CountingProblem L) :
    FPSharpP.TuringHard C ↔ SharpP.TuringHard C :=
  turingHard_iff_closure.symm

/-- A problem parsimoniously hard for `#P` is Turing hard for `FP^#P`. -/
theorem turingHard_fpSharpP_of_parsimoniousHard {C : CountingProblem L}
    (h : SharpP.ParsimoniousHard C) : FPSharpP.TuringHard C :=
  (turingHard_fpSharpP_iff C).mpr (TuringHard.of_parsimoniousHard fun D hD => h D hD)

end CountingClass

end DescriptiveComplexity
