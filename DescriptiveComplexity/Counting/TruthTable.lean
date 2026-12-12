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
# Truth-table reductions between counting problems

A parsimonious, a subtractive or a one-call reduction asks its target a bounded
number of questions. The reductions of this file ask **polynomially many**, one
for each tuple of parameters, and combine the answers by a function of FP.
Every question is drawn from the instance before any answer is read, which is
what a polynomial-time *truth-table* reduction is
([Ladner, Lynch, and Selman 1975][ladner1975comparison]), as opposed to a
Turing reduction, whose queries may depend on earlier answers.

## One step

A `DescriptiveComplexity.TruthTableStep C D` consists of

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

`DescriptiveComplexity.TruthTableReducible C D`, notation `C ≤ᵗᵗ D`, is a
finite chain of steps and of relativized ordered parsimonious reductions.
Chains concatenate, so the relation is transitive
(`DescriptiveComplexity.TruthTableReducible.trans`). A chain is a composition
and not a sequence of rounds addressed to one oracle: the questions a step
asks are drawn from the instances the steps before it drew, hence from the
input alone, and no question depends on an answer.

## The closure of a class

`DescriptiveComplexity.CountingClass.truthTableClosure` is the class of the
counting problems that reduce in this sense to a problem of a given class.
Unlike `#P`, it is closed under the reductions that define it
(`DescriptiveComplexity.CountingClass.truthTableClosure_mem_of_truthTable`),
and a problem is hard, or complete, for it exactly when it is so for the class
(`DescriptiveComplexity.CountingClass.truthTableHard_truthTableClosure_iff`,
`DescriptiveComplexity.CountingClass.truthTableComplete_truthTableClosure_iff`).

A truth-table reduction of this library is a polynomial-time truth-table
reduction, hence a polynomial-time Turing reduction: a problem hard for `#P`
here is `#P`-hard under Turing reductions, as the literature states it. The
closure of `#P` corresponds to the functions computed in polynomial time from
parallel queries to `#P`. Classically these are the functions computed with
one query, the answers to several questions being packed in one number, a
fact the library does not prove; the closure is contained in the `FP^#P` of
machines and is not claimed to equal it, a machine asking queries that depend
on earlier answers.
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
structure TruthTableStep [L.IsRelational] [L'.IsRelational] (C : CountingProblem L)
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
def TruthTableStep.congrSource [L.IsRelational] [L'.IsRelational] {C C' : CountingProblem L}
    {D : CountingProblem L'} (h : ∀ (A : Type) [L.Structure A] [Finite A], C A = C' A)
    (f : TruthTableStep C D) : TruthTableStep C' D :=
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

/-- **Truth-table reducibility of counting problems**, `C ≤ᵗᵗ D`: a finite
chain of rounds of queries (`DescriptiveComplexity.TruthTableStep`) and of
relativized ordered parsimonious reductions. -/
inductive TruthTableReducible : ∀ {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational],
    CountingProblem L → CountingProblem L' → Prop
  /-- The empty chain. -/
  | refl {L : Language.{0, 0}} [L.IsRelational] (C : CountingProblem L) :
      TruthTableReducible C C
  /-- A round of queries, then a chain. -/
  | step {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
      [L₃.IsRelational] {C : CountingProblem L₁} {D : CountingProblem L₂}
      {E : CountingProblem L₃} (f : TruthTableStep C D)
      (h : TruthTableReducible D E) : TruthTableReducible C E
  /-- A parsimonious step, then a chain. -/
  | parsimonious {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
      [L₃.IsRelational] {C : CountingProblem L₁} {D : CountingProblem L₂}
      {E : CountingProblem L₃} (f : C ≤ʳᵖ[≤] D)
      (h : TruthTableReducible D E) : TruthTableReducible C E

@[inherit_doc]
scoped notation:50 C:51 " ≤ᵗᵗ " D:51 => TruthTableReducible C D

section Reducible

variable {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational] [L₃.IsRelational]
variable {C : CountingProblem L₁} {D : CountingProblem L₂} {E : CountingProblem L₃}

/-- A round of queries is a truth-table reduction. -/
theorem TruthTableStep.truthTableReducible (f : TruthTableStep C D) : C ≤ᵗᵗ D :=
  .step f (.refl D)

/-- A relativized parsimonious reduction is a truth-table reduction. -/
theorem RelOrderedParsimoniousReduction.truthTableReducible (f : C ≤ʳᵖ[≤] D) : C ≤ᵗᵗ D :=
  .parsimonious f (.refl D)

/-- An ordered parsimonious reduction is a truth-table reduction. -/
theorem OrderedParsimoniousReduction.truthTableReducible (f : C ≤ᵖ[≤] D) : C ≤ᵗᵗ D :=
  f.toRel.truthTableReducible

/-- A parsimonious reduction is a truth-table reduction. -/
theorem ParsimoniousReduction.truthTableReducible (f : C ≤ᵖ D) : C ≤ᵗᵗ D :=
  f.toOrdered.truthTableReducible

/-- **Truth-table reducibility is transitive**: chains concatenate. -/
theorem TruthTableReducible.trans (h₁ : C ≤ᵗᵗ D) (h₂ : D ≤ᵗᵗ E) : C ≤ᵗᵗ E := by
  induction h₁ with
  | refl _ => exact h₂
  | step f _ ih => exact .step f (ih h₂)
  | parsimonious f _ ih => exact .parsimonious f (ih h₂)

/-- Replacing the source of a truth-table reduction by a counting problem with the
same values on finite structures. -/
theorem TruthTableReducible.congrSource {C' : CountingProblem L₁}
    (h : ∀ (A : Type) [L₁.Structure A] [Finite A], C A = C' A) (g : C ≤ᵗᵗ D) : C' ≤ᵗᵗ D :=
  ((ParsimoniousReduction.refl C).toOrdered.toRel.congrSource h).truthTableReducible.trans g

end Reducible

/-! ### Hardness, completeness, and the closure of a class -/

namespace CountingClass

variable (K : CountingClass) {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational]

/-- A counting problem is in the **truth-table closure** of a class when it truth-table
reduces to a problem of the class. -/
def TruthTableMem (C : CountingProblem L) : Prop :=
  ∃ (L'' : Language.{0, 0}) (_ : L''.IsRelational) (D : CountingProblem L''), D ∈ K ∧ C ≤ᵗᵗ D

/-- A counting problem is **truth-table hard** for a class when every problem of
the class truth-table reduces to it. -/
def TruthTableHard (C : CountingProblem L) : Prop :=
  ∀ {L'' : Language.{0, 0}} [L''.IsRelational] (D : CountingProblem L''), D ∈ K → D ≤ᵗᵗ C

/-- A counting problem is **truth-table complete** for a class when it is in the
truth-table closure of the class and truth-table hard for it. -/
def TruthTableComplete (C : CountingProblem L) : Prop :=
  K.TruthTableMem C ∧ K.TruthTableHard C

variable {K}

/-- A problem of a class is in its truth-table closure. -/
theorem TruthTableMem.of_mem {C : CountingProblem L} (h : C ∈ K) : K.TruthTableMem C :=
  ⟨L, inferInstance, C, h, .refl C⟩

/-- **The truth-table closure is closed under truth-table reductions.** -/
theorem TruthTableMem.of_truthTable {C : CountingProblem L} {D : CountingProblem L'} (f : C ≤ᵗᵗ D)
    (h : K.TruthTableMem D) : K.TruthTableMem C := by
  obtain ⟨L'', _, E, hE, g⟩ := h
  exact ⟨L'', inferInstance, E, hE, f.trans g⟩

/-- Truth-table hardness travels forward along truth-table reductions. -/
theorem TruthTableHard.of_truthTable {C : CountingProblem L} {D : CountingProblem L'} (f : C ≤ᵗᵗ D)
    (h : K.TruthTableHard C) : K.TruthTableHard D :=
  fun E hE => (h E hE).trans f

/-- A parsimoniously hard problem is truth-table hard. -/
theorem TruthTableHard.of_parsimoniousHard {C : CountingProblem L}
    (h : ∀ {L'' : Language.{0, 0}} [L''.IsRelational] (D : CountingProblem L''),
      D ∈ K → Nonempty (D ≤ʳᵖ[≤] C)) : K.TruthTableHard C :=
  fun D hD => (h D hD).some.truthTableReducible

/-- A problem truth-table hard for a class is truth-table hard for its truth-table closure:
the two notions of hardness coincide. -/
theorem truthTableHard_iff_closure {C : CountingProblem L} :
    K.TruthTableHard C ↔
      ∀ {L'' : Language.{0, 0}} [L''.IsRelational] (D : CountingProblem L''),
        K.TruthTableMem D → D ≤ᵗᵗ C := by
  refine ⟨fun h L'' _ D hD => ?_, fun h L'' _ D hD => h D (.of_mem hD)⟩
  obtain ⟨L₀, _, E, hE, g⟩ := hD
  exact g.trans (h E hE)

end CountingClass

namespace CountingClass

variable {L L' : Language.{0, 0}} [L.IsRelational] [L'.IsRelational]

/-- **The truth-table closure of a class**, as a class: the counting problems
that truth-table reduce to a problem of the class. It is closed under
truth-table reductions
(`DescriptiveComplexity.CountingClass.truthTableClosure_mem_of_truthTable`),
hence under parsimonious ones.

For `#P` it corresponds to the functions computed in polynomial time from
parallel queries to a problem of `#P`; classically that is one query, which
is not proved here. It is contained in the `FP^#P` of machines and does not
bear that name: a machine asks queries that may depend on earlier answers, and
the equality of the two classes is not claimed. -/
noncomputable def truthTableClosure (K : CountingClass) : CountingClass :=
  .ofMem (fun C => K.TruthTableMem C)
    (fun f h => .of_truthTable f.truthTableReducible h)
    (fun h => ⟨.of_truthTable (.congrSource h (.refl _)),
      .of_truthTable (.congrSource (fun A _ _ => (h A).symm) (.refl _))⟩)

variable {K : CountingClass}

/-- Membership in the truth-table closure, unfolded. -/
theorem mem_truthTableClosure_iff (C : CountingProblem L) :
    C ∈ K.truthTableClosure ↔ K.TruthTableMem C :=
  Iff.rfl

/-- A class is included in its truth-table closure. -/
theorem subset_truthTableClosure : K ⊆ K.truthTableClosure :=
  fun _ _ _ h => TruthTableMem.of_mem h

/-- **The truth-table closure is closed under truth-table reductions.** -/
theorem truthTableClosure_mem_of_truthTable {C : CountingProblem L} {D : CountingProblem L'}
    (f : C ≤ᵗᵗ D) (h : D ∈ K.truthTableClosure) : C ∈ K.truthTableClosure :=
  TruthTableMem.of_truthTable f h

/-- **Hardness for the truth-table closure is hardness for the class**, under
truth-table reductions. -/
theorem truthTableHard_truthTableClosure_iff (C : CountingProblem L) :
    K.truthTableClosure.TruthTableHard C ↔ K.TruthTableHard C :=
  truthTableHard_iff_closure.symm

/-- **Completeness for the truth-table closure is completeness for the class**,
under truth-table reductions. -/
theorem truthTableComplete_truthTableClosure_iff (C : CountingProblem L) :
    K.truthTableClosure.TruthTableComplete C ↔ K.TruthTableComplete C :=
  ⟨fun h => ⟨by
      obtain ⟨L₀, _, E, hE, g⟩ := h.1
      exact .of_truthTable g hE, (truthTableHard_truthTableClosure_iff C).mp h.2⟩,
    fun h => ⟨.of_mem h.1, (truthTableHard_truthTableClosure_iff C).mpr h.2⟩⟩

/-- A problem parsimoniously hard for `#P` is truth-table hard for it. -/
theorem truthTableHard_sharpP_of_parsimoniousHard {C : CountingProblem L}
    (h : SharpP.ParsimoniousHard C) : SharpP.TruthTableHard C :=
  TruthTableHard.of_parsimoniousHard fun D hD => h D hD

end CountingClass

end DescriptiveComplexity
