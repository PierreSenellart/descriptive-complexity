/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Datalog.Defs
public import DescriptiveComplexity.Problems.Cvp.Defs
import Mathlib.Tactic.FinCases

/-!
# A Datalog program evaluating circuits

`DescriptiveComplexity.cvpProgram` is the Datalog program over the vocabulary
of circuits with two unary relations, the *rails* `T` and `F` of the gates
evaluating to `1` and to `0`, and a nullary goal:

```
T(g) ← isTrue(g)                          F(g) ← isFalse(g)
T(g) ← isAnd(g), left(g,l), right(g,r), T(l), T(r)
F(g) ← isAnd(g), left(g,l), F(l)          F(g) ← isAnd(g), right(g,r), F(r)
T(g) ← isOr(g), left(g,l), T(l)           T(g) ← isOr(g), right(g,r), T(r)
F(g) ← isOr(g), left(g,l), right(g,r), F(l), F(r)
T(g) ← isNot(g), left(g,l), F(l)          F(g) ← isNot(g), left(g,l), T(l)
goal ← out(g), T(g)
```

Its rail rules are the constructors of `DescriptiveComplexity.GateVal`, the
dual-rail semantics of CVP, so its query *is* CVP
(`DescriptiveComplexity.datalogQuery_cvpProgram`). Computing both rails is
what lets a negation-free program evaluate negation gates.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace CvpDatalog

/-- The intensional relations: the two rails `some b`, unary, and the goal
`none`, nullary. -/
@[reducible] def railBlock : SOBlock where
  ι := Option Bool
  arity := fun o => match o with
    | some _ => 1
    | none => 0

/-- The rules use three variables: a gate and its two arguments. -/
abbrev nv : ℕ := 3

/-- The atom “variable `i` is in the rail `b`”. -/
def rail (b : Bool) (i : Fin nv) : SOAtom railBlock nv := ⟨some b, fun _ => i⟩

/-- The goal atom. -/
def goalAtom : SOAtom railBlock nv := ⟨none, fun j => j.elim0⟩

/-- A gate-kind atom on variable `i`. -/
def kind (R : Language.circuit.Relations 1) (i : Fin nv) : EDBAtom Language.circuit nv :=
  ⟨1, R, ![i]⟩

/-- A wire atom between variables `i` and `j`. -/
def wire (R : Language.circuit.Relations 2) (i j : Fin nv) : EDBAtom Language.circuit nv :=
  ⟨2, R, ![i, j]⟩

/-- The eleven rules: one per constructor of `DescriptiveComplexity.GateVal`,
the gate as variable `0` and its arguments as `1` and `2`, and the goal
rule. -/
def rules : List (DatalogRule Language.circuit railBlock nv) :=
  [ ⟨rail true 0, [kind circIsTrue 0], []⟩,
    ⟨rail false 0, [kind circIsFalse 0], []⟩,
    ⟨rail true 0, [kind circIsAnd 0, wire circLeft 0 1, wire circRight 0 2],
      [rail true 1, rail true 2]⟩,
    ⟨rail false 0, [kind circIsAnd 0, wire circLeft 0 1], [rail false 1]⟩,
    ⟨rail false 0, [kind circIsAnd 0, wire circRight 0 2], [rail false 2]⟩,
    ⟨rail true 0, [kind circIsOr 0, wire circLeft 0 1], [rail true 1]⟩,
    ⟨rail true 0, [kind circIsOr 0, wire circRight 0 2], [rail true 2]⟩,
    ⟨rail false 0, [kind circIsOr 0, wire circLeft 0 1, wire circRight 0 2],
      [rail false 1, rail false 2]⟩,
    ⟨rail true 0, [kind circIsNot 0, wire circLeft 0 1], [rail false 1]⟩,
    ⟨rail false 0, [kind circIsNot 0, wire circLeft 0 1], [rail true 1]⟩,
    ⟨goalAtom, [kind circOut 0], [rail true 0]⟩ ]

end CvpDatalog

open CvpDatalog in
/-- **The Datalog program evaluating circuits**, dual-rail. It is reducible so
that its block is seen through in the proofs below. -/
@[reducible] def cvpProgram : DatalogProgram Language.circuit where
  B := railBlock
  k := nv
  rules := rules
  goal := none

namespace CvpDatalog

variable {A : Type} [Language.circuit.Structure A]

@[simp] theorem relMap_kind (R : Language.circuit.Relations 1) (i : Fin nv) (v : Fin nv → A) :
    (RelMap (kind R i).rel fun j => v ((kind R i).args j)) ↔ RelMap R ![v i] := by
  have : (fun j => v ((kind R i).args j)) = ![v i] := by
    funext j
    fin_cases j
    rfl
  exact iff_of_eq (congrArg (RelMap R) this)

@[simp] theorem relMap_wire (R : Language.circuit.Relations 2) (i j : Fin nv) (v : Fin nv → A) :
    (RelMap (wire R i j).rel fun l => v ((wire R i j).args l)) ↔ RelMap R ![v i, v j] := by
  have : (fun l => v ((wire R i j).args l)) = ![v i, v j] := by
    funext l
    fin_cases l <;> rfl
  exact iff_of_eq (congrArg (RelMap R) this)

/-- What a derived fact means: a rail fact is a derivable value, the goal is
acceptance. -/
def Sem : (Σ i : railBlock.ι, Fin (railBlock.arity i) → A) → Prop
  | ⟨some b, x⟩ => GateVal b (x 0)
  | ⟨none, _⟩ => CircuitAccepts A

/-- **Everything the program derives is true of the circuit.** -/
theorem sem_of_derives {q : Σ i : cvpProgram.B.ι, Fin (cvpProgram.B.arity i) → A}
    (h : cvpProgram.Derives q) : Sem q := by
  induction h with
  | @rule r hr v he _ ih =>
    change r ∈ rules at hr
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        IsEmpty.forall_iff, implies_true, relMap_kind, relMap_wire] at he ih
      first
        | exact .constTrue he
        | exact .constFalse he
        | exact .andTrue he.1 he.2.1 he.2.2 ih.1 ih.2
        | exact .andFalseLeft he.1 he.2 ih
        | exact .andFalseRight he.1 he.2 ih
        | exact .orTrueLeft he.1 he.2 ih
        | exact .orTrueRight he.1 he.2 ih
        | exact .orFalse he.1 he.2.1 he.2.2 ih.1 ih.2
        | exact .notTrue he.1 he.2 ih
        | exact .notFalse he.1 he.2 ih
        | exact ⟨v 0, he, ih⟩

/-- Firing a rule, its conclusion stated up to definitional unfolding. -/
theorem fire {r : DatalogRule Language.circuit railBlock nv} (hr : r ∈ rules) (v : Fin nv → A)
    (he : ∀ a ∈ r.edb, RelMap a.rel fun j => v (a.args j))
    (hi : ∀ b ∈ r.idb, cvpProgram.Derives (A := A) ⟨b.idx, fun j => v (b.args j)⟩)
    {q : Σ i : cvpProgram.B.ι, Fin (cvpProgram.B.arity i) → A}
    (hq : q = ⟨r.head.idx, fun j => v (r.head.args j)⟩) : cvpProgram.Derives q :=
  hq ▸ .rule (P := cvpProgram) hr v he hi

/-- The program derives every derivable value. -/
theorem derives_of_gateVal {b : Bool} {g : A} (h : GateVal b g) :
    cvpProgram.Derives
      (⟨some b, fun _ => g⟩ : Σ i : cvpProgram.B.ι, Fin (cvpProgram.B.arity i) → A) := by
  induction h with
  | @constTrue g hg =>
    refine fire (r := ⟨rail true 0, [kind circIsTrue 0], []⟩) (by simp [rules]) ![g, g, g]
      ?_ (by simp) rfl
    simpa using hg
  | @constFalse g hg =>
    refine fire (r := ⟨rail false 0, [kind circIsFalse 0], []⟩) (by simp [rules]) ![g, g, g]
      ?_ (by simp) rfl
    simpa using hg
  | @andTrue g l r hg hl hr _ _ ihl ihr =>
    refine fire (r := ⟨rail true 0, [kind circIsAnd 0, wire circLeft 0 1, wire circRight 0 2],
        [rail true 1, rail true 2]⟩) (by simp [rules]) ![g, l, r] ?_ ?_ rfl
    · simpa using ⟨hg, hl, hr⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ihl, ihr⟩
  | @andFalseLeft g l hg hl _ ihl =>
    refine fire (r := ⟨rail false 0, [kind circIsAnd 0, wire circLeft 0 1], [rail false 1]⟩)
      (by simp [rules]) ![g, l, l] ?_ ?_ rfl
    · simpa using ⟨hg, hl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ihl
  | @andFalseRight g r hg hr _ ihr =>
    refine fire (r := ⟨rail false 0, [kind circIsAnd 0, wire circRight 0 2], [rail false 2]⟩)
      (by simp [rules]) ![g, r, r] ?_ ?_ rfl
    · simpa using ⟨hg, hr⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ihr
  | @orTrueLeft g l hg hl _ ihl =>
    refine fire (r := ⟨rail true 0, [kind circIsOr 0, wire circLeft 0 1], [rail true 1]⟩)
      (by simp [rules]) ![g, l, l] ?_ ?_ rfl
    · simpa using ⟨hg, hl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ihl
  | @orTrueRight g r hg hr _ ihr =>
    refine fire (r := ⟨rail true 0, [kind circIsOr 0, wire circRight 0 2], [rail true 2]⟩)
      (by simp [rules]) ![g, r, r] ?_ ?_ rfl
    · simpa using ⟨hg, hr⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ihr
  | @orFalse g l r hg hl hr _ _ ihl ihr =>
    refine fire (r := ⟨rail false 0, [kind circIsOr 0, wire circLeft 0 1, wire circRight 0 2],
        [rail false 1, rail false 2]⟩) (by simp [rules]) ![g, l, r] ?_ ?_ rfl
    · simpa using ⟨hg, hl, hr⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ihl, ihr⟩
  | @notTrue g i hg hi _ ihi =>
    refine fire (r := ⟨rail true 0, [kind circIsNot 0, wire circLeft 0 1], [rail false 1]⟩)
      (by simp [rules]) ![g, i, i] ?_ ?_ rfl
    · simpa using ⟨hg, hi⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ihi
  | @notFalse g i hg hi _ ihi =>
    refine fire (r := ⟨rail false 0, [kind circIsNot 0, wire circLeft 0 1], [rail true 1]⟩)
      (by simp [rules]) ![g, i, i] ?_ ?_ rfl
    · simpa using ⟨hg, hi⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ihi

/-- **The program accepts exactly the circuits evaluating to `1`.** -/
theorem accepts_iff : cvpProgram.Accepts A ↔ CircuitAccepts A := by
  constructor
  · rintro ⟨x, hx⟩
    exact sem_of_derives hx
  · rintro ⟨g, hout, hval⟩
    refine ⟨fun j => j.elim0, fire (r := ⟨goalAtom, [kind circOut 0], [rail true 0]⟩)
      (by simp [rules]) ![g, g, g] (by simpa using hout) ?_ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact derives_of_gateVal hval
    · refine Sigma.ext rfl (heq_of_eq (funext fun j => j.elim0))

end CvpDatalog

/-- **The query of the circuit program is CVP.** -/
theorem datalogQuery_cvpProgram : DatalogQuery cvpProgram = CVP :=
  DecisionProblem.ext fun _ _ => CvpDatalog.accepts_iff

end DescriptiveComplexity
