/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Machine
import Mathlib.Tactic.FinCases

/-!
# The min-uniqueness machine as a table of constraints

The machine of `DescriptiveComplexity.MinUnique.MStep` is a relation between
records. A first-order formula sees neither records nor numbers: it sees a
control state and registers, and it can say of two registers that they are
equal, that one is the successor of the other, that a vertex is marked, that
two vertices are joined by an edge. This file writes the machine in that form.

A state becomes a control state – the phase and the three flags,
`DescriptiveComplexity.MinUnique.Ctl` – together with four vertex registers
and eleven number registers. Every rule is a list of *atomic constraints*
(`DescriptiveComplexity.MinUnique.TAtom`) on the registers before and after
the step, and the table `DescriptiveComplexity.MinUnique.rules` gives, for
each control state, the control states that may follow and the constraints
each asks for.

The constraints are still typed – a vertex register holds a vertex and a
number register a natural number – so that the comparison with the machine,
`DescriptiveComplexity.MinUnique.TStep.mstep` and
`DescriptiveComplexity.MinUnique.MStep.tstep`, is one rule at a time and
involves no encoding. Turning the constraints into formulas is a separate
matter.

A rule lists the registers it changes; the others are kept by
`DescriptiveComplexity.MinUnique.keep`. The two-digit increment of a sum has
two cases, with and without a carry, and the certification step has twelve,
according to what the certified vertex says about the outer vertex and about
the targets: each case is an entry of its own, which is how a choice the
machine makes by looking at its registers becomes a choice of constraints.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

/-! ### Registers and states -/

/-- The vertex register of the source. -/
abbrev vS : Fin 4 := 0
/-- The vertex register of the outer loop. -/
abbrev vV : Fin 4 := 1
/-- The vertex register of the scan. -/
abbrev vX : Fin 4 := 2
/-- The vertex register of the certifying walk. -/
abbrev vW : Fin 4 := 3

/-- The number register of the stage. -/
abbrev nK : Fin 11 := 0
/-- The number register of the size of the ball. -/
abbrev nC : Fin 11 := 1
/-- The number register of the sum of the ball, high part. -/
abbrev nSh : Fin 11 := 2
/-- The number register of the sum of the ball, low part. -/
abbrev nSl : Fin 11 := 3
/-- The number register of the size of the next ball. -/
abbrev nC2 : Fin 11 := 4
/-- The number register of the sum of the next ball, high part. -/
abbrev nTh : Fin 11 := 5
/-- The number register of the sum of the next ball, low part. -/
abbrev nTl : Fin 11 := 6
/-- The number register of the count of the scan. -/
abbrev nCnt : Fin 11 := 7
/-- The number register of the sum of the scan, high part. -/
abbrev nRh : Fin 11 := 8
/-- The number register of the sum of the scan, low part. -/
abbrev nRl : Fin 11 := 9
/-- The number register of the countdown. -/
abbrev nJ : Fin 11 := 10

instance : Fintype Phase :=
  ⟨{.pick, .inner, .walk, .certDone, .adv, .check, .addK, .nextV, .stageEnd, .accept},
    by intro x; cases x <;> simp⟩

/-- A control state: the phase and the three flags. -/
abbrev Ctl : Type := Phase × Bool × Fin 3 × Bool

/-- The registers: four vertices and eleven numbers. -/
abbrev TR (V : Type) : Type := (Fin 4 → V) × (Fin 11 → ℕ)

/-- A state, as a control state and registers. -/
abbrev TS (V : Type) : Type := Ctl × TR V

variable {V : Type}

/-- The state a control state and registers describe. -/
def ofTS (t : TS V) : MS V :=
  ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, t.2.1 vS, t.2.1 vV, t.2.1 vX, t.2.1 vW, t.2.2 nK,
    t.2.2 nC, t.2.2 nSh, t.2.2 nSl, t.2.2 nC2, t.2.2 nTh, t.2.2 nTl, t.2.2 nCnt, t.2.2 nRh,
    t.2.2 nRl, t.2.2 nJ⟩

/-- The vertex registers of a state. -/
def MS.vreg (m : MS V) (i : Fin 4) : V :=
  match i with
  | 0 => m.s
  | 1 => m.v
  | 2 => m.x
  | 3 => m.w

/-- The number registers of a state. -/
def MS.nreg (m : MS V) (i : Fin 11) : ℕ :=
  match i with
  | 0 => m.k
  | 1 => m.c
  | 2 => m.sh
  | 3 => m.sl
  | 4 => m.c2
  | 5 => m.th
  | 6 => m.tl
  | 7 => m.cnt
  | 8 => m.rh
  | 9 => m.rl
  | 10 => m.j

/-- The control state and the registers of a state. -/
def toTS (m : MS V) : TS V := ((m.phase, m.fv, m.nin, m.ft), m.vreg, m.nreg)

theorem ofTS_toTS (m : MS V) : ofTS (toTS m) = m := rfl

theorem toTS_ofTS (t : TS V) : toTS (ofTS t) = t := by
  obtain ⟨c, u, n⟩ := t
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
    fin_cases i <;> rfl

theorem ofTS_injective : Function.Injective (ofTS (V := V)) :=
  Function.LeftInverse.injective toTS_ofTS

/-! ### Atomic constraints -/

/-- An atomic constraint on the registers before a step (`false`) and after it
(`true`). -/
inductive TAtom
  /-- Two vertex registers hold the same vertex. -/
  | veq (a b : Bool × Fin 4)
  /-- Two vertex registers hold different vertices. -/
  | vne (a b : Bool × Fin 4)
  /-- The second vertex is the immediate successor of the first. -/
  | vsucc (a b : Bool × Fin 4)
  /-- There is an edge from the first vertex to the second. -/
  | edge (a b : Bool × Fin 4)
  /-- There is no edge from the first vertex to the second. -/
  | nedge (a b : Bool × Fin 4)
  /-- The vertex is a marked source. -/
  | src (a : Bool × Fin 4)
  /-- The vertex is not a marked source. -/
  | nsrc (a : Bool × Fin 4)
  /-- The vertex is a marked target. -/
  | tgt (a : Bool × Fin 4)
  /-- The vertex is not a marked target. -/
  | ntgt (a : Bool × Fin 4)
  /-- The vertex is the least one. -/
  | vbot (a : Bool × Fin 4)
  /-- The vertex is the greatest one. -/
  | vtop (a : Bool × Fin 4)
  /-- Two number registers hold the same number. -/
  | neq (a b : Bool × Fin 11)
  /-- Two number registers hold different numbers. -/
  | nne (a b : Bool × Fin 11)
  /-- The second number is the first plus one. -/
  | nsucc (a b : Bool × Fin 11)
  /-- The number is zero. -/
  | nzero (a : Bool × Fin 11)
  /-- The number is not zero. -/
  | nnz (a : Bool × Fin 11)
  /-- The number is the number of vertices. -/
  | ntop (a : Bool × Fin 11)

section Semantics

variable [LinearOrder V] (E : V → V → Prop) (S T : V → Prop)

/-- The vertex a slot reads. -/
def vslot (r r' : TR V) : Bool × Fin 4 → V
  | (false, i) => r.1 i
  | (true, i) => r'.1 i

/-- The number a slot reads. -/
def nslot (r r' : TR V) : Bool × Fin 11 → ℕ
  | (false, i) => r.2 i
  | (true, i) => r'.2 i

/-- What an atomic constraint asserts. -/
def TAtom.Holds (r r' : TR V) : TAtom → Prop
  | .veq a b => vslot r r' a = vslot r r' b
  | .vne a b => vslot r r' a ≠ vslot r r' b
  | .vsucc a b => vslot r r' a ⋖ vslot r r' b
  | .edge a b => E (vslot r r' a) (vslot r r' b)
  | .nedge a b => ¬E (vslot r r' a) (vslot r r' b)
  | .src a => S (vslot r r' a)
  | .nsrc a => ¬S (vslot r r' a)
  | .tgt a => T (vslot r r' a)
  | .ntgt a => ¬T (vslot r r' a)
  | .vbot a => ∀ z, vslot r r' a ≤ z
  | .vtop a => ∀ z, z ≤ vslot r r' a
  | .neq a b => nslot r r' a = nslot r r' b
  | .nne a b => nslot r r' a ≠ nslot r r' b
  | .nsucc a b => nslot r r' b = nslot r r' a + 1
  | .nzero a => nslot r r' a = 0
  | .nnz a => nslot r r' a ≠ 0
  | .ntop a => nslot r r' a = Nat.card V

/-- All the constraints of a list hold. -/
def TSat (r r' : TR V) (l : List TAtom) : Prop := ∀ a ∈ l, a.Holds E S T r r'

variable {E S T} {r r' : TR V}

theorem tsat_cons {a : TAtom} {l : List TAtom} :
    TSat E S T r r' (a :: l) ↔ a.Holds E S T r r' ∧ TSat E S T r r' l :=
  List.forall_mem_cons

theorem tsat_nil : TSat E S T r r' [] ↔ True :=
  ⟨fun _ => trivial, fun _ _ ha => absurd ha List.not_mem_nil⟩

theorem tsat_append {l l' : List TAtom} :
    TSat E S T r r' (l ++ l') ↔ TSat E S T r r' l ∧ TSat E S T r r' l' :=
  List.forall_mem_append

end Semantics

/-! ### Keeping registers -/

/-- The constraints keeping every register but the listed ones. -/
def keep (cv : List (Fin 4)) (cn : List (Fin 11)) : List TAtom :=
  ((List.finRange 4).filter fun i => decide (i ∉ cv)).map (fun i => .veq (true, i) (false, i)) ++
    ((List.finRange 11).filter fun i => decide (i ∉ cn)).map
      (fun i => .neq (true, i) (false, i))

theorem tsat_keep [LinearOrder V] {E : V → V → Prop} {S T : V → Prop} {r r' : TR V}
    {cv : List (Fin 4)} {cn : List (Fin 11)} :
    TSat E S T r r' (keep cv cn) ↔
      (∀ i, i ∉ cv → r'.1 i = r.1 i) ∧ ∀ i, i ∉ cn → r'.2 i = r.2 i := by
  rw [keep, tsat_append]
  refine and_congr ⟨fun h i hi => ?_, fun h a ha => ?_⟩ ⟨fun h i hi => ?_, fun h a ha => ?_⟩
  · exact h _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩,
      rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact h i (by simpa using (List.mem_filter.mp hi).2)
  · exact h _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simpa using hi⟩,
      rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact h i (by simpa using (List.mem_filter.mp hi).2)

/-! ### The two-digit increment -/

/-- The two cases of the increment of a two-digit number: without a carry
(`true`) and with one (`false`). -/
def SIncB (b : Bool) (N h l h' l' : ℕ) : Prop :=
  match b with
  | true => h' = h ∧ l' = l + 1
  | false => l = N ∧ l' = 0 ∧ h' = h + 1

theorem SIncB.sInc {b : Bool} {N h l h' l' : ℕ} (hb : SIncB b N h l h' l') (hh : h' ≤ N)
    (hl : l' ≤ N) : SInc N h l h' l' := by
  cases b
  · exact Or.inr ⟨hb.1, hb.2.1, hb.2.2, hh⟩
  · exact Or.inl ⟨hb.1, hb.2, hl⟩

theorem SInc.exists_sIncB {N h l h' l' : ℕ} (hi : SInc N h l h' l') :
    ∃ b, SIncB b N h l h' l' := by
  rcases hi with ⟨h1, h2, -⟩ | ⟨h1, h2, h3, -⟩
  · exact ⟨true, h1, h2⟩
  · exact ⟨false, h1, h2, h3⟩

/-- The constraints of one case of the increment of the two-digit number held
by the registers `h` and `l`. -/
def sincA (h l : Fin 11) : Bool → List TAtom
  | true => [.neq (true, h) (false, h), .nsucc (false, l) (true, l)]
  | false => [.ntop (false, l), .nzero (true, l), .nsucc (false, h) (true, h)]

theorem tsat_sincA [LinearOrder V] {E : V → V → Prop} {S T : V → Prop} {r r' : TR V}
    {h l : Fin 11} {b : Bool} :
    TSat E S T r r' (sincA h l b) ↔ SIncB b (Nat.card V) (r.2 h) (r.2 l) (r'.2 h) (r'.2 l) := by
  cases b <;>
    simp only [sincA, TSat, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true, TAtom.Holds, nslot, SIncB]

/-! ### The rules -/

section Rules

/-- The candidate source is not marked. -/
def aPickSkip : List TAtom :=
  .nsrc (false, vS) :: .vsucc (false, vS) (true, vS) :: keep [vS] []

/-- The candidate source is marked. -/
def aPickStart : List TAtom :=
  .src (false, vS) :: .vbot (true, vV) :: .veq (true, vX) (true, vV) :: .nzero (true, nK) ::
    .nsucc (true, nK) (true, nC) :: .nzero (true, nSh) :: .nzero (true, nSl) ::
    .nsucc (true, nK) (true, nC2) :: .nzero (true, nTh) :: .nzero (true, nTl) ::
    .nzero (true, nCnt) :: .nzero (true, nRh) :: .nzero (true, nRl) ::
    keep [vV, vX] [nK, nC, nSh, nSl, nC2, nTh, nTl, nCnt, nRh, nRl]

/-- The scan skips a vertex. -/
def aSkip : List TAtom := keep [] []

/-- The scan sets out to certify a vertex. -/
def aEnter : List TAtom :=
  .veq (true, vW) (false, vX) :: .neq (true, nJ) (false, nK) :: keep [vW] [nJ]

/-- One edge backwards along the certifying path. -/
def aBack (b : Bool) : List TAtom :=
  .edge (true, vW) (false, vW) :: .nsucc (true, nJ) (false, nJ) ::
    (sincA nRh nRl b ++ keep [vW] [nJ, nRh, nRl])

/-- The certifying path has reached the source. -/
def aArrive : List TAtom := .veq (false, vW) (false, vS) :: keep [] []

/-- What the countdown and the edge to the outer vertex say, in the three
cases of the certification step. -/
def jAtoms : Option Bool → List TAtom
  | none => [.nnz (false, nJ)]
  | some true => [.nzero (false, nJ), .edge (false, vX) (false, vV)]
  | some false => [.nzero (false, nJ), .nedge (false, vX) (false, vV)]

/-- A vertex is certified: one entry per answer to the three questions the
step asks. -/
def aCert (bx : Bool) (jn : Option Bool) (bt : Bool) : List TAtom :=
  .nsucc (false, nCnt) (true, nCnt) ::
    (if bx then .veq (false, vX) (false, vV) else .vne (false, vX) (false, vV)) ::
    (if bt then .tgt (false, vX) else .ntgt (false, vX)) :: (jAtoms jn ++ keep [] [nCnt])

/-- The scan moves to the next vertex. -/
def aAdvNext : List TAtom := .vsucc (false, vX) (true, vX) :: keep [vX] []

/-- The scan has seen the last vertex. -/
def aAdvLast : List TAtom := .vtop (false, vX) :: keep [] []

/-- The scan checks out and the outer vertex is not new. -/
def aCheckOld : List TAtom :=
  .neq (false, nCnt) (false, nC) :: .neq (false, nRh) (false, nSh) ::
    .neq (false, nRl) (false, nSl) :: keep [] []

/-- The scan checks out and the outer vertex is new. -/
def aCheckNew : List TAtom :=
  .neq (false, nCnt) (false, nC) :: .neq (false, nRh) (false, nSh) ::
    .neq (false, nRl) (false, nSl) :: .neq (true, nJ) (false, nK) :: keep [] [nJ]

/-- The scan checks out and the outer vertex has two shortest paths. -/
def aCheckRej : List TAtom :=
  .neq (false, nCnt) (false, nC) :: .neq (false, nRh) (false, nSh) ::
    .neq (false, nRl) (false, nSl) :: .vsucc (false, vS) (true, vS) :: keep [vS] []

/-- One unit added to the next sum. -/
def aAddLoop (b : Bool) : List TAtom :=
  .nsucc (true, nJ) (false, nJ) :: (sincA nTh nTl b ++ keep [] [nJ, nTh, nTl])

/-- The last unit added to the next sum. -/
def aAddEnd (b : Bool) : List TAtom :=
  .nzero (false, nJ) :: .nsucc (false, nC2) (true, nC2) ::
    (sincA nTh nTl b ++ keep [] [nTh, nTl, nC2])

/-- The outer loop moves to the next vertex. -/
def aNextV : List TAtom :=
  .vsucc (false, vV) (true, vV) :: .vbot (true, vX) :: .nzero (true, nCnt) ::
    .nzero (true, nRh) :: .nzero (true, nRl) :: keep [vV, vX] [nCnt, nRh, nRl]

/-- The outer loop has seen the last vertex. -/
def aLastV : List TAtom := .vtop (false, vV) :: keep [] []

/-- The stage added a vertex. -/
def aNextStage : List TAtom :=
  .nne (false, nC2) (false, nC) :: .vbot (true, vV) :: .veq (true, vX) (true, vV) ::
    .nsucc (false, nK) (true, nK) :: .neq (true, nC) (false, nC2) ::
    .neq (true, nSh) (false, nTh) :: .neq (true, nSl) (false, nTl) :: .nzero (true, nCnt) ::
    .nzero (true, nRh) :: .nzero (true, nRl) ::
    keep [vV, vX] [nK, nC, nSh, nSl, nCnt, nRh, nRl]

/-- The stage added nothing and a target was met. -/
def aAcc : List TAtom := .neq (false, nC2) (false, nC) :: keep [] []

/-- The stage added nothing and no target was met. -/
def aStageRej : List TAtom :=
  .neq (false, nC2) (false, nC) :: .vsucc (false, vS) (true, vS) :: keep [vS] []

/-- The answers to the three questions of the certification step. -/
def triples : List (Bool × Option Bool × Bool) :=
  [true, false].flatMap fun bx =>
    [none, some true, some false].flatMap fun jn => [true, false].map fun bt => (bx, jn, bt)

/-- The initial state: the least vertex in every vertex register, and zero in
every number register. -/
def aSrc : List TAtom :=
  [.vbot (false, vS), .veq (false, vV) (false, vS), .veq (false, vX) (false, vS),
    .veq (false, vW) (false, vS), .nzero (false, nK), .nzero (false, nC), .nzero (false, nSh),
    .nzero (false, nSl), .nzero (false, nC2), .nzero (false, nTh), .nzero (false, nTl),
    .nzero (false, nCnt), .nzero (false, nRh), .nzero (false, nRl), .nzero (false, nJ)]

theorem mem_triples : ∀ t : Bool × Option Bool × Bool, t ∈ triples := by decide

/-- **The table**: the control states that may follow a control state, each
with the constraints it asks of the registers. -/
def rules : Ctl → List (Ctl × List TAtom)
  | (.pick, fv, nin, ft) =>
      [((.pick, fv, nin, ft), aPickSkip), ((.inner, false, 0, false), aPickStart)]
  | (.inner, f) => [((.adv, f), aSkip), ((.walk, f), aEnter)]
  | (.walk, f) =>
      [((.walk, f), aBack true), ((.walk, f), aBack false), ((.certDone, f), aArrive)]
  | (.certDone, fv, nin, ft) =>
      triples.map fun t =>
        ((.adv, fv || t.1, (if t.2.1 = some true then bump nin else nin), ft || t.2.2),
          aCert t.1 t.2.1 t.2.2)
  | (.adv, f) => [((.inner, f), aAdvNext), ((.check, f), aAdvLast)]
  | (.check, fv, nin, ft) =>
      if fv = true ∨ nin = 0 then [((.nextV, fv, nin, ft), aCheckOld)]
      else if nin = 1 then [((.addK, fv, nin, ft), aCheckNew)]
      else [((.pick, fv, nin, ft), aCheckRej)]
  | (.addK, f) =>
      [((.addK, f), aAddLoop true), ((.addK, f), aAddLoop false), ((.nextV, f), aAddEnd true),
        ((.nextV, f), aAddEnd false)]
  | (.nextV, f) => [((.inner, false, 0, false), aNextV), ((.stageEnd, f), aLastV)]
  | (.stageEnd, fv, nin, ft) =>
      ((.inner, false, 0, false), aNextStage) ::
        (if ft = true then [((.accept, fv, nin, ft), aAcc)]
        else [((.pick, fv, nin, ft), aStageRej)])
  | (.accept, _) => []

end Rules

/-! ### What each rule says -/

section Sat

variable [LinearOrder V] {E : V → V → Prop} {S T : V → Prop} {u u' : Fin 4 → V}
  {n n' : Fin 11 → ℕ}

theorem tsat_aPickSkip :
    TSat E S T (u, n) (u', n') aPickSkip ↔
      ¬S (u vS) ∧ u vS ⋖ u' vS ∧ (∀ i, i ∉ [vS] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aPickSkip, tsat_cons, tsat_keep, TAtom.Holds, vslot]

theorem tsat_aPickStart :
    TSat E S T (u, n) (u', n') aPickStart ↔
      S (u vS) ∧ (∀ z, u' vV ≤ z) ∧ u' vX = u' vV ∧ n' nK = 0 ∧ n' nC = n' nK + 1 ∧
        n' nSh = 0 ∧ n' nSl = 0 ∧ n' nC2 = n' nK + 1 ∧ n' nTh = 0 ∧ n' nTl = 0 ∧ n' nCnt = 0 ∧
        n' nRh = 0 ∧ n' nRl = 0 ∧ (∀ i, i ∉ [vV, vX] → u' i = u i) ∧
        ∀ i, i ∉ [nK, nC, nSh, nSl, nC2, nTh, nTl, nCnt, nRh, nRl] → n' i = n i := by
  simp only [aPickStart, tsat_cons, tsat_keep, TAtom.Holds, vslot, nslot]

theorem tsat_aSkip :
    TSat E S T (u, n) (u', n') aSkip ↔
      (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aSkip, tsat_keep]

theorem tsat_aEnter :
    TSat E S T (u, n) (u', n') aEnter ↔
      u' vW = u vX ∧ n' nJ = n nK ∧ (∀ i, i ∉ [vW] → u' i = u i) ∧
        ∀ i, i ∉ [nJ] → n' i = n i := by
  simp only [aEnter, tsat_cons, tsat_keep, TAtom.Holds, vslot, nslot]

theorem tsat_aBack {b : Bool} :
    TSat E S T (u, n) (u', n') (aBack b) ↔
      E (u' vW) (u vW) ∧ n nJ = n' nJ + 1 ∧
        SIncB b (Nat.card V) (n nRh) (n nRl) (n' nRh) (n' nRl) ∧
        (∀ i, i ∉ [vW] → u' i = u i) ∧ ∀ i, i ∉ [nJ, nRh, nRl] → n' i = n i := by
  simp only [aBack, tsat_cons, tsat_append, tsat_sincA, tsat_keep, TAtom.Holds, vslot, nslot]

theorem tsat_aArrive :
    TSat E S T (u, n) (u', n') aArrive ↔
      u vW = u vS ∧ (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aArrive, tsat_cons, tsat_keep, TAtom.Holds, vslot]

/-- What the three cases of the certification step say about the countdown
and the edge to the outer vertex. -/
def JCond (E : V → V → Prop) (u : Fin 4 → V) (n : Fin 11 → ℕ) : Option Bool → Prop
  | none => n nJ ≠ 0
  | some true => n nJ = 0 ∧ E (u vX) (u vV)
  | some false => n nJ = 0 ∧ ¬E (u vX) (u vV)

omit [LinearOrder V] in
theorem JCond.iff {jn : Option Bool} (h : JCond E u n jn) :
    jn = some true ↔ n nJ = 0 ∧ E (u vX) (u vV) := by
  rcases jn with _ | b
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.1 h⟩
  · cases b
    · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.2 h.2⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩

theorem tsat_aCert {bx bt : Bool} {jn : Option Bool} :
    TSat E S T (u, n) (u', n') (aCert bx jn bt) ↔
      n' nCnt = n nCnt + 1 ∧ (bx = true ↔ u vX = u vV) ∧ (bt = true ↔ T (u vX)) ∧
        JCond E u n jn ∧ (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [nCnt] → n' i = n i := by
  cases bx <;> cases bt <;> rcases jn with _ | b <;> try cases b
  all_goals
    simp [aCert, jAtoms, JCond, tsat_cons, tsat_keep, TAtom.Holds, vslot, nslot, and_assoc]

theorem tsat_aAdvNext :
    TSat E S T (u, n) (u', n') aAdvNext ↔
      u vX ⋖ u' vX ∧ (∀ i, i ∉ [vX] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aAdvNext, tsat_cons, tsat_keep, TAtom.Holds, vslot]

theorem tsat_aAdvLast :
    TSat E S T (u, n) (u', n') aAdvLast ↔
      (∀ z, z ≤ u vX) ∧ (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aAdvLast, tsat_cons, tsat_keep, TAtom.Holds, vslot]

theorem tsat_aCheckOld :
    TSat E S T (u, n) (u', n') aCheckOld ↔
      n nCnt = n nC ∧ n nRh = n nSh ∧ n nRl = n nSl ∧ (∀ i, i ∉ [] → u' i = u i) ∧
        ∀ i, i ∉ [] → n' i = n i := by
  simp only [aCheckOld, tsat_cons, tsat_keep, TAtom.Holds, nslot]

theorem tsat_aCheckNew :
    TSat E S T (u, n) (u', n') aCheckNew ↔
      n nCnt = n nC ∧ n nRh = n nSh ∧ n nRl = n nSl ∧ n' nJ = n nK ∧
        (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [nJ] → n' i = n i := by
  simp only [aCheckNew, tsat_cons, tsat_keep, TAtom.Holds, nslot]

theorem tsat_aCheckRej :
    TSat E S T (u, n) (u', n') aCheckRej ↔
      n nCnt = n nC ∧ n nRh = n nSh ∧ n nRl = n nSl ∧ u vS ⋖ u' vS ∧
        (∀ i, i ∉ [vS] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aCheckRej, tsat_cons, tsat_keep, TAtom.Holds, vslot, nslot]

theorem tsat_aAddLoop {b : Bool} :
    TSat E S T (u, n) (u', n') (aAddLoop b) ↔
      n nJ = n' nJ + 1 ∧ SIncB b (Nat.card V) (n nTh) (n nTl) (n' nTh) (n' nTl) ∧
        (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [nJ, nTh, nTl] → n' i = n i := by
  simp only [aAddLoop, tsat_cons, tsat_append, tsat_sincA, tsat_keep, TAtom.Holds, nslot]

theorem tsat_aAddEnd {b : Bool} :
    TSat E S T (u, n) (u', n') (aAddEnd b) ↔
      n nJ = 0 ∧ n' nC2 = n nC2 + 1 ∧
        SIncB b (Nat.card V) (n nTh) (n nTl) (n' nTh) (n' nTl) ∧
        (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [nTh, nTl, nC2] → n' i = n i := by
  simp only [aAddEnd, tsat_cons, tsat_append, tsat_sincA, tsat_keep, TAtom.Holds, nslot]

theorem tsat_aNextV :
    TSat E S T (u, n) (u', n') aNextV ↔
      u vV ⋖ u' vV ∧ (∀ z, u' vX ≤ z) ∧ n' nCnt = 0 ∧ n' nRh = 0 ∧ n' nRl = 0 ∧
        (∀ i, i ∉ [vV, vX] → u' i = u i) ∧ ∀ i, i ∉ [nCnt, nRh, nRl] → n' i = n i := by
  simp only [aNextV, tsat_cons, tsat_keep, TAtom.Holds, vslot, nslot]

theorem tsat_aLastV :
    TSat E S T (u, n) (u', n') aLastV ↔
      (∀ z, z ≤ u vV) ∧ (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aLastV, tsat_cons, tsat_keep, TAtom.Holds, vslot]

theorem tsat_aNextStage :
    TSat E S T (u, n) (u', n') aNextStage ↔
      n nC2 ≠ n nC ∧ (∀ z, u' vV ≤ z) ∧ u' vX = u' vV ∧ n' nK = n nK + 1 ∧ n' nC = n nC2 ∧
        n' nSh = n nTh ∧ n' nSl = n nTl ∧ n' nCnt = 0 ∧ n' nRh = 0 ∧ n' nRl = 0 ∧
        (∀ i, i ∉ [vV, vX] → u' i = u i) ∧
        ∀ i, i ∉ [nK, nC, nSh, nSl, nCnt, nRh, nRl] → n' i = n i := by
  simp only [aNextStage, tsat_cons, tsat_keep, TAtom.Holds, vslot, nslot]

theorem tsat_aAcc :
    TSat E S T (u, n) (u', n') aAcc ↔
      n nC2 = n nC ∧ (∀ i, i ∉ [] → u' i = u i) ∧ ∀ i, i ∉ [] → n' i = n i := by
  simp only [aAcc, tsat_cons, tsat_keep, TAtom.Holds, nslot]

theorem tsat_aStageRej :
    TSat E S T (u, n) (u', n') aStageRej ↔
      n nC2 = n nC ∧ u vS ⋖ u' vS ∧ (∀ i, i ∉ [vS] → u' i = u i) ∧
        ∀ i, i ∉ [] → n' i = n i := by
  simp only [aStageRej, tsat_cons, tsat_keep, TAtom.Holds, vslot, nslot]

end Sat

/-! ### The table and the machine -/

section Compare

variable [LinearOrder V] (E : V → V → Prop) (S T : V → Prop)

variable {E S T} in
/-- The initial states of the machine, on a control state and registers. -/
theorem mSrc_ofTS {t : TS V} :
    MSrc (ofTS t) ↔ t.1 = (.pick, false, 0, false) ∧ TSat E S T t.2 t.2 aSrc := by
  obtain ⟨⟨ph, fv, nin, ft⟩, u, n⟩ := t
  simp only [MSrc, ofTS, aSrc, tsat_cons, tsat_nil, TAtom.Holds, vslot, nslot, Prod.mk.injEq,
    and_true, and_assoc]

/-- **One step of the table**: some entry of the control state before leads to
the control state after, and its constraints hold of the registers. -/
def TStep (t t' : TS V) : Prop :=
  ∃ l, (t'.1, l) ∈ rules t.1 ∧ TSat E S T t.2 t'.2 l

variable {E S T}

set_option hygiene false in
/-- Closes the comparison of two states field by field: a field is unchanged,
kept by the rule (`hV`, `hN`), or set by a hypothesis. -/
local macro "fields" : tactic =>
  `(tactic| (ext <;> first
    | rfl | exact hV _ (by decide) | exact hN _ (by decide) | assumption
    | (apply congrArg Fin.val; assumption)))

/-- A step of the table is a step of the machine, as long as it leads to
numbers within bounds. -/
theorem TStep.mstep {t t' : TS V} (h : TStep E S T t t') (hb : (ofTS t').Bounded) :
    MStep E S T (ofTS t) (ofTS t') := by
  classical
  obtain ⟨⟨ph, fv, nin, ft⟩, u, n⟩ := t
  obtain ⟨q, u', n'⟩ := t'
  obtain ⟨l, hmem, hsat⟩ := h
  have bK : n' nK ≤ Nat.card V := hb.k
  have bC2 : n' nC2 ≤ Nat.card V := hb.c2
  have bTh : n' nTh ≤ Nat.card V := hb.th
  have bTl : n' nTl ≤ Nat.card V := hb.tl
  have bCnt : n' nCnt ≤ Nat.card V := hb.cnt
  have bRh : n' nRh ≤ Nat.card V := hb.rh
  have bRl : n' nRl ≤ Nat.card V := hb.rl
  cases ph
  · -- pick
    simp only [rules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hS, hs, hV, hN⟩ := tsat_aPickSkip.mp hsat
      convert MStep.pickSkip (ofTS ((.pick, fv, nin, ft), u, n)) (u' vS) rfl hS hs using 1
      fields
    · obtain ⟨hS, hb', hx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hV, hN⟩ :=
        tsat_aPickStart.mp hsat
      have h2' : n' nC = 1 := by omega
      have h5' : n' nC2 = 1 := by omega
      convert MStep.pickStart (ofTS ((.pick, fv, nin, ft), u, n)) (u' vV) rfl hS hb' using 1
      fields
  · -- inner
    simp only [rules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hV, hN⟩ := tsat_aSkip.mp hsat
      convert MStep.skip (ofTS ((.inner, fv, nin, ft), u, n)) rfl using 1
      fields
    · obtain ⟨hw, hj, hV, hN⟩ := tsat_aEnter.mp hsat
      convert MStep.enter (ofTS ((.inner, fv, nin, ft), u, n)) rfl using 1
      fields
  · -- walk
    simp only [rules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨he, hj, hi, hV, hN⟩ := tsat_aBack.mp hsat
      convert MStep.back (ofTS ((.walk, fv, nin, ft), u, n)) (u' vW) (n' nJ) (n' nRh) (n' nRl)
        rfl he hj (hi.sInc bRh bRl) using 1
      fields
    · obtain ⟨he, hj, hi, hV, hN⟩ := tsat_aBack.mp hsat
      convert MStep.back (ofTS ((.walk, fv, nin, ft), u, n)) (u' vW) (n' nJ) (n' nRh) (n' nRl)
        rfl he hj (hi.sInc bRh bRl) using 1
      fields
    · obtain ⟨hw, hV, hN⟩ := tsat_aArrive.mp hsat
      convert MStep.arrive (ofTS ((.walk, fv, nin, ft), u, n)) rfl hw using 1
      fields
  · -- certDone
    simp only [rules, List.mem_map] at hmem
    obtain ⟨⟨bx, jn, bt⟩, -, heq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hc, hbx, hbt, hj, hV, hN⟩ := tsat_aCert.mp hsat
    have hfv : (fv || bx) = (fv || decide (u vX = u vV)) := by
      rw [Bool.eq_iff_iff]
      simp [hbx]
    have hft : (ft || bt) = (ft || decide (T (u vX))) := by
      rw [Bool.eq_iff_iff]
      simp [hbt]
    have hnin : (if jn = some true then bump nin else nin) =
        if n nJ = 0 ∧ E (u vX) (u vV) then bump nin else nin := if_congr hj.iff rfl rfl
    convert MStep.cert (ofTS ((.certDone, fv, nin, ft), u, n)) rfl
      (show n nCnt + 1 ≤ Nat.card V by omega) using 1
    fields
  · -- adv
    simp only [rules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hx, hV, hN⟩ := tsat_aAdvNext.mp hsat
      convert MStep.advNext (ofTS ((.adv, fv, nin, ft), u, n)) (u' vX) rfl hx using 1
      fields
    · obtain ⟨hx, hV, hN⟩ := tsat_aAdvLast.mp hsat
      convert MStep.advLast (ofTS ((.adv, fv, nin, ft), u, n)) rfl hx using 1
      fields
  · -- check
    simp only [rules] at hmem
    split_ifs at hmem with h1 h2
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      obtain ⟨hc, hh, hl, hV, hN⟩ := tsat_aCheckOld.mp hsat
      convert MStep.checkOld (ofTS ((.check, fv, nin, ft), u, n)) rfl hc hh hl h1 using 1
      fields
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      obtain ⟨hc, hh, hl, hj, hV, hN⟩ := tsat_aCheckNew.mp hsat
      have hf : fv = false := by
        cases fv
        · rfl
        · exact absurd (Or.inl rfl) h1
      convert MStep.checkNew (ofTS ((.check, fv, nin, ft), u, n)) rfl hc hh hl hf h2 using 1
      fields
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      obtain ⟨hc, hh, hl, hs, hV, hN⟩ := tsat_aCheckRej.mp hsat
      have hf : fv = false := by
        cases fv
        · rfl
        · exact absurd (Or.inl rfl) h1
      have hn : nin = 2 := by
        have h0 : nin ≠ 0 := fun h => h1 (Or.inr h)
        have h3 : ∀ i : Fin 3, i ≠ 0 → i ≠ 1 → i = 2 := by decide
        exact h3 nin h0 h2
      convert MStep.checkRej (ofTS ((.check, fv, nin, ft), u, n)) (u' vS) rfl hc hh hl hf hn hs
        using 1
      fields
  · -- addK
    simp only [rules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hj, hi, hV, hN⟩ := tsat_aAddLoop.mp hsat
      convert MStep.addLoop (ofTS ((.addK, fv, nin, ft), u, n)) (n' nJ) (n' nTh) (n' nTl) rfl hj
        (hi.sInc bTh bTl) using 1
      fields
    · obtain ⟨hj, hi, hV, hN⟩ := tsat_aAddLoop.mp hsat
      convert MStep.addLoop (ofTS ((.addK, fv, nin, ft), u, n)) (n' nJ) (n' nTh) (n' nTl) rfl hj
        (hi.sInc bTh bTl) using 1
      fields
    · obtain ⟨hj, hc, hi, hV, hN⟩ := tsat_aAddEnd.mp hsat
      convert MStep.addEnd (ofTS ((.addK, fv, nin, ft), u, n)) (n' nTh) (n' nTl) rfl hj
        (hi.sInc bTh bTl) (show n nC2 + 1 ≤ Nat.card V by omega) using 1
      fields
    · obtain ⟨hj, hc, hi, hV, hN⟩ := tsat_aAddEnd.mp hsat
      convert MStep.addEnd (ofTS ((.addK, fv, nin, ft), u, n)) (n' nTh) (n' nTl) rfl hj
        (hi.sInc bTh bTl) (show n nC2 + 1 ≤ Nat.card V by omega) using 1
      fields
  · -- nextV
    simp only [rules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hv, hx, h1, h2, h3, hV, hN⟩ := tsat_aNextV.mp hsat
      convert MStep.nextV (ofTS ((.nextV, fv, nin, ft), u, n)) (u' vV) (u' vX) rfl hv hx using 1
      fields
    · obtain ⟨hv, hV, hN⟩ := tsat_aLastV.mp hsat
      convert MStep.lastV (ofTS ((.nextV, fv, nin, ft), u, n)) rfl hv using 1
      fields
  · -- stageEnd
    simp only [rules, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem
    · obtain ⟨hc, hb', hx, h1, h2, h3, h4, h5, h6, h7, hV, hN⟩ := tsat_aNextStage.mp hsat
      convert MStep.nextStage (ofTS ((.stageEnd, fv, nin, ft), u, n)) (u' vV) rfl hc hb'
        (show n nK + 1 ≤ Nat.card V by omega) using 1
      fields
    · split_ifs at hmem with hf
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        obtain ⟨hc, hV, hN⟩ := tsat_aAcc.mp hsat
        convert MStep.acc (ofTS ((.stageEnd, fv, nin, ft), u, n)) rfl hc hf using 1
        fields
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        obtain ⟨hc, hs, hV, hN⟩ := tsat_aStageRej.mp hsat
        convert MStep.stageRej (ofTS ((.stageEnd, fv, nin, ft), u, n)) (u' vS) rfl hc
          (show ft = false by simpa using hf) hs using 1
        fields
  · -- accept
    exact absurd hmem List.not_mem_nil

/-- Closes the claim that a rule keeps the registers it does not list. -/
local macro "kept" : tactic =>
  `(tactic| (intro i hi; fin_cases i <;> first | rfl | exact absurd (by decide) hi))

/-- A step of the machine is a step of the table. -/
theorem MStep.tstep {m m' : MS V} (h : MStep E S T m m') : TStep E S T (toTS m) (toTS m') := by
  rcases m with ⟨ph, fv, nin, ft, s, v, x, w, k, c, sh, sl, c2, th, tl, cnt, rh, rl, j⟩
  cases h with
  | pickSkip s' hp hS hs =>
    obtain rfl : ph = .pick := hp
    exact ⟨aPickSkip, by simp [rules, toTS],
      tsat_aPickSkip.mpr ⟨hS, hs, by kept, by kept⟩⟩
  | pickStart b hp hS hb =>
    obtain rfl : ph = .pick := hp
    exact ⟨aPickStart, by simp [rules, toTS],
      tsat_aPickStart.mpr ⟨hS, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by kept, by kept⟩⟩
  | skip hp =>
    obtain rfl : ph = .inner := hp
    exact ⟨aSkip, by simp [rules, toTS], tsat_aSkip.mpr ⟨by kept, by kept⟩⟩
  | enter hp =>
    obtain rfl : ph = .inner := hp
    exact ⟨aEnter, by simp [rules, toTS], tsat_aEnter.mpr ⟨rfl, rfl, by kept, by kept⟩⟩
  | back w' j' h' l' hp he hj hr =>
    obtain rfl : ph = .walk := hp
    obtain ⟨b, hb⟩ := hr.exists_sIncB
    exact ⟨aBack b, by cases b <;> simp [rules, toTS],
      tsat_aBack.mpr ⟨he, hj, hb, by kept, by kept⟩⟩
  | arrive hp hw =>
    obtain rfl : ph = .walk := hp
    exact ⟨aArrive, by simp [rules, toTS], tsat_aArrive.mpr ⟨hw, by kept, by kept⟩⟩
  | cert hp hc =>
    obtain rfl : ph = .certDone := hp
    classical
    obtain ⟨jn, hjn⟩ : ∃ jn, JCond E
        (MS.vreg ⟨.certDone, fv, nin, ft, s, v, x, w, k, c, sh, sl, c2, th, tl, cnt, rh, rl, j⟩)
        (MS.nreg ⟨.certDone, fv, nin, ft, s, v, x, w, k, c, sh, sl, c2, th, tl, cnt, rh, rl, j⟩)
        jn := by
      by_cases hj : j = 0
      · by_cases he : E x v
        · exact ⟨some true, hj, he⟩
        · exact ⟨some false, hj, he⟩
      · exact ⟨none, hj⟩
    refine ⟨aCert (decide (x = v)) jn (decide (T x)), ?_,
      tsat_aCert.mpr ⟨rfl, by simp [MS.vreg], by simp [MS.vreg], hjn, by kept, by kept⟩⟩
    refine List.mem_map.mpr ⟨(decide (x = v), jn, decide (T x)), mem_triples _, ?_⟩
    have hnin : (if jn = some true then bump nin else nin) =
        if j = 0 ∧ E x v then bump nin else nin := if_congr hjn.iff rfl rfl
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext hnin rfl))) rfl
  | advNext x' hp hx =>
    obtain rfl : ph = .adv := hp
    exact ⟨aAdvNext, by simp [rules, toTS], tsat_aAdvNext.mpr ⟨hx, by kept, by kept⟩⟩
  | advLast hp hx =>
    obtain rfl : ph = .adv := hp
    exact ⟨aAdvLast, by simp [rules, toTS], tsat_aAdvLast.mpr ⟨hx, by kept, by kept⟩⟩
  | checkOld hp hc hh hl hf =>
    obtain rfl : ph = .check := hp
    have hf' : fv = true ∨ nin = 0 := hf
    exact ⟨aCheckOld, by simp [rules, toTS, hf'],
      tsat_aCheckOld.mpr ⟨hc, hh, hl, by kept, by kept⟩⟩
  | checkNew hp hc hh hl hf hn =>
    obtain rfl : ph = .check := hp
    obtain rfl : fv = false := hf
    obtain rfl : nin = 1 := hn
    exact ⟨aCheckNew, by simp [rules, toTS],
      tsat_aCheckNew.mpr ⟨hc, hh, hl, rfl, by kept, by kept⟩⟩
  | checkRej s' hp hc hh hl hf hn hs =>
    obtain rfl : ph = .check := hp
    obtain rfl : fv = false := hf
    obtain rfl : nin = 2 := hn
    exact ⟨aCheckRej, by simp [rules, toTS],
      tsat_aCheckRej.mpr ⟨hc, hh, hl, hs, by kept, by kept⟩⟩
  | addLoop j' h' l' hp hj hr =>
    obtain rfl : ph = .addK := hp
    obtain ⟨b, hb⟩ := hr.exists_sIncB
    exact ⟨aAddLoop b, by cases b <;> simp [rules, toTS],
      tsat_aAddLoop.mpr ⟨hj, hb, by kept, by kept⟩⟩
  | addEnd h' l' hp hj hr hc =>
    obtain rfl : ph = .addK := hp
    obtain ⟨b, hb⟩ := hr.exists_sIncB
    exact ⟨aAddEnd b, by cases b <;> simp [rules, toTS],
      tsat_aAddEnd.mpr ⟨hj, rfl, hb, by kept, by kept⟩⟩
  | nextV v' b hp hv hb =>
    obtain rfl : ph = .nextV := hp
    exact ⟨aNextV, by simp [rules, toTS],
      tsat_aNextV.mpr ⟨hv, hb, rfl, rfl, rfl, by kept, by kept⟩⟩
  | lastV hp hv =>
    obtain rfl : ph = .nextV := hp
    exact ⟨aLastV, by simp [rules, toTS], tsat_aLastV.mpr ⟨hv, by kept, by kept⟩⟩
  | nextStage b hp hc hb hk =>
    obtain rfl : ph = .stageEnd := hp
    exact ⟨aNextStage, by simp [rules, toTS],
      tsat_aNextStage.mpr ⟨hc, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by kept, by kept⟩⟩
  | acc hp hc hf =>
    obtain rfl : ph = .stageEnd := hp
    obtain rfl : ft = true := hf
    exact ⟨aAcc, by simp [rules, toTS], tsat_aAcc.mpr ⟨hc, by kept, by kept⟩⟩
  | stageRej s' hp hc hf hs =>
    obtain rfl : ph = .stageEnd := hp
    obtain rfl : ft = false := hf
    exact ⟨aStageRej, by simp [rules, toTS],
      tsat_aStageRej.mpr ⟨hc, hs, by kept, by kept⟩⟩

end Compare

end MinUnique

end DescriptiveComplexity
