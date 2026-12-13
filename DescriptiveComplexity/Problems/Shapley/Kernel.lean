/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Syntax
public import DescriptiveComplexity.Problems.Shapley.Defs
public import DescriptiveComplexity.Problems.Knapsack.Chain
public import DescriptiveComplexity.Numbers.Wide
public import DescriptiveComplexity.SecondOrder
import all DescriptiveComplexity.Numbers.BinRel

/-!
# The certificate of #Shapley–Shubik

The syntax of the `#P` definition of `DescriptiveComplexity.SharpShapleyShubik`:
the existential block, the first-order kernel, and what the kernel says of an
assignment (`DescriptiveComplexity.realize_sharpShapleyKernel`). What is guessed
is

* `ord`, the ordering of the players – the object counted;
* `ps s` and `cy s`, the running totals and the carries of **two** walks along
  the instance's order on the players: at `s = false` the weights of the players
  before the focus, at `s = true` those of the players before the focus and the
  focus itself.

Both walks run on the *wide* positions of `DescriptiveComplexity.Numbers.Wide`, since a
total weight need not fit where the instance writes, and both totals are
compared with the quota, read on the wide positions through their lowest
block, by the highest differing position (`DescriptiveComplexity.binNum_lt_iff`),
as job sequencing compares its totals.

A walk does not mention the focus by a variable: a player is added up when it
is before *some* focus. The kernel asks for exactly one focus, so this is the
focus, and the walks are a function of the ordering alone. The kernel also
forbids the totals and the carries wherever a walk does not read them, so that
an ordering has at most one certificate.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure SOBlock

section SigmaOne

/-! ### The existential block -/

/-- The relation variables of the certificate: the ordering, and the running
totals and carries of the two walks. -/
inductive ShIdx : Type
  /-- The ordering of the players. -/
  | ord
  /-- The running total of the walk `s`. -/
  | ps (s : Bool)
  /-- The carries of the walk `s`. -/
  | cy (s : Bool)
  deriving DecidableEq

instance : Fintype ShIdx where
  elems := {ShIdx.ord, ShIdx.ps true, ShIdx.ps false, ShIdx.cy true, ShIdx.cy false}
  complete := by
    intro t
    cases t with
    | ord => decide
    | ps s => cases s <;> decide
    | cy s => cases s <;> decide

/-- The single existential block of the `#P` definition of #Shapley–Shubik: the
ordering (binary) and, for each walk, the running totals and the carries
(ternary: a player and a wide position, itself a pair). -/
def shapleyGuessBlock : SOBlock where
  ι := ShIdx
  arity := fun i => match i with
    | .ord => 2
    | .ps _ => 3
    | .cy _ => 3

/-- The symbol of the ordering relation variable. -/
def shOrdRel : shapleyGuessBlock.lang.Relations 2 := ⟨.ord, rfl⟩

/-- The symbol of the running total of the walk `s`. -/
def shPSRel (s : Bool) : shapleyGuessBlock.lang.Relations 3 := ⟨.ps s, rfl⟩

/-- The symbol of the carries of the walk `s`. -/
def shCyRel (s : Bool) : shapleyGuessBlock.lang.Relations 3 := ⟨.cy s, rfl⟩

/-- The vocabulary of the kernel. -/
abbrev shSOLang : Language := Language.voting.sum shapleyGuessBlock.lang

/-- The player symbol in the kernel's vocabulary. -/
abbrev shPlayerSym : shSOLang.Relations 1 := Sum.inl vtPlayer

/-- The position symbol in the kernel's vocabulary. -/
abbrev shPosnSym : shSOLang.Relations 1 := Sum.inl vtPosn

/-- The weight symbol in the kernel's vocabulary. -/
abbrev shBitSym : shSOLang.Relations 2 := Sum.inl vtBit

/-- The quota symbol in the kernel's vocabulary. -/
abbrev shQuotaSym : shSOLang.Relations 1 := Sum.inl vtQuota

/-- The focus symbol in the kernel's vocabulary. -/
abbrev shFocusSym : shSOLang.Relations 1 := Sum.inl vtFocus

/-- The order symbol in the kernel's vocabulary. -/
abbrev shLeSym : shSOLang.Relations 2 := Sum.inl vtLe

/-- The ordering symbol in the kernel's vocabulary. -/
abbrev shOrdSym : shSOLang.Relations 2 := Sum.inr shOrdRel

/-- The running-total symbol of the walk `s` in the kernel's vocabulary. -/
abbrev shPSSym (s : Bool) : shSOLang.Relations 3 := Sum.inr (shPSRel s)

/-- The carry symbol of the walk `s` in the kernel's vocabulary. -/
abbrev shCySym (s : Bool) : shSOLang.Relations 3 := Sum.inr (shCyRel s)

/-! ### Formula builders -/

section Builders

variable {α : Type}

/-- `x` is a player, as a formula. -/
def shPlayerF (x : α) : shSOLang.Formula α := Relations.formula₁ shPlayerSym (Term.var x)

/-- `x` is a bit position, as a formula. -/
def shPosnF (x : α) : shSOLang.Formula α := Relations.formula₁ shPosnSym (Term.var x)

/-- The weight of `i` has bit 1 at `p`, as a formula. -/
def shBitF (i p : α) : shSOLang.Formula α :=
  Relations.formula₂ shBitSym (Term.var i) (Term.var p)

/-- The quota has bit 1 at `p`, as a formula. -/
def shQuotaF (p : α) : shSOLang.Formula α := Relations.formula₁ shQuotaSym (Term.var p)

/-- `x` is the focus, as a formula. -/
def shFocusF (x : α) : shSOLang.Formula α := Relations.formula₁ shFocusSym (Term.var x)

/-- `x ≤ y`, as a formula. -/
def shLeF (x y : α) : shSOLang.Formula α :=
  Relations.formula₂ shLeSym (Term.var x) (Term.var y)

/-- `x = y`, as a formula. -/
def shEqF (x y : α) : shSOLang.Formula α := Term.equal (Term.var x) (Term.var y)

/-- `x` comes before `y` in the guessed ordering, as a formula. -/
def shOrdF (x y : α) : shSOLang.Formula α :=
  Relations.formula₂ shOrdSym (Term.var x) (Term.var y)

/-- Bit `(x, p)` of the running total of the walk `s` at `i`, as a formula. -/
def shPSF (s : Bool) (i x p : α) : shSOLang.Formula α :=
  (shPSSym s).formula ![Term.var i, Term.var x, Term.var p]

/-- The carry at `(x, p)` of the step appending `i` to the walk `s`, as a
formula. -/
def shCyF (s : Bool) (i x p : α) : shSOLang.Formula α :=
  (shCySym s).formula ![Term.var i, Term.var x, Term.var p]

/-- The players the walk `s` adds up, as a formula: those before a focus, and
at `s = true` the focus too. -/
noncomputable def shSelF (s : Bool) (i : α) : shSOLang.Formula α :=
  match s with
  | false => fo%[i] ∃ g, shFocusF⟨g⟩ ∧ shOrdF⟨i, g⟩
  | true => fo%[i] ∃ g, shFocusF⟨g⟩ ∧ (shOrdF⟨i, g⟩ ∨ shEqF⟨i, g⟩)

/-- `x` is a minimum of the order, as a formula. -/
noncomputable def shBotF (x : α) : shSOLang.Formula α :=
  fo%[x] ∀ y, shLeF⟨x, y⟩

/-- `x` is a maximum of the order, as a formula. -/
noncomputable def shTopF (x : α) : shSOLang.Formula α :=
  fo%[x] ∀ y, shLeF⟨y, x⟩

/-- The bit the player `i` contributes to the walk `s` at the wide position
`(x, p)`: its weight's bit, in the lowest block, if the walk adds it up. -/
noncomputable def shAddF (s : Bool) (i x p : α) : shSOLang.Formula α :=
  shSelF s i ⊓ (shBotF x ⊓ shBitF i p)

/-- Bit `(x, p)` of the quota, read on the wide positions. -/
noncomputable def shQuotaWF (x p : α) : shSOLang.Formula α := shBotF x ⊓ shQuotaF p

/-- The exclusive or of three formulas, as `x ↔ (y ↔ z)`. -/
def shXor3F (x y z : shSOLang.Formula α) : shSOLang.Formula α := x.iff (y.iff z)

/-- The majority of three formulas. -/
def shMaj3F (x y z : shSOLang.Formula α) : shSOLang.Formula α :=
  (x ⊓ y) ⊔ ((x ⊓ z) ⊔ (y ⊓ z))

/-- `i` is the first player, as a formula. -/
noncomputable def shMinPlayerF (i : α) : shSOLang.Formula α :=
  fo%[i] shPlayerF⟨i⟩ ∧ ∀ y, shPlayerF⟨y⟩ → shLeF⟨i, y⟩

/-- `i` is the last player, as a formula. -/
noncomputable def shMaxPlayerF (i : α) : shSOLang.Formula α :=
  fo%[i] shPlayerF⟨i⟩ ∧ ∀ y, shPlayerF⟨y⟩ → shLeF⟨y, i⟩

/-- `j` is the player right after `i`, as a formula. -/
noncomputable def shSuccPlayerF (i j : α) : shSOLang.Formula α :=
  fo%[i, j] shPlayerF⟨i⟩ ∧ shPlayerF⟨j⟩ ∧ shLeF⟨i, j⟩ ∧ ¬ shEqF⟨i, j⟩ ∧
    ∀ y, shPlayerF⟨y⟩ → shLeF⟨i, y⟩ → shLeF⟨y, j⟩ → shEqF⟨y, i⟩ ∨ shEqF⟨y, j⟩

/-- `p` is the lowest position, as a formula. -/
noncomputable def shMinPosnF (p : α) : shSOLang.Formula α :=
  fo%[p] shPosnF⟨p⟩ ∧ ∀ q, shPosnF⟨q⟩ → shLeF⟨p, q⟩

/-- `p` is the highest position, as a formula. -/
noncomputable def shMaxPosnF (p : α) : shSOLang.Formula α :=
  fo%[p] shPosnF⟨p⟩ ∧ ∀ q, shPosnF⟨q⟩ → shLeF⟨q, p⟩

/-- `q` is the position right above `p`, as a formula. -/
noncomputable def shSuccPosnF (p q : α) : shSOLang.Formula α :=
  fo%[p, q] shPosnF⟨p⟩ ∧ shPosnF⟨q⟩ ∧ shLeF⟨p, q⟩ ∧ ¬ shEqF⟨p, q⟩ ∧
    ∀ r, shPosnF⟨r⟩ → shLeF⟨p, r⟩ → shLeF⟨r, q⟩ → shEqF⟨r, p⟩ ∨ shEqF⟨r, q⟩

/-- `y` is the element right after `x` in the whole universe, as a formula. -/
noncomputable def shSuccAllF (x y : α) : shSOLang.Formula α :=
  fo%[x, y] shLeF⟨x, y⟩ ∧ ¬ shEqF⟨x, y⟩ ∧
    ∀ r, shLeF⟨x, r⟩ → shLeF⟨r, y⟩ → shEqF⟨r, x⟩ ∨ shEqF⟨r, y⟩

/-- `(x, p)` is the lowest wide position, as a formula. -/
noncomputable def shMinWideF (x p : α) : shSOLang.Formula α := shBotF x ⊓ shMinPosnF p

/-- `(x, p)` is the highest wide position, as a formula. -/
noncomputable def shMaxWideF (x p : α) : shSOLang.Formula α := shTopF x ⊓ shMaxPosnF p

/-- `(y, q)` is the wide position right above `(x, p)`, as a formula. -/
noncomputable def shSuccWideF (x p y q : α) : shSOLang.Formula α :=
  (shEqF x y ⊓ shSuccPosnF p q) ⊔ (shSuccAllF x y ⊓ (shMaxPosnF p ⊓ shMinPosnF q))

/-- `(x, p) ≤ (y, q)` on the wide positions, as a formula. -/
def shWideLeF (x p y q : α) : shSOLang.Formula α :=
  (shLeF x y ⊓ ∼(shEqF x y)) ⊔ (shEqF x y ⊓ shLeF p q)

/-- `(y, q) ≠ (x, p)` on the wide positions, as a formula. -/
def shWideNeF (x p y q : α) : shSOLang.Formula α := ∼(shEqF y x) ⊔ ∼(shEqF q p)

/-- The total the walk `s` holds at `i` is smaller than the quota, as a
formula: at the highest wide position where the two differ, the quota has the
bit. -/
noncomputable def shBelowQuotaF (s : Bool) (i : α) : shSOLang.Formula α :=
  fo%[i] ∃ x p, shPosnF⟨p⟩ ∧ ¬ (shPSF s)⟨i, x, p⟩ ∧ shQuotaWF⟨x, p⟩ ∧
    ∀ y q, shPosnF⟨q⟩ → shWideLeF⟨x, p, y, q⟩ → shWideNeF⟨x, p, y, q⟩ →
      ((shPSF s)⟨i, y, q⟩ ↔ shQuotaWF⟨y, q⟩)

end Builders

/-! ### The clauses -/

/-- Kernel clause: the order is reflexive. -/
noncomputable def shReflClause : shSOLang.Sentence :=
  fo% ∀ x, shLeF⟨x, x⟩

/-- Kernel clause: the order is transitive. -/
noncomputable def shTransClause : shSOLang.Sentence :=
  fo% ∀ x y z, shLeF⟨x, y⟩ ∧ shLeF⟨y, z⟩ → shLeF⟨x, z⟩

/-- Kernel clause: the order is antisymmetric. -/
noncomputable def shAntisymmClause : shSOLang.Sentence :=
  fo% ∀ x y, shLeF⟨x, y⟩ ∧ shLeF⟨y, x⟩ → shEqF⟨x, y⟩

/-- Kernel clause: the order is total. -/
noncomputable def shTotalClause : shSOLang.Sentence :=
  fo% ∀ x y, shLeF⟨x, y⟩ ∨ shLeF⟨y, x⟩

/-- Kernel clause: there is exactly one focus, and it is a player. -/
noncomputable def shFocusClause : shSOLang.Sentence :=
  fo% ∃ f, shFocusF⟨f⟩ ∧ shPlayerF⟨f⟩ ∧ ∀ g, shFocusF⟨g⟩ → shEqF⟨g, f⟩

/-- Kernel clause: the ordering holds between players only. -/
noncomputable def shOrdPlayerClause : shSOLang.Sentence :=
  fo% ∀ x y, shOrdF⟨x, y⟩ → shPlayerF⟨x⟩ ∧ shPlayerF⟨y⟩

/-- Kernel clause: the ordering is irreflexive. -/
noncomputable def shOrdIrreflClause : shSOLang.Sentence :=
  fo% ∀ x, ¬ shOrdF⟨x, x⟩

/-- Kernel clause: the ordering is transitive. -/
noncomputable def shOrdTransClause : shSOLang.Sentence :=
  fo% ∀ x y z, shOrdF⟨x, y⟩ → shOrdF⟨y, z⟩ → shOrdF⟨x, z⟩

/-- Kernel clause: the ordering is total on the players. -/
noncomputable def shOrdTotalClause : shSOLang.Sentence :=
  fo% ∀ x y, shPlayerF⟨x⟩ → shPlayerF⟨y⟩ → shOrdF⟨x, y⟩ ∨ shOrdF⟨y, x⟩ ∨ shEqF⟨x, y⟩

/-- Kernel clause: at the first player the running total of the walk `s` is
that player's contribution. -/
noncomputable def shBaseClause (s : Bool) : shSOLang.Sentence :=
  fo% ∀ i x p, shMinPlayerF⟨i⟩ ∧ shPosnF⟨p⟩ → ((shPSF s)⟨i, x, p⟩ ↔ (shAddF s)⟨i, x, p⟩)

/-- Kernel clause: each step of the walk `s` adds a bit. -/
noncomputable def shSumClause (s : Bool) : shSOLang.Sentence :=
  fo% ∀ i j x p, shSuccPlayerF⟨i, j⟩ ∧ shPosnF⟨p⟩ →
    ((shPSF s)⟨j, x, p⟩ ↔
      shXor3F⦃(shPSF s)⟨i, x, p⟩, (shAddF s)⟨j, x, p⟩, (shCyF s)⟨j, x, p⟩⦄)

/-- Kernel clause: each step of the walk `s` propagates its carry. -/
noncomputable def shCarryClause (s : Bool) : shSOLang.Sentence :=
  fo% ∀ i j x p y q, shSuccPlayerF⟨i, j⟩ ∧ shSuccWideF⟨x, p, y, q⟩ →
    ((shCyF s)⟨j, y, q⟩ ↔
      shMaj3F⦃(shPSF s)⟨i, x, p⟩, (shAddF s)⟨j, x, p⟩, (shCyF s)⟨j, x, p⟩⦄)

/-- Kernel clause: nothing is carried into the lowest wide position. -/
noncomputable def shBottomClause (s : Bool) : shSOLang.Sentence :=
  fo% ∀ i j x p, shSuccPlayerF⟨i, j⟩ ∧ shMinWideF⟨x, p⟩ → ¬ (shCyF s)⟨j, x, p⟩

/-- Kernel clause: nothing is carried out of the highest wide position. -/
noncomputable def shTopClause (s : Bool) : shSOLang.Sentence :=
  fo% ∀ i j x p, shSuccPlayerF⟨i, j⟩ ∧ shMaxWideF⟨x, p⟩ →
    ¬ shMaj3F⦃(shPSF s)⟨i, x, p⟩, (shAddF s)⟨j, x, p⟩, (shCyF s)⟨j, x, p⟩⦄

/-- The clauses of one walk. -/
noncomputable def shWalkClauses (s : Bool) : shSOLang.Sentence :=
  shBaseClause s ⊓ (shSumClause s ⊓ (shCarryClause s ⊓
    (shBottomClause s ⊓ shTopClause s)))

/-- Kernel clause: the players before the focus lose – the first walk ends
below the quota. -/
noncomputable def shLoseClause : shSOLang.Sentence :=
  fo% ∀ i, shMaxPlayerF⟨i⟩ → (shBelowQuotaF false)⟨i⟩

/-- Kernel clause: with the focus they win – the second walk does not end below
the quota. -/
noncomputable def shWinClause : shSOLang.Sentence :=
  fo% ∀ i, shMaxPlayerF⟨i⟩ → ¬ (shBelowQuotaF true)⟨i⟩

/-- Kernel clause: the running totals of the walk `s` are stored at players and
positions only. -/
noncomputable def shPinPSClause (s : Bool) : shSOLang.Sentence :=
  fo% ∀ i x p, (shPSF s)⟨i, x, p⟩ → shPlayerF⟨i⟩ ∧ shPosnF⟨p⟩

/-- Kernel clause: the carries of the walk `s` are stored at positions and at
the players that are not the first one only. -/
noncomputable def shPinCyClause (s : Bool) : shSOLang.Sentence :=
  fo% ∀ i x p, (shCyF s)⟨i, x, p⟩ → (shPlayerF⟨i⟩ ∧ shPosnF⟨p⟩) ∧ ¬ shMinPlayerF⟨i⟩

/-- The clauses saying that the instance is well formed and the guessed
relation an ordering of its players. -/
noncomputable def shWellFormedClauses : shSOLang.Sentence :=
  (shReflClause ⊓ (shTransClause ⊓ (shAntisymmClause ⊓ shTotalClause))) ⊓
    (shFocusClause ⊓ (shOrdPlayerClause ⊓ (shOrdIrreflClause ⊓
      (shOrdTransClause ⊓ shOrdTotalClause))))

/-- **The counting kernel of #Shapley–Shubik**: the instance is well formed,
the guessed relation is an ordering of its players, the two walks add up the
weights before the focus and up to it, the first total is below the quota and
the second is not, and the walks hold nowhere they are not read. -/
noncomputable def sharpShapleyKernel : shSOLang.Sentence :=
  shWellFormedClauses ⊓ ((shWalkClauses false ⊓ shWalkClauses true) ⊓
    ((shLoseClause ⊓ shWinClause) ⊓
      ((shPinPSClause false ⊓ shPinPSClause true) ⊓
        (shPinCyClause false ⊓ shPinCyClause true))))

/-! ### Reading an assignment -/

section Reading

variable {A : Type} [Language.voting.Structure A]

/-- The players a walk adds up, for an ordering `F`: those before a focus, and
at `s = true` the focus too. -/
def ShSel (F : A → A → Prop) (s : Bool) (i : A) : Prop :=
  match s with
  | false => ∃ g, VTFocus g ∧ F i g
  | true => ∃ g, VTFocus g ∧ (F i g ∨ i = g)

/-- The weight of a player, read on the wide positions: its own bits, in the
lowest block. -/
def ShWt (i : A) (u : A × A) : Prop := (∀ y, VTLe u.1 y) ∧ VTBit i u.2

/-- The quota, read on the wide positions. -/
def ShQuotaW (u : A × A) : Prop := (∀ y, VTLe u.1 y) ∧ VTQuota (A := A) u.2

/-- `b` is smaller than `b'` on the wide positions, written by the highest
position where they differ. -/
def ShBelow (b b' : A × A → Prop) : Prop :=
  ∃ u : A × A, VTPosn u.2 ∧ ¬b u ∧ b' u ∧
    ∀ u' : A × A, VTPosn u'.2 → wideLe VTLe u u' → u' ≠ u → (b u' ↔ b' u')

variable (ρ : shapleyGuessBlock.Assignment A)

/-- The ordering, read off an assignment of the block. -/
def ShOrd (a b : A) : Prop := ρ .ord ![a, b]

/-- The running total of the walk `s`, read off an assignment of the block. -/
def ShPS (s : Bool) (i : A) (u : A × A) : Prop := ρ (.ps s) ![i, u.1, u.2]

/-- The carries of the walk `s`, read off an assignment of the block. -/
def ShCy (s : Bool) (i : A) (u : A × A) : Prop := ρ (.cy s) ![i, u.1, u.2]

/-- What the counting kernel says of an assignment of the block: the instance
is well formed, the guessed relation is an ordering of its players, the two
binary relations of each walk are a walk adding up the players it selects,
the first total is below the quota and the second is not, and the walks hold
nowhere else. -/
def ShapleyCert (A : Type) [Language.voting.Structure A]
    (ρ : shapleyGuessBlock.Assignment A) : Prop :=
  IsLinOrd (VTLe (A := A)) ∧ (∃ f : A, VTFocus f ∧ VTPlayer f ∧ ∀ g, VTFocus g → g = f) ∧
    IsPlayerOrder (ShOrd ρ) ∧
    (∀ s, IsChain VTLe VTPlayer (wideLe VTLe) (WidePosn VTPosn) (ShSel (ShOrd ρ) s) ShWt
      (ShPS ρ s) (ShCy ρ s)) ∧
    (∀ i, MaxPos VTLe VTPlayer i → ShBelow (ShPS ρ false i) ShQuotaW) ∧
    (∀ i, MaxPos VTLe VTPlayer i → ¬ShBelow (ShPS ρ true i) ShQuotaW) ∧
    (∀ s i u, ShPS ρ s i u → VTPlayer i ∧ VTPosn u.2) ∧
    ∀ s i u, ShCy ρ s i u → VTPlayer i ∧ VTPosn u.2 ∧ ¬MinPos VTLe VTPlayer i

end Reading

/-! ### Realization -/

section Realize

variable {A : Type} [Language.voting.Structure A] (ρ : shapleyGuessBlock.Assignment A)
  {γ : Type} (v : γ → A)

/-- The structure the kernel is evaluated in. -/
abbrev shStr : shSOLang.Structure A := @sumStructure _ _ A _ (shapleyGuessBlock.structure ρ)

private theorem realize_shPlayerF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shPlayerF x) v ↔ VTPlayer (v x) := by
  let := shStr ρ
  rw [shPlayerF, Formula.realize_rel₁]
  exact Iff.rfl

private theorem realize_shPosnF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shPosnF x) v ↔ VTPosn (v x) := by
  let := shStr ρ
  rw [shPosnF, Formula.realize_rel₁]
  exact Iff.rfl

private theorem realize_shBitF (i p : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shBitF i p) v ↔ VTBit (v i) (v p) := by
  let := shStr ρ
  rw [shBitF, Formula.realize_rel₂]
  exact Iff.rfl

private theorem realize_shQuotaF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shQuotaF x) v ↔ VTQuota (v x) := by
  let := shStr ρ
  rw [shQuotaF, Formula.realize_rel₁]
  exact Iff.rfl

private theorem realize_shFocusF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shFocusF x) v ↔ VTFocus (v x) := by
  let := shStr ρ
  rw [shFocusF, Formula.realize_rel₁]
  exact Iff.rfl

private theorem realize_shLeF (x y : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shLeF x y) v ↔ VTLe (v x) (v y) := by
  let := shStr ρ
  rw [shLeF, Formula.realize_rel₂]
  exact Iff.rfl

private theorem realize_shEqF (x y : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shEqF x y) v ↔ v x = v y := by
  let := shStr ρ
  rw [shEqF, Formula.realize_equal]
  exact Iff.rfl

private theorem realize_shOrdF (x y : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shOrdF x y) v ↔ ShOrd ρ (v x) (v y) := by
  let := shStr ρ
  rw [shOrdF, Formula.realize_rel₂]
  exact Iff.rfl

private theorem realize_shPSF (s : Bool) (i x p : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shPSF s i x p) v ↔
      ShPS ρ s (v i) (v x, v p) := by
  let := shStr ρ
  rw [shPSF, realize_rel₃]
  exact Iff.rfl

private theorem realize_shCyF (s : Bool) (i x p : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shCyF s i x p) v ↔
      ShCy ρ s (v i) (v x, v p) := by
  let := shStr ρ
  rw [shCyF, realize_rel₃]
  exact Iff.rfl

private theorem realize_shSelF (s : Bool) (i : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shSelF s i) v ↔ ShSel (ShOrd ρ) s (v i) := by
  let := shStr ρ
  cases s
  · simp only [shSelF, Formula.realize_iExs, Formula.realize_inf, realize_shFocusF,
      realize_shOrdF, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨w, h⟩ => ⟨w 0, h⟩, fun ⟨g, h⟩ => ⟨fun _ => g, h⟩⟩
  · simp only [shSelF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_sup,
      realize_shFocusF, realize_shOrdF, realize_shEqF, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨w, h⟩ => ⟨w 0, h⟩, fun ⟨g, h⟩ => ⟨fun _ => g, h⟩⟩

private theorem realize_shBotF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shBotF x) v ↔ ∀ y, VTLe (v x) y := by
  let := shStr ρ
  simp only [shBotF, Formula.realize_iAlls, realize_shLeF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h fun _ => y, fun h w => h (w 0)⟩

private theorem realize_shTopF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shTopF x) v ↔ ∀ y, VTLe y (v x) := by
  let := shStr ρ
  simp only [shTopF, Formula.realize_iAlls, realize_shLeF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y => h fun _ => y, fun h w => h (w 0)⟩

private theorem realize_shAddF (s : Bool) (i x p : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shAddF s i x p) v ↔
      ChainAdd (ShSel (ShOrd ρ) s) ShWt (v i) (v x, v p) := by
  let := shStr ρ
  simp only [shAddF, Formula.realize_inf, realize_shSelF, realize_shBotF, realize_shBitF]
  exact Iff.rfl

private theorem realize_shQuotaWF (x p : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shQuotaWF x p) v ↔ ShQuotaW (v x, v p) := by
  let := shStr ρ
  simp only [shQuotaWF, Formula.realize_inf, realize_shBotF, realize_shQuotaF]
  exact Iff.rfl

private theorem realize_shMinF (P : A → Prop) (φ : ∀ {β : Type}, β → shSOLang.Formula β)
    (hφ : ∀ {β : Type} (w : β → A) (x : β),
      @Formula.Realize shSOLang A (shStr ρ) β (φ x) w ↔ P (w x))
    (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ
        (fo%[x] φ⟨x⟩ ∧ ∀ y, φ⟨y⟩ → shLeF⟨x, y⟩) v ↔ MinPos VTLe P (v x) := by
  let := shStr ρ
  simp only [Formula.realize_inf, Formula.realize_imp, Formula.realize_iAlls, hφ,
    realize_shLeF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩,
    fun h => ⟨h.1, fun y hy => h.2 (y 0) hy⟩⟩

private theorem realize_shMaxF (P : A → Prop) (φ : ∀ {β : Type}, β → shSOLang.Formula β)
    (hφ : ∀ {β : Type} (w : β → A) (x : β),
      @Formula.Realize shSOLang A (shStr ρ) β (φ x) w ↔ P (w x))
    (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ
        (fo%[x] φ⟨x⟩ ∧ ∀ y, φ⟨y⟩ → shLeF⟨y, x⟩) v ↔ MaxPos VTLe P (v x) := by
  let := shStr ρ
  simp only [Formula.realize_inf, Formula.realize_imp, Formula.realize_iAlls, hφ,
    realize_shLeF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, fun y hy => h.2 (fun _ => y) hy⟩,
    fun h => ⟨h.1, fun y hy => h.2 (y 0) hy⟩⟩

private theorem realize_shSuccF (P : A → Prop) (φ : ∀ {β : Type}, β → shSOLang.Formula β)
    (hφ : ∀ {β : Type} (w : β → A) (x : β),
      @Formula.Realize shSOLang A (shStr ρ) β (φ x) w ↔ P (w x))
    (x y : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ
        (fo%[x, y] φ⟨x⟩ ∧ φ⟨y⟩ ∧ shLeF⟨x, y⟩ ∧ ¬ shEqF⟨x, y⟩ ∧
          ∀ r, φ⟨r⟩ → shLeF⟨x, r⟩ → shLeF⟨r, y⟩ → shEqF⟨r, x⟩ ∨ shEqF⟨r, y⟩) v ↔
      SuccPos VTLe P (v x) (v y) := by
  let := shStr ρ
  simp only [Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
    Formula.realize_sup, Formula.realize_iAlls, hφ, realize_shLeF, realize_shEqF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      fun r hr h1 h2 => h.2.2.2.2 (fun _ => r) hr h1 h2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr h1 h2 => h.2.2.2.2 (r 0) hr h1 h2⟩⟩

private theorem realize_shMinPlayerF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shMinPlayerF x) v ↔
      MinPos VTLe VTPlayer (v x) := by
  rw [shMinPlayerF]
  exact realize_shMinF ρ v VTPlayer (fun x => shPlayerF x) (fun w x => realize_shPlayerF ρ w x) x

private theorem realize_shMaxPlayerF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shMaxPlayerF x) v ↔
      MaxPos VTLe VTPlayer (v x) := by
  rw [shMaxPlayerF]
  exact realize_shMaxF ρ v VTPlayer (fun x => shPlayerF x) (fun w x => realize_shPlayerF ρ w x) x

private theorem realize_shSuccPlayerF (x y : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shSuccPlayerF x y) v ↔
      SuccPos VTLe VTPlayer (v x) (v y) := by
  rw [shSuccPlayerF]
  exact realize_shSuccF ρ v VTPlayer (fun x => shPlayerF x)
    (fun w x => realize_shPlayerF ρ w x) x y

private theorem realize_shMinPosnF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shMinPosnF x) v ↔
      MinPos VTLe VTPosn (v x) := by
  rw [shMinPosnF]
  exact realize_shMinF ρ v VTPosn (fun x => shPosnF x) (fun w x => realize_shPosnF ρ w x) x

private theorem realize_shMaxPosnF (x : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shMaxPosnF x) v ↔
      MaxPos VTLe VTPosn (v x) := by
  rw [shMaxPosnF]
  exact realize_shMaxF ρ v VTPosn (fun x => shPosnF x) (fun w x => realize_shPosnF ρ w x) x

private theorem realize_shSuccPosnF (x y : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shSuccPosnF x y) v ↔
      SuccPos VTLe VTPosn (v x) (v y) := by
  rw [shSuccPosnF]
  exact realize_shSuccF ρ v VTPosn (fun x => shPosnF x)
    (fun w x => realize_shPosnF ρ w x) x y

private theorem realize_shSuccAllF (x y : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shSuccAllF x y) v ↔
      SuccPos VTLe (fun _ => True) (v x) (v y) := by
  let := shStr ρ
  simp only [shSuccAllF, Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
    Formula.realize_sup, Formula.realize_iAlls, realize_shLeF, realize_shEqF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨trivial, trivial, h.1, h.2.1, fun r _ h1 h2 => h.2.2 (fun _ => r) h1 h2⟩,
    fun h => ⟨h.2.2.1, h.2.2.2.1, fun r h1 h2 => h.2.2.2.2 (r 0) trivial h1 h2⟩⟩

private theorem realize_shMinWideF (hlin : IsLinOrd (VTLe (A := A))) (x p : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shMinWideF x p) v ↔
      MinPos (wideLe VTLe) (WidePosn VTPosn) (v x, v p) := by
  let := shStr ρ
  simp only [shMinWideF, Formula.realize_inf, realize_shBotF, realize_shMinPosnF]
  exact (minPos_wide hlin).symm

private theorem realize_shMaxWideF (hlin : IsLinOrd (VTLe (A := A))) (x p : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shMaxWideF x p) v ↔
      MaxPos (wideLe VTLe) (WidePosn VTPosn) (v x, v p) := by
  let := shStr ρ
  simp only [shMaxWideF, Formula.realize_inf, realize_shTopF, realize_shMaxPosnF]
  exact (maxPos_wide hlin).symm

private theorem realize_shSuccWideF (hlin : IsLinOrd (VTLe (A := A))) (x p y q : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shSuccWideF x p y q) v ↔
      SuccPos (wideLe VTLe) (WidePosn VTPosn) (v x, v p) (v y, v q) := by
  let := shStr ρ
  simp only [shSuccWideF, Formula.realize_inf, Formula.realize_sup, realize_shEqF,
    realize_shSuccPosnF, realize_shSuccAllF, realize_shMaxPosnF, realize_shMinPosnF]
  exact (succPos_wide hlin).symm

private theorem realize_shWideLeF (x p y q : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shWideLeF x p y q) v ↔
      wideLe VTLe (v x, v p) (v y, v q) := by
  let := shStr ρ
  simp only [shWideLeF, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    realize_shEqF, realize_shLeF]
  exact Iff.rfl

private theorem realize_shWideNeF (x p y q : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shWideNeF x p y q) v ↔
      (v y, v q) ≠ (v x, v p) := by
  let := shStr ρ
  simp only [shWideNeF, Formula.realize_sup, Formula.realize_not, realize_shEqF]
  constructor
  · rintro (h | h) he
    · exact h (congrArg Prod.fst he)
    · exact h (congrArg Prod.snd he)
  · intro h
    by_contra hcon
    push Not at hcon
    exact h (Prod.ext hcon.1 hcon.2)

private theorem realize_shBelowQuotaF (s : Bool) (i : γ) :
    @Formula.Realize shSOLang A (shStr ρ) γ (shBelowQuotaF s i) v ↔
      ShBelow (ShPS ρ s (v i)) ShQuotaW := by
  let := shStr ρ
  simp only [shBelowQuotaF, Formula.realize_iExs, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_iff, realize_shPosnF,
    realize_shPSF, realize_shQuotaWF, realize_shWideLeF, realize_shWideNeF,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨w, h1, h2, h3, h4⟩ =>
      ⟨(w 0, w 1), h1, h2, h3, fun u hu hle hne => h4 ![u.1, u.2] hu hle hne⟩,
    fun ⟨u, h1, h2, h3, h4⟩ =>
      ⟨![u.1, u.2], h1, h2, h3, fun w hw hle hne => h4 (w 0, w 1) hw hle hne⟩⟩

/-! #### The clauses -/

private theorem realize_shWellFormedClauses :
    @Sentence.Realize shSOLang A (shStr ρ) shWellFormedClauses ↔
      IsLinOrd (VTLe (A := A)) ∧ (∃ f : A, VTFocus f ∧ VTPlayer f ∧ ∀ g, VTFocus g → g = f) ∧
        IsPlayerOrder (ShOrd ρ) := by
  let := shStr ρ
  simp only [shWellFormedClauses, shReflClause, shTransClause, shAntisymmClause,
    shTotalClause, shFocusClause, shOrdPlayerClause, shOrdIrreflClause, shOrdTransClause,
    shOrdTotalClause, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_imp, Formula.realize_not, Formula.realize_iAlls, Formula.realize_iExs,
    realize_shLeF, realize_shEqF, realize_shFocusF, realize_shPlayerF, realize_shOrdF,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hrefl, htrans, hanti, htot⟩, ⟨w, hf, hp, hu⟩, hpl, hirr, htr, hto⟩
    exact ⟨⟨fun a => hrefl (fun _ => a), fun a b c hab hbc => htrans ![a, b, c] ⟨hab, hbc⟩,
        fun a b hab hba => hanti ![a, b] ⟨hab, hba⟩, fun a b => htot ![a, b]⟩,
      ⟨w 0, hf, hp, fun g hg => hu (fun _ => g) hg⟩,
      fun a b h => hpl ![a, b] h, fun a => hirr (fun _ => a),
      fun a b c hab hbc => htr ![a, b, c] hab hbc,
      fun a b ha hb => hto ![a, b] ha hb⟩
  · rintro ⟨⟨hrefl, htrans, hanti, htot⟩, ⟨f, hf, hp, hu⟩, hpl, hirr, htr, hto⟩
    exact ⟨⟨fun w => hrefl (w 0), fun w h => htrans (w 0) (w 1) (w 2) h.1 h.2,
        fun w h => hanti (w 0) (w 1) h.1 h.2, fun w => htot (w 0) (w 1)⟩,
      ⟨fun _ => f, hf, hp, fun w hw => hu (w 0) hw⟩,
      fun w h => hpl (w 0) (w 1) h, fun w => hirr (w 0),
      fun w h1 h2 => htr (w 0) (w 1) (w 2) h1 h2,
      fun w h1 h2 => hto (w 0) (w 1) h1 h2⟩

private theorem realize_shWalkClauses (hlin : IsLinOrd (VTLe (A := A))) (s : Bool) :
    @Sentence.Realize shSOLang A (shStr ρ) (shWalkClauses s) ↔
      IsChain VTLe VTPlayer (wideLe VTLe) (WidePosn VTPosn) (ShSel (ShOrd ρ) s) ShWt
        (ShPS ρ s) (ShCy ρ s) := by
  let := shStr ρ
  simp only [shWalkClauses, shBaseClause, shSumClause, shCarryClause, shBottomClause,
    shTopClause, shXor3F, shMaj3F, Sentence.Realize, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_imp, Formula.realize_iff, Formula.realize_not,
    Formula.realize_iAlls, realize_shMinPlayerF, realize_shSuccPlayerF, realize_shPosnF,
    realize_shPSF, realize_shCyF, realize_shAddF, realize_shSuccWideF ρ _ hlin,
    realize_shMinWideF ρ _ hlin, realize_shMaxWideF ρ _ hlin, Sum.elim_inr]
  constructor
  · rintro ⟨hb, hs, hc, hbo, ht⟩
    exact ⟨fun i u hi hu => hb ![i, u.1, u.2] ⟨hi, hu⟩,
      fun i j u hij hu => hs ![i, j, u.1, u.2] ⟨hij, hu⟩,
      fun i j u u' hij hu => hc ![i, j, u.1, u.2, u'.1, u'.2] ⟨hij, hu⟩,
      fun i j u hij hu => hbo ![i, j, u.1, u.2] ⟨hij, hu⟩,
      fun i j u hij hu => ht ![i, j, u.1, u.2] ⟨hij, hu⟩⟩
  · rintro ⟨hb, hs, hc, hbo, ht⟩
    exact ⟨fun w h => hb (w 0) (w 1, w 2) h.1 h.2,
      fun w h => hs (w 0) (w 1) (w 2, w 3) h.1 h.2,
      fun w h => hc (w 0) (w 1) (w 2, w 3) (w 4, w 5) h.1 h.2,
      fun w h => hbo (w 0) (w 1) (w 2, w 3) h.1 h.2,
      fun w h => ht (w 0) (w 1) (w 2, w 3) h.1 h.2⟩

private theorem realize_shFinalClauses :
    @Sentence.Realize shSOLang A (shStr ρ) (shLoseClause ⊓ shWinClause) ↔
      (∀ i, MaxPos VTLe VTPlayer i → ShBelow (ShPS ρ false i) ShQuotaW) ∧
        ∀ i, MaxPos VTLe VTPlayer i → ¬ShBelow (ShPS ρ true i) ShQuotaW := by
  let := shStr ρ
  simp only [shLoseClause, shWinClause, Sentence.Realize, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_iAlls, realize_shMaxPlayerF,
    realize_shBelowQuotaF, Sum.elim_inr]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => h1 (fun _ => i) hi, fun i hi => h2 (fun _ => i) hi⟩,
    fun ⟨h1, h2⟩ => ⟨fun w hw => h1 (w 0) hw, fun w hw => h2 (w 0) hw⟩⟩

private theorem realize_shPinClauses :
    @Sentence.Realize shSOLang A (shStr ρ)
        ((shPinPSClause false ⊓ shPinPSClause true) ⊓
          (shPinCyClause false ⊓ shPinCyClause true)) ↔
      (∀ s i u, ShPS ρ s i u → VTPlayer i ∧ VTPosn u.2) ∧
        ∀ s i u, ShCy ρ s i u → VTPlayer i ∧ VTPosn u.2 ∧ ¬MinPos VTLe VTPlayer i := by
  let := shStr ρ
  simp only [shPinPSClause, shPinCyClause, Sentence.Realize, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, Formula.realize_iAlls, realize_shPSF,
    realize_shCyF, realize_shPlayerF, realize_shPosnF, realize_shMinPlayerF,
    Sum.elim_inr]
  constructor
  · rintro ⟨⟨p0, p1⟩, c0, c1⟩
    refine ⟨fun s i u h => ?_, fun s i u h => ?_⟩
    · cases s
      · exact p0 ![i, u.1, u.2] h
      · exact p1 ![i, u.1, u.2] h
    · cases s
      · exact ⟨(c0 ![i, u.1, u.2] h).1.1, (c0 ![i, u.1, u.2] h).1.2, (c0 ![i, u.1, u.2] h).2⟩
      · exact ⟨(c1 ![i, u.1, u.2] h).1.1, (c1 ![i, u.1, u.2] h).1.2, (c1 ![i, u.1, u.2] h).2⟩
  · rintro ⟨hp, hc⟩
    exact ⟨⟨fun w h => hp false (w 0) (w 1, w 2) h, fun w h => hp true (w 0) (w 1, w 2) h⟩,
      fun w h => ⟨⟨(hc false _ _ h).1, (hc false _ _ h).2.1⟩, (hc false _ _ h).2.2⟩,
      fun w h => ⟨⟨(hc true _ _ h).1, (hc true _ _ h).2.1⟩, (hc true _ _ h).2.2⟩⟩

/-- **The counting kernel says exactly what it should.** -/
theorem realize_sharpShapleyKernel :
    (@Sentence.Realize shSOLang A
        (@sumStructure _ _ A _ (shapleyGuessBlock.structure ρ)) sharpShapleyKernel) ↔
      ShapleyCert A ρ := by
  let := shStr ρ
  have hsplit : (@Sentence.Realize shSOLang A
        (@sumStructure _ _ A _ (shapleyGuessBlock.structure ρ)) sharpShapleyKernel) ↔
      @Sentence.Realize shSOLang A (shStr ρ) shWellFormedClauses ∧
        (@Sentence.Realize shSOLang A (shStr ρ) (shWalkClauses false) ∧
          @Sentence.Realize shSOLang A (shStr ρ) (shWalkClauses true)) ∧
        @Sentence.Realize shSOLang A (shStr ρ) (shLoseClause ⊓ shWinClause) ∧
        @Sentence.Realize shSOLang A (shStr ρ)
          ((shPinPSClause false ⊓ shPinPSClause true) ⊓
            (shPinCyClause false ⊓ shPinCyClause true)) := by
    simp only [sharpShapleyKernel, Sentence.Realize, Formula.realize_inf]
  rw [hsplit, realize_shWellFormedClauses, realize_shFinalClauses, realize_shPinClauses]
  constructor
  · rintro ⟨⟨hlin, hfoc, hord⟩, ⟨w0, w1⟩, hfin, hpin⟩
    refine ⟨hlin, hfoc, hord, fun s => ?_, hfin.1, hfin.2, hpin⟩
    cases s
    · exact (realize_shWalkClauses ρ hlin false).mp w0
    · exact (realize_shWalkClauses ρ hlin true).mp w1
  · rintro ⟨hlin, hfoc, hord, hwalk, hlose, hwin, hpin⟩
    exact ⟨⟨hlin, hfoc, hord⟩, ⟨(realize_shWalkClauses ρ hlin false).mpr (hwalk false),
      (realize_shWalkClauses ρ hlin true).mpr (hwalk true)⟩, ⟨hlose, hwin⟩, hpin⟩

end Realize

end SigmaOne

end DescriptiveComplexity
