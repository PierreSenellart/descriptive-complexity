/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.Graph
public import DescriptiveComplexity.OrderWalk
public import Mathlib.Data.ZMod.Basic
import all DescriptiveComplexity.OrderWalk

/-!
# The stages of the solver, on the tuples of a structure

The semantic side of the formulas of the solver
(`DescriptiveComplexity.Counting.Solve`): a system with indices the `s`-tuples
of a finite linear order, in lexicographic order, and with natural entries
given as functions of the tuples (`DescriptiveComplexity.Solve.Sys`); its
matrix and right-hand side modulo a prime coded by an `ℓ`-tuple; the stages
of Gauss–Jordan elimination on them; and the relations of tuples that the
formulas compute, each set apart on one-element structures, where the
formulas of numbers say nothing:

* `DescriptiveComplexity.Solve.PrS`, the tuple codes a prime;
* `DescriptiveComplexity.Solve.ResAS`, `DescriptiveComplexity.Solve.ResYS`,
  an entry of the system modulo the prime;
* `DescriptiveComplexity.Solve.AddS`, `DescriptiveComplexity.Solve.MulS`,
  `DescriptiveComplexity.Solve.InvS`, the arithmetic modulo the prime;
* `DescriptiveComplexity.Solve.GraphM`, `DescriptiveComplexity.Solve.GraphR`,
  the graphs of the entries of a stage.

A tuple codes the number of tuples before it, its rank
(`DescriptiveComplexity.Solve.rk`).
`DescriptiveComplexity.Solve.graphs_of` gives the parameters of
`DescriptiveComplexity.GaussJordan.newP_iff` from these relations.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language

namespace Solve

open GaussJordan

variable {A : Type} [LinearOrder A]

/-- The number a tuple codes: its rank in the lexicographic order. -/
noncomputable def rk {n : ℕ} (t : Fin n → A) : ℕ :=
  orank (toLex t)

variable [Finite A]

omit [LinearOrder A] [Finite A] in
theorem card_lex_tuple' (n : ℕ) : Nat.card (Lex (Fin n → A)) = Nat.card A ^ n := by
  rw [show Nat.card (Lex (Fin n → A)) = Nat.card (Fin n → A) from rfl, Nat.card_fun,
    Nat.card_fin]

theorem orank_lt_card' {X : Type} [LinearOrder X] [Finite X] (x : X) : orank x < Nat.card X :=
  orank_lt_card x

theorem orank_strictMono {X : Type} [LinearOrder X] [Finite X] : StrictMono (orank : X → ℕ) :=
  fun _ _ h => orank_lt_orank h

theorem exists_orank_eq' {X : Type} [LinearOrder X] [Finite X] {m : ℕ} (h : m < Nat.card X) :
    ∃ x : X, orank x = m :=
  exists_orank_eq h

theorem rk_lt {n : ℕ} (t : Fin n → A) : rk t < Nat.card A ^ n := by
  have := orank_lt_card (toLex t)
  rwa [card_lex_tuple'] at this

theorem exists_rk_eq {n m : ℕ} (h : m < Nat.card A ^ n) : ∃ t : Fin n → A, rk t = m := by
  obtain ⟨x, hx⟩ := exists_orank_eq (A := Lex (Fin n → A)) (m := m)
    (by rwa [card_lex_tuple'])
  exact ⟨ofLex x, hx⟩

theorem rk_injective {n : ℕ} : Function.Injective (rk : (Fin n → A) → ℕ) :=
  fun _ _ h => toLex.injective (orank_inj h)

theorem rk_eq_zero_iff {n : ℕ} (t : Fin n → A) : rk t = 0 ↔ ∀ c : Lex (Fin n → A), toLex t ≤ c := by
  constructor
  · intro h c
    by_contra hc
    have := orank_lt_orank (lt_of_not_ge hc)
    rw [rk] at h
    omega
  · exact orank_eq_zero

/-- The indices of a system, the lexicographic order on `s`-tuples, as an
initial segment of the numbers. -/
noncomputable def ixOf (A : Type) [LinearOrder A] [Finite A] (s : ℕ) :
    Lex (Fin s → A) ≃o Fin (Nat.card (Lex (Fin s → A))) :=
  StrictMono.orderIsoOfSurjective (fun x => ⟨orank x, orank_lt_card' x⟩)
    (fun _ _ h => Fin.mk_lt_mk.mpr (orank_strictMono h))
    (fun i => by
      obtain ⟨x, hx⟩ := exists_orank_eq' (X := Lex (Fin s → A)) i.isLt
      exact ⟨x, Fin.ext hx⟩)

@[simp]
theorem ixOf_val (s : ℕ) (x : Lex (Fin s → A)) : (ixOf A s x : ℕ) = orank x := rfl

end Solve

/-- **A linear system on the tuples of structures**: for each ordered
structure, natural entries and right-hand side indexed by `s`-tuples. -/
structure Solve.Sys (K : Language.{0, 0}) (s : ℕ) where
  /-- The entries. -/
  a : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin s → A) → (Fin s → A) → ℕ
  /-- The right-hand side. -/
  y : ∀ (A : Type) [K.Structure A] [LinearOrder A], (Fin s → A) → ℕ

namespace Solve

open GaussJordan

variable {K : Language.{0, 0}} {s ℓ : ℕ} (S : Sys K s) (A : Type) [K.Structure A]
  [LinearOrder A] [Finite A]

/-- The size of the system. -/
noncomputable abbrev size : ℕ := Nat.card (Lex (Fin s → A))

/-- The matrix modulo `p`. -/
noncomputable def aMat (p : ℕ) : Matrix (Fin (size (s := s) A)) (Fin (size (s := s) A)) (ZMod p) :=
  fun i j => (S.a A (ofLex ((ixOf A s).symm i)) (ofLex ((ixOf A s).symm j)) : ZMod p)

/-- The right-hand side modulo `p`. -/
noncomputable def yVec (p : ℕ) : Fin (size (s := s) A) → ZMod p :=
  fun i => (S.y A (ofLex ((ixOf A s).symm i)) : ZMod p)

/-- The stages of the elimination modulo a prime. -/
noncomputable def stage (p : ℕ) [Fact p.Prime] (n : ℕ) : State (ZMod p) (size (s := s) A) :=
  runT (aMat S A p) (yVec S A p) n

/-- The tuple codes a prime. -/
def PrS (P : Fin ℓ → A) : Prop :=
  ¬Subsingleton A ∧ (rk P).Prime

/-- An entry of the matrix modulo the prime. -/
def ResAS (P : Fin ℓ → A) (I J : Fin s → A) (V : Fin ℓ → A) : Prop :=
  ¬Subsingleton A ∧ rk V = S.a A I J % rk P

/-- An entry of the right-hand side modulo the prime. -/
def ResYS (P : Fin ℓ → A) (I : Fin s → A) (V : Fin ℓ → A) : Prop :=
  ¬Subsingleton A ∧ rk V = S.y A I % rk P

variable {A} in
/-- A sum modulo the prime, the first term below it. -/
def AddS (P X Y Z : Fin ℓ → A) : Prop :=
  ¬Subsingleton A ∧ rk X < rk P ∧ rk Z = (rk X + rk Y) % rk P

variable {A} in
/-- A product modulo the prime. -/
def MulS (P X Y Z : Fin ℓ → A) : Prop :=
  ¬Subsingleton A ∧ rk Z = rk X * rk Y % rk P

variable {A} in
/-- An inverse modulo the prime. -/
def InvS (P X Y : Fin ℓ → A) : Prop :=
  ¬Subsingleton A ∧ rk Y < rk P ∧ rk X * rk Y % rk P = 1

/-- The graph of the matrix of a stage. -/
def GraphM (P : Fin ℓ → A) (n : ℕ) (I J : Fin s → A) (V : Fin ℓ → A) : Prop :=
  ∃ h : PrS A P, rk V < rk P ∧
    (rk V : ZMod (rk P)) = (@stage _ _ S A _ _ _ (rk P) ⟨h.2⟩ n).M (ixOf A s (toLex I))
      (ixOf A s (toLex J))

/-- The graph of the right-hand side of a stage. -/
def GraphR (P : Fin ℓ → A) (n : ℕ) (I : Fin s → A) (V : Fin ℓ → A) : Prop :=
  ∃ h : PrS A P, rk V < rk P ∧
    (rk V : ZMod (rk P)) = (@stage _ _ S A _ _ _ (rk P) ⟨h.2⟩ n).r (ixOf A s (toLex I))

/-! ### The arithmetic of the relations -/

section Arith

omit [Finite A]
variable {A} {P : Fin ℓ → A} (hP : PrS A P)
include hP

theorem rk_pos : 0 < rk P := hP.2.pos

theorem valid_z_iff {V : Fin ℓ → A} {x : ZMod (rk P)} :
    rk V < rk P ∧ (rk V : ZMod (rk P)) = x ↔ rk V = x.val := by
  have := (⟨hP.2⟩ : Fact (rk P).Prime)
  constructor
  · rintro ⟨hlt, hx⟩
    rw [← hx, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · intro h
    exact ⟨h ▸ ZMod.val_lt x, by rw [h, ZMod.natCast_zmod_val]⟩

theorem mulS_iff (X Y Z : Fin ℓ → A) :
    MulS P X Y Z ↔ rk Z < rk P ∧ (rk Z : ZMod (rk P)) = (rk X : ZMod (rk P)) * rk Y := by
  have := (⟨hP.2⟩ : Fact (rk P).Prime)
  rw [MulS, and_iff_right hP.1, ← Nat.cast_mul, valid_z_iff hP, ZMod.val_natCast]

theorem addS_iff (X Y Z : Fin ℓ → A) :
    AddS P X Y Z ↔ rk X < rk P ∧ rk Z < rk P ∧
      (rk Z : ZMod (rk P)) = (rk X : ZMod (rk P)) + rk Y := by
  have := (⟨hP.2⟩ : Fact (rk P).Prime)
  rw [AddS, and_iff_right hP.1, ← Nat.cast_add, valid_z_iff hP, ZMod.val_natCast]

theorem invS_iff (X Y : Fin ℓ → A) :
    InvS P X Y ↔ rk Y < rk P ∧ (rk X : ZMod (rk P)) * rk Y = 1 := by
  have := (⟨hP.2⟩ : Fact (rk P).Prime)
  rw [InvS, and_iff_right hP.1, ← Nat.cast_mul]
  refine and_congr_right fun _ => ?_
  rw [← ZMod.val_natCast, ZMod.val_eq_one (Fact.out : (rk P).Prime).one_lt]

end Arith

/-! ### The parameters of a stage -/

section Graphs

variable {A} {P : Fin ℓ → A}

/-- A tuple is not the least one exactly when it codes a nonzero number. -/
theorem not_bot_iff {U : Fin ℓ → A} (hU : rk U < rk P) :
    (¬∀ c : Lex (Fin ℓ → A), toLex U ≤ c) ↔ (rk U : ZMod (rk P)) ≠ 0 := by
  rw [← rk_eq_zero_iff, Ne, ZMod.natCast_eq_zero_iff]
  exact not_congr ⟨fun h => h ▸ dvd_zero _, fun h => Nat.eq_zero_of_dvd_of_lt h hU⟩

/-- **The parameters of a stage, from the relations of the solver**: at a
prime, the graphs of a matrix and of a column, the test of zero, and the
arithmetic relations are what `DescriptiveComplexity.GaussJordan.newP_iff`
needs. -/
theorem graphs_of (hP : PrS A P) {Prev : Lex (Fin s → A) → Lex (Fin s → A) → (Fin ℓ → A) → Prop}
    {Col : Lex (Fin s → A) → (Fin ℓ → A) → Prop} {Inv : (Fin ℓ → A) → (Fin ℓ → A) → Prop}
    {Mul Add : (Fin ℓ → A) → (Fin ℓ → A) → (Fin ℓ → A) → Prop}
    {M : Matrix (Fin (size (s := s) A)) (Fin (size (s := s) A)) (ZMod (rk P))}
    {c : Fin (size (s := s) A) → ZMod (rk P)}
    (hprev : ∀ I J U, Prev I J U ↔ rk U < rk P ∧ (rk U : ZMod (rk P)) = M (ixOf A s I) (ixOf A s J))
    (hcol : ∀ I U, Col I U ↔ rk U < rk P ∧ (rk U : ZMod (rk P)) = c (ixOf A s I))
    (hinv : ∀ X Y, Inv X Y ↔ InvS P X Y) (hmul : ∀ X Y Z, Mul X Y Z ↔ MulS P X Y Z)
    (hadd : ∀ X Y Z, Add X Y Z ↔ AddS P X Y Z) :
    letI : Fact (rk P).Prime := ⟨hP.2⟩
    Graphs (ixOf A s) (fun U => rk U < rk P) (fun U => (rk U : ZMod (rk P))) Prev Col
      (fun U => ¬∀ c : Lex (Fin ℓ → A), toLex U ≤ c) Inv Mul Add M c := by
  let : Fact (rk P).Prime := ⟨hP.2⟩
  refine ⟨hprev, hcol, fun U hU => not_bot_iff hU, fun U C => (hinv U C).trans
    (invS_iff hP U C), fun X Y Z => (hmul X Y Z).trans (mulS_iff hP X Y Z),
    fun X Y Z => (hadd X Y Z).trans ((addS_iff hP X Y Z).trans ?_), fun x => ?_⟩
  · exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
  · obtain ⟨U, hU⟩ := exists_rk_eq (A := A) (n := ℓ) (m := x.val)
      (lt_trans (ZMod.val_lt x) (rk_lt P))
    exact ⟨U, (valid_z_iff hP).mpr hU⟩

end Graphs

/-! ### The stages, on graphs -/

section StageGraphs

variable {A} {P : Fin ℓ → A}

theorem graphM_iff (hP : PrS A P) (n : ℕ) (I J : Fin s → A) (V : Fin ℓ → A) :
    GraphM S A P n I J V ↔ rk V < rk P ∧ (rk V : ZMod (rk P)) =
      (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ n).M (ixOf A s (toLex I)) (ixOf A s (toLex J)) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hP, h⟩⟩

theorem graphR_iff (hP : PrS A P) (n : ℕ) (I : Fin s → A) (V : Fin ℓ → A) :
    GraphR S A P n I V ↔ rk V < rk P ∧ (rk V : ZMod (rk P)) =
      (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ n).r (ixOf A s (toLex I)) :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hP, h⟩⟩

/-- The residues of the matrix are the graph of the first stage. -/
theorem resAS_iff (hP : PrS A P) (I J : Fin s → A) (V : Fin ℓ → A) :
    ResAS S A P I J V ↔ rk V < rk P ∧ (rk V : ZMod (rk P)) =
      (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ 0).M (ixOf A s (toLex I)) (ixOf A s (toLex J)) := by
  let : Fact (rk P).Prime := ⟨hP.2⟩
  rw [valid_z_iff hP, ResAS, and_iff_right hP.1]
  simp [stage, runT, aMat, ZMod.val_natCast]

/-- The residues of the right-hand side are the graph of the first stage. -/
theorem resYS_iff (hP : PrS A P) (I : Fin s → A) (V : Fin ℓ → A) :
    ResYS S A P I V ↔ rk V < rk P ∧ (rk V : ZMod (rk P)) =
      (@stage _ _ S A _ _ _ (rk P) ⟨hP.2⟩ 0).r (ixOf A s (toLex I)) := by
  let : Fact (rk P).Prime := ⟨hP.2⟩
  rw [valid_z_iff hP, ResYS, and_iff_right hP.1]
  simp [stage, runT, yVec, ZMod.val_natCast]

end StageGraphs

end Solve

end DescriptiveComplexity
