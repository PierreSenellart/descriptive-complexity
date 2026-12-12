/-
Copyright (c) 2026 DescriptiveComplexity contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liyang1145
-/
module

public import DescriptiveComplexity.FixedPoint
public import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.SecondOrderOrdered
import DescriptiveComplexity.SecondOrderBlockHom
import all DescriptiveComplexity.FixedPoint
import Mathlib.Data.Fintype.Card

/-!
# Direct existential second-order certificates for FO(LFP)

A least fixed point can be guessed and verified without translating the output
into the Horn fragment. Guess the fixed-point relations and a strict
derivation order on the tagged atoms. Check closure under headed rules and
that each proposed atom has a rule instance all of whose premises occur
strictly earlier. Finiteness makes the strict partial order well-founded.
The assignment in every valid certificate is the least fixed point, so the original
first-order output can be read there, including negated fixed-point atoms.

Both the assignment and the derivation order are relations in the same
existential block. The order on the input domain is independent and is
eliminated into this block by the existing order-elimination theorem.
-/

@[expose] public section

namespace DescriptiveComplexity.LFPDirect

open FirstOrder

open Language Structure

variable {B : SOBlock} {A α : Type} {L : Language.{0, 0}}

/-- One guessed relation for each original variable, and a comparison
relation for each ordered pair of variables. -/
private def certBlock (B : SOBlock) : SOBlock where
  ι := B.ι ⊕ (B.ι × B.ι)
  arity := Sum.elim B.arity fun ij => B.arity ij.1 + B.arity ij.2

/-- The proposed fixed point. -/
private def fixedAssign (σ : (certBlock B).Assignment A) : B.Assignment A :=
  fun i => σ (Sum.inl i)

/-- The proposed derivation order on tagged tuples. -/
private def orderRel (σ : (certBlock B).Assignment A) (p q : BAtom B A) : Prop :=
  σ (Sum.inr (p.1, q.1)) (Fin.append p.2 q.2)

/-- Encode an assignment and an arbitrary binary relation on its atom type. -/
private def mkAssign (ρ : B.Assignment A) (lt : BAtom B A → BAtom B A → Prop) :
    (certBlock B).Assignment A
  | Sum.inl i => ρ i
  | Sum.inr (i, j) => fun z =>
    lt ⟨i, fun t => z (Fin.castAdd (B.arity j) t)⟩
       ⟨j, fun t => z (Fin.natAdd (B.arity i) t)⟩

/-- The fixed-point part of an encoded witness is the supplied assignment. -/
private theorem fixedAssign_mkAssign (ρ : B.Assignment A) (lt : BAtom B A → BAtom B A → Prop) :
    fixedAssign (mkAssign ρ lt) = ρ :=
  rfl

/-- The comparison part of an encoded witness is the supplied relation. -/
private theorem orderRel_mkAssign (ρ : B.Assignment A) (lt : BAtom B A → BAtom B A → Prop) :
    orderRel (mkAssign ρ lt) = lt := by
  funext p q
  simp only [orderRel, mkAssign, Fin.append_left, Fin.append_right]

/-- Read an atom of the proposed fixed point. -/
private noncomputable def fixedAtom (i : B.ι) (x : Fin (B.arity i) → α) :
    (L.sum (certBlock B).lang).Formula α :=
  Relations.formula (L := L.sum (certBlock B).lang)
    (Sum.inr (varSym (certBlock B) (Sum.inl i))) fun t => Term.var (x t)

/-- Read a comparison of two atoms, possibly of different arities. -/
private noncomputable def earlierAtom (i j : B.ι) (x : Fin (B.arity i) → α)
    (y : Fin (B.arity j) → α) : (L.sum (certBlock B).lang).Formula α :=
  Relations.formula (L := L.sum (certBlock B).lang)
    (Sum.inr (varSym (certBlock B) (Sum.inr (i, j)))) fun t => Term.var (Fin.append x y t)

/-- Read a guard in the expanded vocabulary. -/
private noncomputable def guardF (φ : L.Formula α) : (L.sum (certBlock B).lang).Formula α :=
  LHom.sumInl.onFormula φ

/-- Read a sentence about the candidate fixed point, leaving the comparison
symbols unused. In particular, this transports the unrestricted output. -/
private noncomputable def outF (φ : (L.sum B.lang).Sentence) :
    (L.sum (certBlock B).lang).Sentence :=
  (LHom.sumMap (LHom.id L)
    (SOBlock.homLHom (B := B) (B' := certBlock B) Sum.inl (fun _ => rfl))).onSentence φ

variable [L.Structure A]

/-- The fixed-point symbols read the first part of the certificate. -/
private theorem realize_fixedAtom (σ : (certBlock B).Assignment A)
    (i : B.ι) (x : Fin (B.arity i) → α) (v : α → A) :
    @Formula.Realize _ A ((certBlock B).structure₁ (L := L) σ) _ (fixedAtom i x) v ↔
      fixedAssign σ i (fun t => v (x t)) :=
  Iff.rfl

/-- A comparison symbol tests the proposed order on the two evaluated atoms. -/
private theorem realize_earlierAtom (σ : (certBlock B).Assignment A)
    (i j : B.ι) (x : Fin (B.arity i) → α)
    (y : Fin (B.arity j) → α) (v : α → A) :
    @Formula.Realize _ A ((certBlock B).structure₁ (L := L) σ) _ (earlierAtom i j x y) v ↔
      orderRel σ ⟨i, fun t => v (x t)⟩ ⟨j, fun t => v (y t)⟩ := by
  have h : (fun t => v (Fin.append x y t)) =
      Fin.append (fun t => v (x t)) (fun t => v (y t)) := by
    funext t
    cases t using Fin.addCases <;> simp
  exact iff_of_eq (congrArg (σ (Sum.inr (i, j))) h)

/-- Expanding the structure does not change a guard. -/
private theorem realize_guardF (σ : (certBlock B).Assignment A)
    (φ : L.Formula α) (v : α → A) :
    @Formula.Realize _ A ((certBlock B).structure₁ (L := L) σ) _ (guardF φ) v ↔
      φ.Realize v := by
  let := (certBlock B).structure₁ (L := L) σ
  rw [guardF, LHom.realize_onFormula]

/-- Transporting a sentence reads precisely the proposed fixed point. -/
private theorem realize_outF (σ : (certBlock B).Assignment A)
    (φ : (L.sum B.lang).Sentence) :
    @Sentence.Realize _ A ((certBlock B).structure₁ (L := L) σ) (outF φ) ↔
      @Sentence.Realize _ A (B.structure₁ (L := L) (fixedAssign σ)) φ :=
  SOBlock.realize_homSentence (B := B) (B' := certBlock B) Sum.inl (fun _ => rfl) σ φ

end DescriptiveComplexity.LFPDirect

namespace DescriptiveComplexity.LFPDirect

open FirstOrder Language Structure

/-! ### Closure under the rules -/

section Closure

variable {L : Language.{0, 0}} {B : SOBlock} {k : ℕ}

/-- Every enabled rule adds its head to the guessed relation. A headless
clause derives nothing, so it contributes `⊤`, not a constraint. -/
private noncomputable def closedS (rules : List (HornClause (L.sum Language.order) B k)) :
    ((L.sum Language.order).sum B.lang).Sentence :=
  Formula.iInf fun i : Fin rules.length =>
    let c := rules.get i
    c.head.elim ⊤ fun a => Formula.iAlls (Fin k)
      (guardOutF c.guard ⟹ (Formula.iInf fun j : Fin c.body.length => atomF (c.body.get j)) ⟹
        atomF a)

private theorem realize_closedS {A : Type} [L.Structure A] [LinearOrder A]
    (ρ : B.Assignment A) (rules : List (HornClause (L.sum Language.order) B k)) :
    @Sentence.Realize ((L.sum Language.order).sum B.lang) A
        (@sumStructure _ _ A _ (B.structure ρ)) (closedS rules) ↔
      ∀ c ∈ rules, ∀ a : SOAtom B k, c.head = some a → ∀ v : Fin k → A,
        c.guard.Realize v → (∀ b ∈ c.body, b.Holds ρ v) → a.Holds ρ v := by
  let := B.structure ρ
  rw [closedS, Sentence.Realize, Formula.realize_iInf, List.forall_mem_iff_get]
  refine forall_congr' fun i => ?_
  dsimp only
  cases (rules.get i).head with
  | none => simp
  | some a =>
    simp only [Option.elim_some, Option.some.injEq, forall_eq', Formula.realize_iAlls,
      Formula.realize_imp, realize_guardOutF ρ, Formula.realize_iInf, List.forall_mem_iff_get,
      realize_atomF ρ, Sum.elim_inr]

end Closure

end DescriptiveComplexity.LFPDirect

namespace DescriptiveComplexity.LFPDirect

open FirstOrder Language

/-- The guessed precedence relation is irreflexive and transitive on *all*
atoms. The three tuple blocks are independent and can have different arities. -/
private noncomputable def orderS (L : Language.{0, 0}) (B : SOBlock) :
    (L.sum (certBlock B).lang).Sentence :=
  (Formula.iInf fun i : B.ι => Formula.iAlls (Fin (B.arity i))
    (∼(earlierAtom (B := B) i i Sum.inr Sum.inr))) ⊓
  (Formula.iInf fun i : B.ι => Formula.iAlls (Fin (B.arity i)) <|
    Formula.iInf fun j : B.ι => Formula.iAlls (Fin (B.arity j)) <|
    Formula.iInf fun k : B.ι => Formula.iAlls (Fin (B.arity k)) <|
      let V := ((Empty ⊕ Fin (B.arity i)) ⊕ Fin (B.arity j)) ⊕ Fin (B.arity k)
      let x : Fin (B.arity i) → V := fun t => .inl (.inl (.inr t))
      let y : Fin (B.arity j) → V := fun t => .inl (.inr t)
      let z : Fin (B.arity k) → V := Sum.inr
      earlierAtom (B := B) i j x y ⟹
        earlierAtom (B := B) j k y z ⟹ earlierAtom (B := B) i k x z)

variable {L : Language.{0, 0}} {B : SOBlock} {A : Type}

/-- The static conjunctions and tuple quantifiers range over exactly the
dependent sum of all atoms, without padding the tuples. -/
private theorem realize_orderS [L.Structure A] (σ : (certBlock B).Assignment A) :
    @Sentence.Realize _ A ((certBlock B).structure₁ (L := L) σ) (orderS L B) ↔
      (∀ q, ¬orderRel σ q q) ∧
      (∀ p q r, orderRel σ p q → orderRel σ q r → orderRel σ p r) := by
  simp only [orderS, Sentence.Realize, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_not, Formula.realize_imp, realize_earlierAtom σ,
    Sum.elim_inl, Sum.elim_inr, Sigma.forall]

/-- On finite structures the two first-order checks imply well-foundedness. -/
private theorem orderRel_wellFounded [Finite A] (σ : (certBlock B).Assignment A)
    (hirr : ∀ q, ¬orderRel σ q q)
    (htr : ∀ p q r, orderRel σ p q → orderRel σ q r → orderRel σ p r) :
    WellFounded (orderRel σ) := by
  have : IsTrans (BAtom B A) (orderRel σ) := ⟨htr⟩
  have : Std.Irrefl (orderRel σ) := ⟨hirr⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

end DescriptiveComplexity.LFPDirect

namespace DescriptiveComplexity.LFPDirect

open FirstOrder
open Language Structure

section Deriv

variable {L : Language.{0, 0}} {B : SOBlock} {k : ℕ} {α A : Type}

open Classical in
/-- The head is present and its whole instantiated tuple is the one queried.
The symbol check matters even when the two arities are equal, or both zero. -/
private noncomputable def matchHeadF (head : Option (SOAtom B k)) (i : B.ι)
    (x : Fin (B.arity i) → α) (y : Fin k → α) : L.Formula α :=
  head.elim ⊥ fun a =>
    if h : a.idx = i then
      Formula.iInf fun t : Fin (B.arity i) =>
        Term.equal (Term.var (x t))
          (Term.var (y (a.args (Fin.cast (congrArg B.arity h.symm) t))))
    else ⊥

private theorem realize_matchHeadF [L.Structure A] (head : Option (SOAtom B k))
    (i : B.ι) (x : Fin (B.arity i) → α) (y : Fin k → α) (w : α → A) :
    (matchHeadF (L := L) head i x y).Realize w ↔
      ∃ a : SOAtom B k, head = some a ∧
        (⟨i, fun t => w (x t)⟩ : BAtom B A) = ⟨a.idx, fun t => w (y (a.args t))⟩ := by
  classical
  cases head with
  | none => simp [matchHeadF]
  | some a =>
    by_cases h : a.idx = i
    · subst i
      simp [matchHeadF, Sigma.mk.injEq, funext_iff]
    · simp [matchHeadF, h, Sigma.mk.injEq, Ne.symm h]

/-- One rule supports the queried atom. A premise must be both in the
guessed relation and strictly earlier than the queried atom. -/
private noncomputable def supportF (c : HornClause L B k) (i : B.ι)
    (x : Fin (B.arity i) → α) : (L.sum (certBlock B).lang).Formula α :=
  Formula.iExs (Fin k)
    (matchHeadF c.head i (Sum.inl ∘ x) Sum.inr ⊓
      ((guardF c.guard).relabel Sum.inr ⊓ Formula.iInf fun r : Fin c.body.length =>
        let b := c.body.get r
        fixedAtom b.idx (Sum.inr ∘ b.args) ⊓
          earlierAtom b.idx i (Sum.inr ∘ b.args) (Sum.inl ∘ x)))

/-- Every guessed atom has a justification by one of the rules. -/
private noncomputable def derivF (rules : List (HornClause L B k)) :
    (L.sum (certBlock B).lang).Sentence :=
  Formula.iInf fun i : B.ι =>
    Formula.iAlls (Fin (B.arity i)) ((fixedAtom i Sum.inr).imp
      (Formula.iSup fun r : Fin rules.length => supportF (rules.get r) i Sum.inr))

variable [L.Structure A]

private theorem realize_supportF (σ : (certBlock B).Assignment A)
    (c : HornClause L B k) (i : B.ι) (x : Fin (B.arity i) → α) (w : α → A) :
    (@Formula.Realize _ A ((certBlock B).structure₁ (L := L) σ) _ (supportF c i x) w) ↔
      ∃ a : SOAtom B k, c.head = some a ∧ ∃ v : Fin k → A,
        (⟨i, fun t => w (x t)⟩ : BAtom B A) = ⟨a.idx, fun j => v (a.args j)⟩ ∧
        c.guard.Realize v ∧ ∀ b ∈ c.body,
          fixedAssign σ b.idx (fun j => v (b.args j)) ∧
            orderRel σ ⟨b.idx, fun j => v (b.args j)⟩ ⟨i, fun t => w (x t)⟩ := by
  let := (certBlock B).structure₁ (L := L) σ
  simp only [supportF, Formula.realize_iExs, Formula.realize_inf, realize_matchHeadF,
    Formula.realize_relabel, realize_guardF σ, Formula.realize_iInf, realize_fixedAtom σ,
    realize_earlierAtom σ, List.forall_mem_iff_get]
  exact ⟨fun ⟨v, ⟨a, ha, heq⟩, hg, hb⟩ => ⟨a, ha, v, heq, hg, hb⟩,
    fun ⟨a, ha, v, heq, hg, hb⟩ => ⟨v, ⟨a, ha, heq⟩, hg, hb⟩⟩

/-- This is precisely the derivability hypothesis of
`DescriptiveComplexity.LFPDef.holds_iff_of_certificate`. -/
private theorem realize_derivF (σ : (certBlock B).Assignment A) (rules : List (HornClause L B k)) :
    (@Sentence.Realize _ A ((certBlock B).structure₁ (L := L) σ) (derivF rules)) ↔
      ∀ q : BAtom B A, fixedAssign σ q.1 q.2 → ∃ c ∈ rules, ∃ a : SOAtom B k,
        c.head = some a ∧ ∃ v : Fin k → A, q = ⟨a.idx, fun j => v (a.args j)⟩ ∧
          c.guard.Realize v ∧ ∀ b ∈ c.body,
            fixedAssign σ b.idx (fun j => v (b.args j)) ∧
              orderRel σ ⟨b.idx, fun j => v (b.args j)⟩ q := by
  let := (certBlock B).structure₁ (L := L) σ
  simp only [Sentence.Realize, derivF, Formula.realize_iInf, Formula.realize_iAlls,
    Formula.realize_imp, realize_fixedAtom σ, Formula.realize_iSup, realize_supportF σ,
    List.exists_mem_iff_get]
  exact ⟨fun h q => h q.1 q.2, fun h i x => h ⟨i, x⟩⟩

end Deriv

end DescriptiveComplexity.LFPDirect

namespace DescriptiveComplexity

open FirstOrder Language Structure

namespace LFPDirect

variable {L : Language.{0, 0}}

private noncomputable def certS (d : LFPDef L) :
    ((L.sum Language.order).sum (certBlock d.B).lang).Sentence :=
  orderS (L.sum Language.order) d.B ⊓
    (derivF d.rules ⊓ outF (closedS d.rules ⊓ d.out))

private theorem holds_iff_certS (d : LFPDef L) (A : Type)
    [L.Structure A] [LinearOrder A] [Finite A] :
    d.Holds A ↔ SORealize (L.sum Language.order) A [certBlock d.B] (certS d) true := by
  change d.Holds A ↔ ∃ σ : (certBlock d.B).Assignment A,
    @Sentence.Realize _ A ((certBlock d.B).structure₁ (L := L.sum Language.order) σ) (certS d)
  simp only [certS, Sentence.realize_inf, realize_outF, realize_orderS, realize_derivF,
    realize_closedS]
  constructor
  · intro hd
    let lt (p q : BAtom d.B A) : Prop := depth d.rules p < depth d.rules q
    refine ⟨mkAssign (lfpAssign d.rules) lt, ?_⟩
    simp only [orderRel_mkAssign, fixedAssign_mkAssign]
    exact ⟨⟨fun _ => lt_irrefl _, fun _ _ _ => lt_trans⟩,
      fun _ hq => derives_step_of_depth hq,
      fun _ hc _ ha _ hg hb => Derives.rule hc ha hg hb, hd⟩
  · rintro ⟨σ, ⟨hirr, htrans⟩, hd, hc, hout⟩
    exact (d.holds_iff_of_certificate (orderRel_wellFounded σ hirr htrans) hc hd).mpr hout

end LFPDirect

/-- A direct existential second-order certificate for FO(LFP): guess a closed
assignment and a strict derivation order and verify well-founded support, then
check the original output at that assignment. This does not use the
translation to SO-Horn. -/
theorem LFPDefinable.sigmaSODefinable {L : Language.{0, 0}} [L.IsRelational]
    {P : DecisionProblem L} (h : LFPDefinable P) : SigmaSODefinable 1 P := by
  obtain ⟨d, hd⟩ := h
  refine sigmaSODefinable_of_orderPull [LFPDirect.certBlock d.B] rfl
    (LFPDirect.certS d) ?_
  intro A _ _ _
  constructor
  · intro hP
    let lo := finiteLinearOrder A
    let := lo
    exact ⟨lo, (LFPDirect.holds_iff_certS d A).mp ((hd A).mp hP)⟩
  · rintro ⟨lo, hcert⟩
    let := lo
    exact (hd A).mpr ((LFPDirect.holds_iff_certS d A).mpr hcert)

/-- FO(LFP)-definable problems lie in NP by a direct fixed-point certificate. -/
theorem LFPDefinable.mem_NP {L : Language.{0, 0}} [L.IsRelational]
    {P : DecisionProblem L} (h : LFPDefinable P) : P ∈ NP :=
  h.sigmaSODefinable

end DescriptiveComplexity
