/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.PartialParam
public import DescriptiveComplexity.Counting.FPSPACESupport
public import DescriptiveComplexity.Randomized.Inclusions
import DescriptiveComplexity.Exponential.Inclusions
import Mathlib.Algebra.BigOperators.Fin
import all DescriptiveComplexity.FixedPoint
import all DescriptiveComplexity.PSpaceCompl
import all DescriptiveComplexity.PSpaceBoolean
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.NormalForm

/-!
# Counting problems with a certificate checked in polynomial space

A counting problem is **certified** (`DescriptiveComplexity.CertDefinable`)
when its value at an ordered instance is read, by a function of FP, from the
instance expanded by a *certificate*, an assignment of a block of relation
variables which a problem of PSPACE checks; some certificate passes at every
instance, and every passing one gives the value. The problems of `#P` are
certified, the certificate being the count written in binary
(`DescriptiveComplexity.Counting.CertifiedSharpP`), and so is every problem
truth-table reducible to a certified one
(`DescriptiveComplexity.Counting.CertifiedClosure`).

This file proves that a certified problem is in FPSPACE
(`DescriptiveComplexity.CertDefinable.fpspaceDefinable`). The binary digits of
the output are relations of a least fixed point
(`DescriptiveComplexity.FPDefinable.digitDefinable`), so each digit of the
value is a question of PSPACE about the instance and a tuple of parameters:
some certificate passes and the digit relation holds at the tuple
(`DescriptiveComplexity.CertDef.digitProblem`). Such a question and its
complement are partial fixed points, which
`DescriptiveComplexity.StepDef.decideParam` runs at every tuple at once; the
value is then the sum of the place values of the positions whose gate is set,
a term of quantitative first-order logic read at the fixed point.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

open Function (IsFixedPt)

variable {L : Language.{0, 0}} [L.IsRelational]

/-- The ordered vocabulary expanded by a block of certificate variables. -/
abbrev certVocab (L : Language.{0, 0}) (B : SOBlock) : Language.{0, 0} :=
  (L.sum Language.order).sum B.lang

/-- **A certified counting problem**: a problem of PSPACE checks a certificate,
an assignment of a block over the ordered instance, and a problem of FP reads
the value off the instance and the certificate. -/
structure CertDef (E : CountingProblem L) : Type 1 where
  /-- The certificate variables. -/
  B : SOBlock
  /-- The check. -/
  chk : DecisionProblem (certVocab L B)
  /-- The output. -/
  out : CountingProblem (certVocab L B)
  /-- The check is in PSPACE. -/
  chk_mem : chk ∈ PSPACE
  /-- The output is in FP. -/
  out_mem : out ∈ FP
  /-- Some certificate passes. -/
  exists_cert : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A],
    ∃ ρ : B.Assignment A,
      @DecisionProblem.Holds _ _ chk A (B.structure₁ (L := L.sum Language.order) ρ)
  /-- Every passing certificate gives the value. -/
  correct : ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
    (ρ : B.Assignment A),
    @DecisionProblem.Holds _ _ chk A (B.structure₁ (L := L.sum Language.order) ρ) →
      @CountingProblem.Count _ _ out A (B.structure₁ (L := L.sum Language.order) ρ) = E A

/-- A counting problem is **certified** when it has a certificate. -/
def CertDefinable (E : CountingProblem L) : Prop :=
  Nonempty (CertDef E)

/-! ### The digits of the output, as problems of PSPACE -/

/-- The vocabulary of the digit questions: the ordered base with `ℓ` marks,
expanded by the certificate block. -/
abbrev digitVocab (L : Language.{0, 0}) (B : SOBlock) (ℓ : ℕ) : Language.{0, 0} :=
  (paramVocab L ℓ).sum B.lang

section Digits

variable {B : SOBlock} {ℓ : ℕ}

/-- The certificate vocabulary inside the digit vocabulary. -/
def certToDigit (B : SOBlock) (ℓ : ℕ) :
    certVocab L B →ᴸ digitVocab L B ℓ :=
  LHom.sumMap LHom.sumInl (LHom.id _)

/-- The ordered certificate vocabulary read in the digit vocabulary: the order
of the expansion becomes the order symbol of the base. -/
def certOrdToDigit (B : SOBlock) (ℓ : ℕ) :
    (certVocab L B).sum Language.order →ᴸ digitVocab L B ℓ where
  onFunction := fun {_} f => isEmptyElim f
  onRelation := fun {_} r =>
    match r with
    | Sum.inl (Sum.inl s) => Sum.inl (Sum.inl s)
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr r => Sum.inl (Sum.inl (Sum.inr r))

/-- The mark of a parameter, in the digit vocabulary. -/
def digitMarkSym (B : SOBlock) (ℓ : ℕ) (j : Fin ℓ) :
    (digitVocab L B ℓ).Relations 1 :=
  Sum.inl (Sum.inr (.mark j))

variable {A : Type} [L.Structure A] [LinearOrder A]

/-- The ordered instance with a certificate. -/
@[instance_reducible]
def certInst (ρ : B.Assignment A) : (certVocab L B).Structure A :=
  B.structure₁ (L := L.sum Language.order) ρ

/-- The instance of the digit vocabulary: the marks denote the parameters. -/
@[instance_reducible]
def digitInst (ρ : B.Assignment A) (c : Fin ℓ → A) : (digitVocab L B ℓ).Structure A :=
  @SOBlock.structure₁ (paramVocab L ℓ) B A (paramVocabStructure c) ρ

theorem certToDigit_isExpansionOn (ρ : B.Assignment A) (c : Fin ℓ → A) :
    @LHom.IsExpansionOn _ _ (certToDigit (L := L) B ℓ) A (certInst ρ) (digitInst ρ c) := by
  let := certInst (L := L) ρ
  let := digitInst (L := L) ρ c
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with f | f
    · exact isEmptyElim f
    · exact isEmptyElim f
  · intro n r x
    rcases r with r | r <;> rfl

theorem certOrdToDigit_isExpansionOn (ρ : B.Assignment A) (c : Fin ℓ → A) :
    @LHom.IsExpansionOn _ _ (certOrdToDigit (L := L) B ℓ) A
      (@sumOrderStructure (certVocab L B) A (certInst ρ) _) (digitInst ρ c) := by
  let := certInst (L := L) ρ
  let := digitInst (L := L) ρ c
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with (f | f) | f
    · exact isEmptyElim f
    · exact isEmptyElim f
    · exact isEmptyElim f
  · intro n r x
    rcases r with (r | r) | r <;> rfl

end Digits

namespace CertDef

variable {E : CountingProblem L} (cd : CertDef E) (d : DigitLFPDef (certVocab L cd.B))

/-- The rules of the digit definition, over the digit vocabulary: the order
they read is the order symbol of the base. -/
noncomputable def digitRules : List (HornClause (digitVocab L cd.B d.ℓ) d.B d.k) :=
  d.rules.map (HornClause.onLang (certOrdToDigit (L := L) cd.B d.ℓ))

/-- **The digit at the marked tuple**: the relation of the group holds, in the
least fixed point of the digit rules, at the tuple the marks denote. -/
def bitProblem (τ : Fin d.c) : DecisionProblem (digitVocab L cd.B d.ℓ) where
  Holds := fun A inst => ∃ p : Fin d.ℓ → A,
    (∀ j, @RelMap _ A inst 1 (digitMarkSym (L := L) cd.B d.ℓ j) ![p j]) ∧
      @lfpAssign _ d.B d.k A inst (cd.digitRules d) (d.bit τ)
        fun i => p (Fin.cast (d.arity_bit τ) i)
  iso_invariant := fun {M N} instM instN e => by
    constructor
    · rintro ⟨p, hp, hl⟩
      refine ⟨fun j => e (p j), fun j => ?_, ?_⟩
      · have h := (e.map_rel (digitMarkSym (L := L) cd.B d.ℓ j) ![p j]).mpr (hp j)
        refine (iff_of_eq (congrArg (@RelMap _ N instN 1 (digitMarkSym (L := L) cd.B d.ℓ j))
          ?_)).mp h
        funext i
        fin_cases i
        rfl
      · rw [lfpAssign_map e]
        change @lfpAssign _ d.B d.k M instM (cd.digitRules d) (d.bit τ)
          (fun i => e.symm (e (p (Fin.cast (d.arity_bit τ) i))))
        simpa using hl
    · rintro ⟨p, hp, hl⟩
      refine ⟨fun j => e.symm (p j), fun j => ?_, ?_⟩
      · have h := (e.symm.map_rel (digitMarkSym (L := L) cd.B d.ℓ j) ![p j]).mpr (hp j)
        refine (iff_of_eq (congrArg (@RelMap _ M instM 1 (digitMarkSym (L := L) cd.B d.ℓ j))
          ?_)).mp h
        funext i
        fin_cases i
        rfl
      · rw [lfpAssign_map e] at hl
        exact hl

/-- The check, read in the digit vocabulary. -/
def chkDigit : DecisionProblem (digitVocab L cd.B d.ℓ) :=
  cd.chk.reduct (certToDigit (L := L) cd.B d.ℓ)

/-- The check and the digit, together. -/
def chkBit (τ : Fin d.c) : DecisionProblem (digitVocab L cd.B d.ℓ) :=
  cd.chkDigit d ⊓ cd.bitProblem d τ

/-- **The digit of the output at the marked tuple**: some certificate passes
and the digit relation holds at the tuple. -/
def digitProblem (τ : Fin d.c) : DecisionProblem (paramVocab L d.ℓ) where
  Holds := fun A inst => ∃ ρ : cd.B.Assignment A,
    @DecisionProblem.Holds _ _ (cd.chkBit d τ) A
      (@SOBlock.structure₁ (paramVocab L d.ℓ) cd.B A inst ρ)
  iso_invariant := fun {M N} instM instN e => by
    let := instM
    let := instN
    constructor
    · rintro ⟨ρ, h⟩
      exact ⟨cd.B.mapAssign e.toEquiv ρ, (@DecisionProblem.iso_invariant _ _ (cd.chkBit d τ) M N
        (@SOBlock.structure₁ (paramVocab L d.ℓ) cd.B M instM ρ)
        (@SOBlock.structure₁ (paramVocab L d.ℓ) cd.B N instN (cd.B.mapAssign e.toEquiv ρ))
        (cd.B.extendEquiv e ρ)).mp h⟩
    · rintro ⟨ρ, h⟩
      exact ⟨cd.B.mapAssign e.symm.toEquiv ρ,
        (@DecisionProblem.iso_invariant _ _ (cd.chkBit d τ) N M
        (@SOBlock.structure₁ (paramVocab L d.ℓ) cd.B N instN ρ)
        (@SOBlock.structure₁ (paramVocab L d.ℓ) cd.B M instM (cd.B.mapAssign e.symm.toEquiv ρ))
        (cd.B.extendEquiv e.symm ρ)).mp h⟩

/-! ### The digit problems are in PSPACE -/

/-- The mark of a parameter, over the ordered digit vocabulary expanded by the
digit block. -/
def markSymO (j : Fin d.ℓ) :
    (((digitVocab L cd.B d.ℓ).sum Language.order).sum d.B.lang).Relations 1 :=
  Sum.inl (Sum.inl (digitMarkSym (L := L) cd.B d.ℓ j))

/-- The relation variable of a group of digits, over the same vocabulary. -/
def bitSymO (τ : Fin d.c) :
    (((digitVocab L cd.B d.ℓ).sum Language.order).sum d.B.lang).Relations d.ℓ :=
  Sum.inr ⟨d.bit τ, d.arity_bit τ⟩

/-- **The digit at the marked tuple, as a definition in FO(≤, LFP)**: the digit
rules, and the output “the group's relation holds at the marked tuple”. -/
noncomputable def bitDef (τ : Fin d.c) : LFPDef (digitVocab L cd.B d.ℓ) where
  B := d.B
  k := d.k
  rules := (cd.digitRules d).map (HornClause.onLang LHom.sumInl)
  out := Formula.iExs (Fin d.ℓ)
    (Formula.iInf (fun j => Relations.formula (cd.markSymO d j) ![Term.var (Sum.inr j)]) ⊓
      Relations.formula (cd.bitSymO d τ) fun i => Term.var (Sum.inr i))

theorem holds_bitDef (τ : Fin d.c) (A : Type) [(digitVocab L cd.B d.ℓ).Structure A]
    [LinearOrder A] : (cd.bitDef d τ).Holds A ↔ cd.bitProblem d τ A := by
  have hexp : (LHom.sumInl : digitVocab L cd.B d.ℓ →ᴸ
      (digitVocab L cd.B d.ℓ).sum Language.order).IsExpansionOn A :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hl : lfpAssign (A := A) (cd.bitDef d τ).rules = lfpAssign (cd.digitRules d) :=
    @lfpAssign_onLang _ _ _ _ A _ _ (LHom.sumInl : digitVocab L cd.B d.ℓ →ᴸ
      (digitVocab L cd.B d.ℓ).sum Language.order) hexp (cd.digitRules d)
  let inst : (((digitVocab L cd.B d.ℓ).sum Language.order).sum d.B.lang).Structure A :=
    d.B.structure₁ (L := (digitVocab L cd.B d.ℓ).sum Language.order)
      (lfpAssign (cd.bitDef d τ).rules)
  change @Formula.Realize _ A inst _ (Formula.iExs (Fin d.ℓ)
    (Formula.iInf (fun j => Relations.formula (cd.markSymO d j) ![Term.var (Sum.inr j)]) ⊓
      Relations.formula (cd.bitSymO d τ) fun i => Term.var (Sum.inr i))) default ↔ _
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hm, hb⟩ := Formula.realize_inf.mp hp
    rw [Formula.realize_iInf] at hm
    refine ⟨p, fun j => ?_, ?_⟩
    · have h := Formula.realize_rel.mp (hm j)
      exact (iff_of_eq (congrArg (@RelMap _ A _ 1 (digitMarkSym (L := L) cd.B d.ℓ j))
        (funext fun i => by fin_cases i; rfl))).mp h
    · have h := Formula.realize_rel.mp hb
      change lfpAssign (cd.bitDef d τ).rules (d.bit τ) _ at h
      rw [hl] at h
      exact h
  · rintro ⟨p, hm, hb⟩
    refine ⟨p, Formula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · rw [Formula.realize_iInf]
      intro j
      refine Formula.realize_rel.mpr ?_
      exact (iff_of_eq (congrArg (@RelMap _ A _ 1 (digitMarkSym (L := L) cd.B d.ℓ j))
        (funext fun i => by fin_cases i; rfl))).mpr (hm j)
    · refine Formula.realize_rel.mpr ?_
      change lfpAssign (cd.bitDef d τ).rules (d.bit τ) _
      rw [hl]
      exact hb

theorem bitProblem_mem_PTIME (τ : Fin d.c) : cd.bitProblem d τ ∈ PTIME :=
  (lfpDefinable_iff_mem_PTIME _).mp
    ⟨cd.bitDef d τ, fun A _ _ _ _ => (cd.holds_bitDef d τ A).symm⟩

theorem chkBit_mem_PSPACE (τ : Fin d.c) : cd.chkBit d τ ∈ PSPACE :=
  mem_PSPACE_of_and (DecisionProblem.reduct_mem _ cd.chk_mem)
    (PTIME_subset_PSPACE (cd.bitProblem_mem_PTIME d τ)) fun _ _ _ => Iff.rfl

/-- **The digit of the output at the marked tuple is a question of PSPACE.** -/
theorem digitProblem_mem_PSPACE (τ : Fin d.c) : cd.digitProblem d τ ∈ PSPACE :=
  SOTCDefinable.exBlock (cd.chkBit_mem_PSPACE d τ) fun _ _ _ _ => Iff.rfl

/-- **What the digit problem says at an instance whose marks denote `c`**: some
certificate passes, and the digit relation of the output holds at `c`. -/
theorem digitProblem_iff (τ : Fin d.c) (A : Type) [L.Structure A] [LinearOrder A]
    (c : Fin d.ℓ → A) :
    @DecisionProblem.Holds _ _ (cd.digitProblem d τ) A (paramVocabStructure c) ↔
      ∃ ρ : cd.B.Assignment A,
        @DecisionProblem.Holds _ _ cd.chk A (certInst ρ) ∧
          @lfpAssign _ d.B d.k A (@sumOrderStructure (certVocab L cd.B) A (certInst ρ) _) d.rules
            (d.bit τ) fun i => c (Fin.cast (d.arity_bit τ) i) := by
  refine exists_congr fun ρ => ?_
  change (@DecisionProblem.Holds _ _ (cd.chkDigit d) A (digitInst ρ c) ∧
    @DecisionProblem.Holds _ _ (cd.bitProblem d τ) A (digitInst ρ c)) ↔ _
  refine and_congr ?_ ?_
  · exact @DecisionProblem.reduct_iff _ _ _ _ (certToDigit (L := L) cd.B d.ℓ) cd.chk A
      (certInst ρ) (digitInst ρ c) (certToDigit_isExpansionOn ρ c)
  · have hl : @lfpAssign _ d.B d.k A (digitInst ρ c) (cd.digitRules d) =
        @lfpAssign _ d.B d.k A (@sumOrderStructure (certVocab L cd.B) A (certInst ρ) _)
          d.rules :=
      @lfpAssign_onLang _ _ _ _ A (@sumOrderStructure (certVocab L cd.B) A (certInst ρ) _)
        (digitInst ρ c) (certOrdToDigit (L := L) cd.B d.ℓ) (certOrdToDigit_isExpansionOn ρ c)
        d.rules
    change (∃ p : Fin d.ℓ → A,
      (∀ j, @RelMap _ A (digitInst ρ c) 1 (digitMarkSym (L := L) cd.B d.ℓ j) ![p j]) ∧
        @lfpAssign _ d.B d.k A (digitInst ρ c) (cd.digitRules d) (d.bit τ)
          fun i => p (Fin.cast (d.arity_bit τ) i)) ↔ _
    rw [hl]
    constructor
    · rintro ⟨p, hp, hb⟩
      have hpc : p = c := funext fun j => hp j
      rw [hpc] at hb
      exact hb
    · intro hb
      exact ⟨c, fun _ => rfl, hb⟩

end CertDef

/-! ### A family of inductions side by side -/

namespace StepDef

variable {L : Language.{0, 0}}

/-- **A family of inductions run side by side**, by nested products. -/
noncomputable def famProd : ∀ {c : ℕ}, (Fin c → StepDef L) → StepDef L
  | 0, _ => ⟨SOBlock.trivial, fun i => i.elim, ⊤⟩
  | _ + 1, ds => (ds 0).prod (famProd fun i => ds i.succ)

/-- The component of an assignment of the family's block. -/
def famSlice : ∀ {c : ℕ} (ds : Fin c → StepDef L) (j : Fin c) {A : Type},
    (famProd ds).B.Assignment A → (ds j).B.Assignment A
  | _ + 1, ds, j, A, σ =>
    Fin.cases (motive := fun j => (ds j).B.Assignment A) (fun i => σ (Sum.inl i))
      (fun j' => famSlice (fun i => ds i.succ) j' fun i => σ (Sum.inr i)) j

/-- A relation variable of a member of the family, as one of the family's
block. -/
def famSym : ∀ {c : ℕ} (ds : Fin c → StepDef L) (j : Fin c) {m : ℕ},
    (ds j).B.lang.Relations m → (famProd ds).B.lang.Relations m
  | _ + 1, ds, j, m, r =>
    Fin.cases (motive := fun j => (ds j).B.lang.Relations m → (famProd ds).B.lang.Relations m)
      (fun r => ⟨Sum.inl r.val, r.property⟩)
      (fun j' r => ⟨Sum.inr (famSym (fun i => ds i.succ) j' r).val,
        (famSym (fun i => ds i.succ) j' r).property⟩) j r

variable {A : Type}

/-- Reading a member's variable through the family's block is reading it at
the member's slice. -/
theorem relMap_famSym : ∀ {c : ℕ} (ds : Fin c → StepDef L) (j : Fin c)
    (σ : (famProd ds).B.Assignment A) {m : ℕ} (r : (ds j).B.lang.Relations m) (x : Fin m → A),
    (@RelMap _ A ((famProd ds).B.structure σ) m (famSym ds j r) x ↔
      @RelMap _ A ((ds j).B.structure (famSlice ds j σ)) m r x)
  | _ + 1, ds, j, σ, m, r, x => by
    cases j using Fin.cases with
    | zero => exact Iff.rfl
    | succ j' => exact relMap_famSym (fun i => ds i.succ) j' (fun i => σ (Sum.inr i)) r x

variable [L.Structure A]

/-- The slices of the stages of the family are the stages of its members. -/
theorem famSlice_partStage : ∀ {c : ℕ} (ds : Fin c → StepDef L) (j : Fin c) (n : ℕ),
    famSlice ds j ((famProd ds).partStage A n) = (ds j).partStage A n
  | _ + 1, ds, j, n => by
    have hp := partStage_prod (ds 0) (famProd fun i => ds i.succ) A n
    cases j using Fin.cases with
    | zero =>
      change (fun i => ((ds 0).prod (famProd fun i => ds i.succ)).partStage A n (Sum.inl i)) = _
      rw [hp]
      rfl
    | succ j' =>
      change famSlice (fun i => ds i.succ) j'
        (fun i => ((ds 0).prod (famProd fun i => ds i.succ)).partStage A n (Sum.inr i)) = _
      rw [hp]
      exact famSlice_partStage (fun i => ds i.succ) j' n

/-- An assignment of a merged block is the merge of its two halves. -/
private theorem consAssign_eta {B M : SOBlock} (σ : (SOBlock.cons B M).Assignment A) :
    consAssign (fun i => σ (Sum.inl i)) (fun i => σ (Sum.inr i)) = σ := by
  funext i
  rcases i with i | i <;> rfl

/-- The slice of a fixed point of the family is a fixed point of the member. -/
theorem isFixedPt_famSlice : ∀ {c : ℕ} (ds : Fin c → StepDef L) (j : Fin c)
    (σ : (famProd ds).B.Assignment A), IsFixedPt (famProd ds).next σ →
      IsFixedPt (ds j).next (famSlice ds j σ)
  | _ + 1, ds, j, σ, h => by
    obtain ⟨ρ, μ, rfl⟩ : ∃ (ρ : (ds 0).B.Assignment A)
        (μ : (famProd fun i => ds i.succ).B.Assignment A), σ = consAssign ρ μ :=
      ⟨_, _, (consAssign_eta σ).symm⟩
    change IsFixedPt ((ds 0).prod (famProd fun i => ds i.succ)).next (consAssign ρ μ) at h
    rw [isFixedPt_prod] at h
    cases j using Fin.cases with
    | zero => exact h.1
    | succ j' => exact isFixedPt_famSlice (fun i => ds i.succ) j' μ h.2

/-- **The family converges when every member does.** -/
theorem famProd_converges : ∀ {c : ℕ} (ds : Fin c → StepDef L),
    (∀ j, (ds j).PFPConverges A) → (famProd ds).PFPConverges A
  | 0, _, _ => ⟨0, funext fun i => i.elim⟩
  | _ + 1, ds, h => by
    obtain ⟨n₁, h₁⟩ := h 0
    obtain ⟨n₂, h₂⟩ := famProd_converges (fun i => ds i.succ) fun j => h j.succ
    refine ⟨max n₁ n₂, ?_⟩
    have e₁ : (ds 0).partStage A (max n₁ n₂) = (ds 0).partStage A n₁ :=
      iterate_eq_of_isFixedPt h₁ (le_max_left _ _)
    have e₂ : (famProd fun i => ds i.succ).partStage A (max n₁ n₂) =
        (famProd fun i => ds i.succ).partStage A n₂ :=
      iterate_eq_of_isFixedPt h₂ (le_max_right _ _)
    change IsFixedPt ((ds 0).prod (famProd fun i => ds i.succ)).next
      (((ds 0).prod (famProd fun i => ds i.succ)).partStage A (max n₁ n₂))
    rw [partStage_prod, e₁, e₂]
    exact (isFixedPt_prod _ _ _ _).mpr ⟨h₁, h₂⟩

/-- **The slice of the value of the family is the value of the member**, when
every member converges. -/
theorem famSlice_pfpValue {c : ℕ} (ds : Fin c → StepDef L) (h : ∀ j, (ds j).PFPConverges A)
    (j : Fin c) : famSlice ds j ((famProd ds).pfpValue A) = (ds j).pfpValue A := by
  obtain ⟨M, hM⟩ := famProd_converges ds h
  have hj := isFixedPt_famSlice ds j _ hM
  rw [famSlice_partStage] at hj
  rw [(famProd ds).pfpValue_eq_of_isFixedPt A hM, famSlice_partStage,
    (ds j).pfpValue_eq_of_isFixedPt A hj]

end StepDef

/-! ### A certified problem is in FPSPACE -/

/-- The sum of a list of terms. -/
def QTerm.listSum {N : Language.{0, 0}} {α : Type} : List (QTerm N α) → QTerm N α
  | [] => .const 0
  | t :: l => .add t (listSum l)

theorem QTerm.eval_listSum {N : Language.{0, 0}} {α : Type} {A : Type} [N.Structure A]
    (l : List (QTerm N α)) (v : α → A) :
    (QTerm.listSum l).eval v = (l.map fun t => t.eval v).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [QTerm.listSum, QTerm.eval, ih, List.map_cons, List.sum_cons]

namespace CertDef

variable {E : CountingProblem L}

/-- **A certified problem is in FPSPACE.** Each digit of the value is a question
of PSPACE about the instance and a tuple of parameters
(`DescriptiveComplexity.CertDef.digitProblem`); the questions and their
complements are partial fixed points, run at every tuple at once
(`DescriptiveComplexity.StepDef.decideParam`), one family member per group of
digits; and the value is read off the gates by a term of quantitative
first-order logic. -/
theorem fpspaceDefinable (cd : CertDef E) : FPSPACEDefinable E := by
  classical
  obtain ⟨d, hd⟩ := FPDefinable.digitDefinable cd.out_mem
  have hQ : ∀ τ : Fin d.c, PFPDefinable (cd.digitProblem d τ) := fun τ =>
    (pfpDefinable_iff_mem_PSPACE _).mpr (cd.digitProblem_mem_PSPACE d τ)
  have hQ' : ∀ τ : Fin d.c, PFPDefinable (cd.digitProblem d τ)ᶜ := fun τ =>
    (pfpDefinable_iff_mem_PSPACE _).mpr
      ((mem_PSPACE_compl_iff _).mpr (cd.digitProblem_mem_PSPACE d τ))
  choose dd hdd using hQ
  choose dd' hdd' using hQ'
  let ds : Fin d.c → StepDef (L.sum Language.order) := fun τ => (dd τ).decideParam (dd' τ)
  let accF : ∀ τ : Fin d.c,
      ((L.sum Language.order).sum (StepDef.famProd ds).B.lang).Formula (Empty ⊕ Fin d.ℓ) :=
    fun τ => Relations.formula (Sum.inr (StepDef.famSym ds τ
      (⟨Sum.inr true, rfl⟩ : (ds τ).B.lang.Relations d.ℓ))) fun j => Term.var (Sum.inr j)
  let t : QTerm ((L.sum Language.order).sum (StepDef.famProd ds).B.lang) Empty :=
    QTerm.listSum (List.ofFn fun τ : Fin d.c =>
      QTerm.mul (QTerm.prod d.ℓ (QTerm.const (2 ^ (τ : ℕ))))
      (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ
        (L.sum Language.order).sum (StepDef.famProd ds).B.lang) (accF τ)))
  refine ⟨⟨StepDef.famProd ds, QSOTerm.fo t⟩, fun A _ _ _ _ => ?_⟩
  -- the gates record the digits
  have hdec : ∀ τ, StepDef.ParamDecides (dd τ) (dd' τ) A fun c =>
      @DecisionProblem.Holds _ _ (cd.digitProblem d τ) A (paramVocabStructure c) := fun τ =>
    ⟨fun c => (@hdd τ A (paramVocabStructure c) _ _ _).symm,
      fun c => (@hdd' τ A (paramVocabStructure c) _ _ _).symm⟩
  have hspec := fun τ => StepDef.decideParam_spec (hdec τ)
  have hslice : ∀ τ, StepDef.famSlice ds τ ((StepDef.famProd ds).pfpValue A) =
      (ds τ).pfpValue A :=
    StepDef.famSlice_pfpValue ds fun τ => (hspec τ).1
  -- a passing certificate, and the digits of the value
  obtain ⟨ρ₀, hρ₀⟩ := cd.exists_cert A
  have hval : ∀ ρ : cd.B.Assignment A,
      @DecisionProblem.Holds _ _ cd.chk A (certInst ρ) →
        @DigitLFPDef.value _ d A (certInst ρ) _ = E A := fun ρ hρ =>
    (@hd A (certInst ρ) _ _ _).symm.trans (cd.correct A ρ hρ)
  have hbits : ∀ ρ : cd.B.Assignment A, @DecisionProblem.Holds _ _ cd.chk A (certInst ρ) →
      E A < 2 ^ Nat.card (Fin d.c ×ₗ Lex (Fin d.ℓ → A)) ∧
        ∀ q, bitsOf (E A) q ↔ @DigitLFPDef.Holds _ d A (certInst ρ) _ q := fun ρ hρ => by
    have h := finsum_place_spec (P := Fin d.c ×ₗ Lex (Fin d.ℓ → A))
      (@DigitLFPDef.Holds _ d A (certInst ρ) _)
    rw [← hval ρ hρ]
    exact h
  have hdig : ∀ (τ : Fin d.c) (p : Fin d.ℓ → A),
      decAcc ((ds τ).pfpValue A) p ↔ bitsOf (E A) (toLex (τ, toLex p)) := by
    intro τ p
    rw [(hspec τ).2 p, cd.digitProblem_iff d τ A p]
    constructor
    · rintro ⟨ρ, hρ, hl⟩
      exact ((hbits ρ hρ).2 _).mpr hl
    · intro h
      exact ⟨ρ₀, hρ₀, ((hbits ρ₀ hρ₀).2 _).mp h⟩
  -- the value of the term
  let σ := (StepDef.famProd ds).pfpValue A
  let inst : ((L.sum Language.order).sum (StepDef.famProd ds).B.lang).Structure A :=
    (StepDef.famProd ds).B.structure₁ (L := L.sum Language.order) σ
  have hacc : ∀ (τ : Fin d.c) (p : Fin d.ℓ → A),
      @Formula.Realize _ A inst _ (accF τ) (Sum.elim default p) ↔
        decAcc ((ds τ).pfpValue A) p := by
    intro τ p
    refine Formula.realize_rel.trans ?_
    refine (StepDef.relMap_famSym ds τ σ _ _).trans ?_
    rw [hslice τ]
    exact Iff.rfl
  let V : Fin d.c → ℕ := fun τ =>
    ∑ᶠ p : Lex (Fin d.ℓ → A), if decAcc ((ds τ).pfpValue A) (ofLex p) then 2 ^ orank p else 0
  have hV : ∀ τ, V τ < 2 ^ Nat.card (Lex (Fin d.ℓ → A)) ∧
      ∀ p, bitsOf (V τ) p ↔ decAcc ((ds τ).pfpValue A) (ofLex p) := fun τ =>
    finsum_place_spec (P := Lex (Fin d.ℓ → A)) fun p => decAcc ((ds τ).pfpValue A) (ofLex p)
  have hread : ∀ τ, @QTerm.eval _ A inst _ (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ
      (L.sum Language.order).sum (StepDef.famProd ds).B.lang) (accF τ)) default = V τ := by
    intro τ
    refine Digits.eval_readT (K := L) _ _ (default : Empty → A) (fun p => ?_) (hV τ).1
    exact (hacc τ p).trans ((hV τ).2 (toLex p)).symm
  have hpow : ∀ τ : Fin d.c, @QTerm.eval _ A inst _
      (QTerm.prod d.ℓ (QTerm.const (2 ^ (τ : ℕ)))) (default : Empty → A) =
        2 ^ ((τ : ℕ) * Nat.card (Lex (Fin d.ℓ → A))) := by
    intro τ
    let := Fintype.ofFinite A
    change ∏ᶠ _ : Fin d.ℓ → A, 2 ^ (τ : ℕ) = 2 ^ ((τ : ℕ) * Nat.card (Fin d.ℓ → A))
    rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ, ← pow_mul,
      Nat.card_eq_fintype_card]
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (Lex (Fin d.ℓ → A))
  let := Fintype.ofFinite (Fin d.c ×ₗ Lex (Fin d.ℓ → A))
  have hterm : ∀ τ : Fin d.c, @QTerm.eval _ A inst _
      (QTerm.mul (QTerm.prod d.ℓ (QTerm.const (2 ^ (τ : ℕ))))
        (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ
          (L.sum Language.order).sum (StepDef.famProd ds).B.lang) (accF τ))) default =
        2 ^ ((τ : ℕ) * Nat.card (Lex (Fin d.ℓ → A))) * V τ := by
    intro τ
    change @QTerm.eval _ A inst _ (QTerm.prod d.ℓ (QTerm.const (2 ^ (τ : ℕ))))
      (default : Empty → A) *
      @QTerm.eval _ A inst _ (Digits.readT LHom.sumInl (accF τ)) default = _
    rw [hpow, hread]
  have hdig' : ∀ (τ : Fin d.c) (p : Lex (Fin d.ℓ → A)),
      decAcc ((ds τ).pfpValue A) (ofLex p) ↔ bitsOf (E A) (toLex (τ, p)) :=
    fun τ p => hdig τ (ofLex p)
  -- assemble
  change E A = @QTerm.eval _ A inst _ (QTerm.listSum (List.ofFn fun τ : Fin d.c =>
    QTerm.mul (QTerm.prod d.ℓ (QTerm.const (2 ^ (τ : ℕ))))
      (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ
        (L.sum Language.order).sum (StepDef.famProd ds).B.lang) (accF τ)))) default
  rw [QTerm.eval_listSum, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, hterm]
  have hEA := (hbits ρ₀ hρ₀).1
  rw [← finsum_bitsOf hEA, finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv (toLex : Fin d.c × Lex (Fin d.ℓ → A) ≃ Fin d.c ×ₗ Lex (Fin d.ℓ → A))
      (fun x => if bitsOf (E A) (toLex x) then 2 ^ orank (toLex x) else 0) _ fun _ => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [V, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [orank_prodLex, orank_fin, pow_add, ← hdig' τ p]
  split_ifs <;> simp

end CertDef

/-- **A certified problem is in FPSPACE.** -/
theorem CertDefinable.fpspaceDefinable {E : CountingProblem L} (h : CertDefinable E) :
    FPSPACEDefinable E :=
  h.some.fpspaceDefinable

end DescriptiveComplexity
