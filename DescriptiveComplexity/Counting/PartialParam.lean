/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.TruthTableFP
public import DescriptiveComplexity.PSpaceBoolean
public import DescriptiveComplexity.Numbers.BinRel
import all DescriptiveComplexity.FixedPointStep
import all DescriptiveComplexity.Padding

/-!
# A partial fixed point, run at every tuple of parameters at once

A problem of PSPACE over a vocabulary with `k` marks, each holding of one
element, is decided by a partial fixed point in the instance where the marks
denote a tuple. This file runs that fixed point **at every tuple at once**:
every relation variable takes the tuple as `k` more arguments, the marks become
equalities with the parameters
(`DescriptiveComplexity.paramLiftK`), and the stages of the parametrized
iteration hold the stages of all the instances side by side
(`DescriptiveComplexity.StepDef.partStage_paramK`), as
`DescriptiveComplexity.StepDef.inflStage_param` does for one parameter and an
inflationary iteration.

A partial iteration adds one difficulty: it may diverge, and the parallel
iteration diverges as soon as one instance does. The construction of
`DescriptiveComplexity.StepDef.decideParam` therefore runs two definitions side
by side, one for the problem and one for its complement, and **freezes** the
run at a tuple once either has reached a stable stage satisfying its output.
Exactly one of them does at every tuple, so the composite always converges, and
a relation variable of arity `k` then records the answer
(`DescriptiveComplexity.StepDef.decideParam_spec`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

open Function (IsFixedPt)

variable {L : Language.{0, 0}} [L.IsRelational] {k : ℕ}

/-! ### The order symbol is a linear order -/

section OrdLin

variable (L)

/-- The order symbol of an ordered expansion. -/
def ordLeSym : (L.sum Language.order).Relations 2 := Sum.inr .le

/-- "The order symbol is a linear order", as a sentence over an ordered
expansion: reflexive, transitive, antisymmetric, total. -/
noncomputable def ordLinS : (L.sum Language.order).Sentence :=
  letI le := ordLeSym L
  Formula.iAlls (Fin 1) (le.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))) ⊓
    (Formula.iAlls (Fin 3)
      ((le.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊓
        le.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))) ⟹
        le.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))) ⊓
    (Formula.iAlls (Fin 2)
      ((le.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊓
        le.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))) ⟹
        Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⊓
    Formula.iAlls (Fin 2)
      (le.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊔
        le.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0)))))

variable {L}

/-- The relation the order symbol denotes. -/
def ordSymRel (A : Type) [inst : (L.sum Language.order).Structure A] (a b : A) : Prop :=
  @RelMap _ A inst 2 (ordLeSym L) ![a, b]

omit [L.IsRelational] in
theorem realize_ordLinS (A : Type) [(L.sum Language.order).Structure A] :
    A ⊨ ordLinS L ↔ IsLinOrd (ordSymRel (L := L) A) := by
  simp only [ordLinS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, IsLinOrd, ordSymRel]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun a => h1 ![a], fun a b c hab hbc => h2 ![a, b, c] ⟨hab, hbc⟩,
      fun a b hab hba => h3 ![a, b] ⟨hab, hba⟩, fun a b => h4 ![a, b]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun x => h1 (x 0), fun x h => h2 _ _ _ h.1 h.2, fun x h => h3 _ _ h.1 h.2,
      fun x => h4 (x 0) (x 1)⟩

omit [L.IsRelational] in
/-- At an ordered structure, the order symbol is the order. -/
theorem isLinOrd_sumOrderStructure (A : Type) [L.Structure A] [LinearOrder A] :
    IsLinOrd (ordSymRel (L := L) A) :=
  ⟨fun a => le_refl a, fun _ _ _ => le_trans, fun _ _ => le_antisymm, le_total⟩

end OrdLin

/-! ### An assignment with parameters, read at a tuple -/

/-- A relation variable of the block, read at the block with `k` more
arguments. -/
def SOBlock.paramSymK (B : SOBlock) (k : ℕ) {m : ℕ} (r : B.lang.Relations m) :
    (B.param k).lang.Relations (m + k) :=
  ⟨r.val, congrArg (· + k) r.property⟩

/-- An assignment of the block with parameters, read at a tuple of
parameters. -/
def SOBlock.atParams (B : SOBlock) {A : Type} (ρ : (B.param k).Assignment A) (c : Fin k → A) :
    B.Assignment A :=
  fun i x => ρ i (Fin.append x c)

theorem SOBlock.atParams_bot (B : SOBlock) (A : Type) (c : Fin k → A) :
    B.atParams ((B.param k).botAssign A) c = B.botAssign A :=
  rfl

/-- **Reading a parametrized relation variable**: the extended variable at a
tuple ending with the parameters is the original variable, read at the
assignment taken at those parameters. -/
theorem SOBlock.relMap_paramSymK (B : SOBlock) {A : Type} (ρ : (B.param k).Assignment A)
    (c : Fin k → A) {m : ℕ} (b : B.lang.Relations m) (w : Fin (m + k) → A)
    (hw : ∀ j, w (Fin.natAdd m j) = c j) :
    (@RelMap (B.param k).lang A ((B.param k).structure ρ) (m + k) (B.paramSymK k b) w ↔
      @RelMap B.lang A (B.structure (B.atParams ρ c)) m b fun i => w (Fin.castAdd k i)) := by
  have hvec : (fun j => w (Fin.cast (congrArg (· + k) b.property) j)) =
      Fin.append (fun j => w (Fin.castAdd k (Fin.cast b.property j))) c := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      exact congrArg w (Fin.ext rfl)
    · rw [Fin.append_right, ← hw j]
      exact congrArg w (Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, b.property]))
  exact iff_of_eq (congrArg (ρ b.val) hvec)

/-! ### The parameter substitution -/

section Lift

variable (B : SOBlock) {α : Type} (p : Fin k → α)

/-- A term of the marked vocabulary, read in the parametrized one: over
relational vocabularies a term is a variable. -/
def paramTermK {β : Type} :
    (((paramVocab L k).sum Language.order).sum B.lang).Term β →
      ((L.sum Language.order).sum (B.param k).lang).Term β
  | .var x => .var x
  | .func f _ => isEmptyElim f

/-- **The parameter substitution**: a mark becomes “equal to its parameter”,
every fixed-point variable takes the parameters as further arguments, and
everything else is left alone, the universe being unchanged. -/
def paramLiftK :
    ∀ {n : ℕ}, (((paramVocab L k).sum Language.order).sum B.lang).BoundedFormula α n →
      ((L.sum Language.order).sum (B.param k).lang).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (paramTermK B t₁) (paramTermK B t₂)
  | _, .rel r ts =>
    match r with
    | Sum.inl (Sum.inl (Sum.inl s)) => .rel (Sum.inl s) fun i => paramTermK B (ts i)
    | Sum.inl (Sum.inl (Sum.inr (.mark j))) =>
        .equal (paramTermK B (ts 0)) (Term.var (Sum.inl (p j)))
    | Sum.inl (Sum.inr .le) => .rel (Sum.inl (Sum.inr .le)) fun i => paramTermK B (ts i)
    | Sum.inr b =>
        .rel (Sum.inr (B.paramSymK k b))
          (Fin.append (fun i => paramTermK B (ts i)) fun j => Term.var (Sum.inl (p j)))
  | _, .imp φ ψ => .imp (paramLiftK φ) (paramLiftK ψ)
  | _, .all φ => .all (paramLiftK φ)

variable {B p}

variable {A : Type} [L.Structure A] [LinearOrder A]

/-- The ordered instance in which the marks denote `c`. -/
@[instance_reducible]
def paramInst (c : Fin k → A) :
    ((paramVocab L k).sum Language.order).Structure A :=
  @sumOrderStructure (paramVocab L k) A (paramVocabStructure c) _

private theorem realize_paramTermK {β : Type} (ρ : (B.param k).Assignment A) (c : Fin k → A)
    (v : β → A) (t : (((paramVocab L k).sum Language.order).sum B.lang).Term β) :
    letI := ((B.param k).structure₁ (L := L.sum Language.order) ρ)
    letI := @SOBlock.structure₁ ((paramVocab L k).sum Language.order) B A (paramInst (L := L) c)
      (B.atParams ρ c)
    (paramTermK B t).realize v = t.realize v := by
  match t with
  | .var _ => rfl
  | .func f _ => exact isEmptyElim f

/-- **The parameter substitution is correct**: read at an assignment of the
extended block, the substituted formula says what the original said in the
instance whose marks are the parameters, at that assignment read at the
parameters. -/
theorem realize_paramLiftK (ρ : (B.param k).Assignment A) (v : α → A) :
    ∀ {n : ℕ} (φ : (((paramVocab L k).sum Language.order).sum B.lang).BoundedFormula α n)
      (xs : Fin n → A),
      letI := ((B.param k).structure₁ (L := L.sum Language.order) ρ)
      letI := @SOBlock.structure₁ ((paramVocab L k).sum Language.order) B A
        (paramInst (L := L) fun j => v (p j)) (B.atParams ρ fun j => v (p j))
      ((paramLiftK B p φ).Realize v xs ↔ φ.Realize v xs) := by
  let := ((B.param k).structure₁ (L := L.sum Language.order) ρ)
  let := @SOBlock.structure₁ ((paramVocab L k).sum Language.order) B A
    (paramInst (L := L) fun j => v (p j)) (B.atParams ρ fun j => v (p j))
  intro n φ
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    change ((paramTermK B t₁).realize _ = (paramTermK B t₂).realize _) ↔ _
    rw [realize_paramTermK ρ _ _ t₁, realize_paramTermK ρ _ _ t₂]
    exact Iff.rfl
  | @rel _ l r ts =>
    intro xs
    have hts : ∀ i, (paramTermK B (ts i)).realize (Sum.elim v xs) =
        (ts i).realize (Sum.elim v xs) := fun i => realize_paramTermK ρ _ _ (ts i)
    match l, r with
    | _, Sum.inl (Sum.inl (Sum.inl s)) =>
      change (@RelMap ((L.sum Language.order).sum (B.param k).lang) A _ _
        (Sum.inl s) fun i => (paramTermK B (ts i)).realize (Sum.elim v xs)) ↔ _
      rw [funext hts]
      exact Iff.rfl
    | _, Sum.inl (Sum.inl (Sum.inr (.mark j))) =>
      change ((paramTermK B (ts 0)).realize (Sum.elim v xs) =
        (Term.var (Sum.inl (p j)) : ((L.sum Language.order).sum
          (B.param k).lang).Term _).realize (Sum.elim v xs)) ↔ _
      rw [hts 0]
      exact Iff.rfl
    | _, Sum.inl (Sum.inr .le) =>
      change (@RelMap ((L.sum Language.order).sum (B.param k).lang) A _ _
        (Sum.inl (Sum.inr Language.orderRel.le))
        fun i => (paramTermK B (ts i)).realize (Sum.elim v xs)) ↔ _
      rw [funext hts]
      exact Iff.rfl
    | _, Sum.inr b =>
      set w : Fin _ → A := fun j =>
        ((Fin.append (fun i => paramTermK B (ts i)) (fun j => Term.var (Sum.inl (p j))) :
          Fin _ → ((L.sum Language.order).sum (B.param k).lang).Term _) j).realize
            (Sum.elim v xs) with hwdef
      have hwl : ∀ i, w (Fin.castAdd k i) = (ts i).realize (Sum.elim v xs) := by
        intro i
        rw [hwdef]
        simp only [Fin.append_left]
        exact hts i
      have hwr : ∀ j, w (Fin.natAdd _ j) = v (p j) := by
        intro j
        rw [hwdef]
        simp only [Fin.append_right, Term.realize_var, Sum.elim_inl]
      change (@RelMap ((L.sum Language.order).sum (B.param k).lang) A _ _
          (Sum.inr (B.paramSymK k b)) w) ↔
        (@RelMap (((paramVocab L k).sum Language.order).sum B.lang) A _ _ (Sum.inr b)
          fun i => (ts i).realize (Sum.elim v xs))
      rw [← funext hwl]
      exact SOBlock.relMap_paramSymK B ρ _ b w hwr
  | imp φ ψ ihφ ihψ =>
    intro xs
    exact Iff.trans BoundedFormula.realize_imp
      (Iff.trans (imp_congr (ihφ xs) (ihψ xs)) BoundedFormula.realize_imp.symm)
  | all φ ih =>
    intro xs
    refine Iff.trans BoundedFormula.realize_all (Iff.trans ?_ BoundedFormula.realize_all.symm)
    exact forall_congr' fun x => ih (Fin.snoc xs x)

end Lift

/-! ### The definition, run at every tuple at once -/

namespace StepDef

variable (d : StepDef ((paramVocab L k).sum Language.order))

/-- The step formula of a variable, with the parameters as its last `k`
arguments. -/
noncomputable def stepK (i : d.B.ι) :
    ((L.sum Language.order).sum (d.B.param k).lang).Formula (Fin (d.B.arity i + k)) :=
  paramLiftK d.B (Fin.natAdd (d.B.arity i)) ((d.step i).relabel (Fin.castAdd k))

/-- The output sentence, with the parameters free. -/
noncomputable def outK : ((L.sum Language.order).sum (d.B.param k).lang).Formula (Fin k) :=
  paramLiftK d.B id (d.out.relabel Empty.elim)

/-- **Every instance at once**: the same induction, every relation variable
carrying the parameters as further arguments. The output is not read. -/
noncomputable def paramK : StepDef (L.sum Language.order) where
  B := d.B.param k
  step := d.stepK
  out := ⊤

variable {d} {A : Type} [L.Structure A] [LinearOrder A]

/-- One step of the parametrized definition, read at a tuple, is one step of
the original in the instance that tuple marks. -/
theorem next_paramK (ρ : (d.B.param k).Assignment A) (c : Fin k → A) :
    d.B.atParams (d.paramK.next ρ) c =
      @StepDef.next _ d A (paramInst (L := L) c) (d.B.atParams ρ c) := by
  funext i x
  let := paramInst (L := L) c
  let := @SOBlock.structure₁ ((paramVocab L k).sum Language.order) d.B A (paramInst (L := L) c)
    (d.B.atParams ρ c)
  let := d.paramK.B.structure₁ (L := L.sum Language.order) ρ
  have hc : (fun j => Fin.append x c (Fin.natAdd (d.B.arity i) j)) = c :=
    funext fun j => Fin.append_right x c j
  have hcomp : (Fin.append x c ∘ Fin.castAdd k) = x := funext fun j => Fin.append_left x c j
  have h := realize_paramLiftK (B := d.B) (p := Fin.natAdd (d.B.arity i)) ρ (Fin.append x c)
    ((d.step i).relabel (Fin.castAdd k)) (default : Fin 0 → A)
  rw [hc] at h
  refine propext (Iff.trans h ?_)
  refine Iff.trans Formula.realize_relabel ?_
  rw [hcomp]
  exact Iff.rfl

/-- The output with parameters, read at a tuple. -/
theorem realize_outK (ρ : (d.B.param k).Assignment A) (c : Fin k → A) :
    (@Formula.Realize _ A (d.paramK.B.structure₁ (L := L.sum Language.order) ρ) _ d.outK c) ↔
      @Sentence.Realize _ A (@SOBlock.structure₁ ((paramVocab L k).sum Language.order) d.B A
        (paramInst (L := L) c) (d.B.atParams ρ c)) d.out := by
  let := paramInst (L := L) c
  let := @SOBlock.structure₁ ((paramVocab L k).sum Language.order) d.B A (paramInst (L := L) c)
    (d.B.atParams ρ c)
  let := d.paramK.B.structure₁ (L := L.sum Language.order) ρ
  have h := realize_paramLiftK (B := d.B) (p := (id : Fin k → Fin k)) ρ c
    (d.out.relabel Empty.elim) (default : Fin 0 → A)
  refine Iff.trans h ?_
  refine Iff.trans Formula.realize_relabel ?_
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- **Every stage of the parametrized iteration holds the stages of all the
instances side by side.** -/
theorem partStage_paramK (c : Fin k → A) :
    ∀ n : ℕ, d.B.atParams (d.paramK.partStage A n) c =
      @StepDef.partStage _ d A (paramInst (L := L) c) n := by
  intro n
  induction n with
  | zero => exact d.B.atParams_bot A c
  | succ n ih =>
    rw [d.paramK.partStage_succ, @StepDef.partStage_succ _ d A (paramInst (L := L) c), ← ih]
    exact next_paramK (d := d) _ c

end StepDef

/-! ### Two definitions side by side, each run frozen once decided -/

/-- The block of the decided composite: the variables of the two definitions,
each with the parameters as further arguments, and two gates of arity `k`,
`true` recording that the first definition has accepted and `false` that the
second has. -/
@[reducible]
def decBlock (B B' : SOBlock) (k : ℕ) : SOBlock where
  ι := (B.ι ⊕ B'.ι) ⊕ Bool
  arity := Sum.elim (Sum.elim (fun i => B.arity i + k) fun i => B'.arity i + k) fun _ => k

section DecBlock

variable {B B' : SOBlock} {A : Type}

/-- The first definition's part of an assignment of the composite block. -/
def decFst (σ : (decBlock B B' k).Assignment A) : (B.param k).Assignment A :=
  fun i => σ (Sum.inl (Sum.inl i))

/-- The second definition's part of an assignment of the composite block. -/
def decSnd (σ : (decBlock B B' k).Assignment A) : (B'.param k).Assignment A :=
  fun i => σ (Sum.inl (Sum.inr i))

/-- The acceptance gate. -/
def decAcc (σ : (decBlock B B' k).Assignment A) (c : Fin k → A) : Prop :=
  σ (Sum.inr true) c

/-- The rejection gate. -/
def decRej (σ : (decBlock B B' k).Assignment A) (c : Fin k → A) : Prop :=
  σ (Sum.inr false) c

/-- The run at a tuple is decided: one of the gates is set. -/
def DecDone (σ : (decBlock B B' k).Assignment A) (c : Fin k → A) : Prop :=
  decAcc σ c ∨ decRej σ c

/-- The first definition's vocabulary, inside the composite's. -/
def decInl (L : Language.{0, 0}) (B B' : SOBlock) (k : ℕ) :
    (L.sum Language.order).sum (B.param k).lang →ᴸ
      (L.sum Language.order).sum (decBlock B B' k).lang :=
  LHom.sumMap (LHom.id _)
    ⟨fun {_} f => isEmptyElim f, fun {_} r => ⟨Sum.inl (Sum.inl r.val), r.property⟩⟩

/-- The second definition's vocabulary, inside the composite's. -/
def decInr (L : Language.{0, 0}) (B B' : SOBlock) (k : ℕ) :
    (L.sum Language.order).sum (B'.param k).lang →ᴸ
      (L.sum Language.order).sum (decBlock B B' k).lang :=
  LHom.sumMap (LHom.id _)
    ⟨fun {_} f => isEmptyElim f, fun {_} r => ⟨Sum.inl (Sum.inr r.val), r.property⟩⟩

variable [L.Structure A] [LinearOrder A]

omit [L.IsRelational] in
theorem decInl_isExpansionOn (σ : (decBlock B B' k).Assignment A) :
    @LHom.IsExpansionOn _ _ (decInl L B B' k) A
      ((B.param k).structure₁ (L := L.sum Language.order) (decFst σ))
      ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) := by
  let := (B.param k).structure₁ (L := L.sum Language.order) (decFst σ)
  let := (decBlock B B' k).structure₁ (L := L.sum Language.order) σ
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with f | f
    · rfl
    · exact isEmptyElim f
  · intro n r x
    rcases r with r | r <;> rfl

omit [L.IsRelational] in
theorem decInr_isExpansionOn (σ : (decBlock B B' k).Assignment A) :
    @LHom.IsExpansionOn _ _ (decInr L B B' k) A
      ((B'.param k).structure₁ (L := L.sum Language.order) (decSnd σ))
      ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) := by
  let := (B'.param k).structure₁ (L := L.sum Language.order) (decSnd σ)
  let := (decBlock B B' k).structure₁ (L := L.sum Language.order) σ
  refine ⟨?_, ?_⟩
  · intro n f x
    rcases f with f | f
    · rfl
    · exact isEmptyElim f
  · intro n r x
    rcases r with r | r <;> rfl

end DecBlock

/-! ### The formulas of the composite -/

section DecFormulas

variable (L : Language.{0, 0}) (B B' : SOBlock) (k : ℕ)

/-- The symbol of a gate. -/
def decGateSym (g : Bool) : ((L.sum Language.order).sum (decBlock B B' k).lang).Relations k :=
  Sum.inr ⟨Sum.inr g, rfl⟩

/-- The symbol of a variable of the first definition, with the parameters. -/
def decFstSym (i : B.ι) :
    ((L.sum Language.order).sum (decBlock B B' k).lang).Relations (B.arity i + k) :=
  Sum.inr ⟨Sum.inl (Sum.inl i), rfl⟩

/-- The symbol of a variable of the second definition, with the parameters. -/
def decSndSym (i : B'.ι) :
    ((L.sum Language.order).sum (decBlock B B' k).lang).Relations (B'.arity i + k) :=
  Sum.inr ⟨Sum.inl (Sum.inr i), rfl⟩

/-- The atom of a gate at the parameters. -/
def decGateF (g : Bool) : ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin k) :=
  Relations.formula (decGateSym L B B' k g) fun j => Term.var j

/-- “The run at the parameters is decided.” -/
def decDoneF : ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin k) :=
  decGateF L B B' k true ⊔ decGateF L B B' k false

/-- The atom of a variable of the first definition, at its arguments followed
by the parameters. -/
def decFstAtomF (i : B.ι) :
    ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin (B.arity i + k)) :=
  Relations.formula (decFstSym L B B' k i) fun j => Term.var j

/-- The atom of a variable of the second definition. -/
def decSndAtomF (i : B'.ι) :
    ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin (B'.arity i + k)) :=
  Relations.formula (decSndSym L B B' k i) fun j => Term.var j

/-- The arguments of a variable, then the parameters, read as a sum: the
parameters first. -/
def decSplitArgs (m : ℕ) : Fin (m + k) → Fin k ⊕ Fin m :=
  Fin.addCases Sum.inr Sum.inl

variable {L B B' k}

/-- A step guarded by the gates: frozen where the run is decided, one step of
the given formula elsewhere. -/
noncomputable def decFrozenStep {m : ℕ}
    (atom step : ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin (m + k))) :
    ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin (m + k)) :=
  ((decDoneF L B B' k).relabel (Fin.natAdd m) ⊓ atom) ⊔
    (∼((decDoneF L B B' k).relabel (Fin.natAdd m)) ⊓ step)

/-- “The run at the parameters is at a fixed point”: every variable agrees
with its step formula. -/
noncomputable def decFixedF {ι : Type} [Finite ι] (ar : ι → ℕ)
    (atom step : ∀ i : ι,
      ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin (ar i + k))) :
    ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin k) :=
  letI := Fintype.ofFinite ι
  listInf ((Finset.univ : Finset ι).toList.map fun i =>
    Formula.iAlls (Fin (ar i)) (((atom i).relabel (decSplitArgs k (ar i))).iff
      ((step i).relabel (decSplitArgs k (ar i)))))

end DecFormulas

namespace StepDef

variable (d d' : StepDef ((paramVocab L k).sum Language.order))

/-- **Two definitions side by side, each run frozen once decided**: the
variables of each definition step as in `DescriptiveComplexity.StepDef.paramK`
while the run at their parameters is undecided and keep their value afterwards;
a gate is set, and stays set, once its definition's run is at a fixed point
satisfying its output.

Reducible, so that the block of the composite is seen to be the block of the two
definitions and their gates. -/
@[reducible]
noncomputable def decideParam : StepDef (L.sum Language.order) where
  B := decBlock d.B d'.B k
  step := fun i =>
    match i with
    | Sum.inl (Sum.inl i) =>
        decFrozenStep (decFstAtomF L d.B d'.B k i) ((decInl L d.B d'.B k).onFormula (d.stepK i))
    | Sum.inl (Sum.inr i) =>
        decFrozenStep (decSndAtomF L d.B d'.B k i) ((decInr L d.B d'.B k).onFormula (d'.stepK i))
    | Sum.inr true =>
        decGateF L d.B d'.B k true ⊔
          (decFixedF d.B.arity (decFstAtomF L d.B d'.B k)
              (fun i => (decInl L d.B d'.B k).onFormula (d.stepK i)) ⊓
            (decInl L d.B d'.B k).onFormula d.outK)
    | Sum.inr false =>
        decGateF L d.B d'.B k false ⊔
          (decFixedF d'.B.arity (decSndAtomF L d.B d'.B k)
              (fun i => (decInr L d.B d'.B k).onFormula (d'.stepK i)) ⊓
            (decInr L d.B d'.B k).onFormula d'.outK)
  out := ⊤

end StepDef

/-! ### What the formulas say -/

section DecRealize

variable {B B' : SOBlock} {A : Type} [L.Structure A] [LinearOrder A]
  (σ : (decBlock B B' k).Assignment A)

omit [L.IsRelational] in
theorem decRealize_gateF (g : Bool) (c : Fin k → A) :
    (@Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
      (decGateF L B B' k g) c) ↔ σ (Sum.inr g) c := by
  exact Iff.rfl

omit [L.IsRelational] in
theorem decRealize_doneF (c : Fin k → A) :
    (@Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
      (decDoneF L B B' k) c) ↔ DecDone σ c := by
  let := (decBlock B B' k).structure₁ (L := L.sum Language.order) σ
  rw [decDoneF, Formula.realize_sup, decRealize_gateF, decRealize_gateF]
  exact Iff.rfl

omit [L.IsRelational] in
theorem decRealize_fstAtomF (i : B.ι) (y : Fin (B.arity i + k) → A) :
    (@Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
      (decFstAtomF L B B' k i) y) ↔ decFst σ i y := by
  exact Iff.rfl

omit [L.IsRelational] in
theorem decRealize_sndAtomF (i : B'.ι) (y : Fin (B'.arity i + k) → A) :
    (@Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
      (decSndAtomF L B B' k i) y) ↔ decSnd σ i y := by
  exact Iff.rfl

omit [L.IsRelational] in
theorem decRealize_frozenStep {m : ℕ}
    (atom step : ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin (m + k)))
    (y : Fin (m + k) → A) :
    (@Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
      (decFrozenStep atom step) y) ↔
      ((DecDone σ fun j => y (Fin.natAdd m j)) ∧
          @Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
            atom y) ∨
        (¬(DecDone σ fun j => y (Fin.natAdd m j)) ∧
          @Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
            step y) := by
  let := (decBlock B B' k).structure₁ (L := L.sum Language.order) σ
  rw [decFrozenStep, Formula.realize_sup, Formula.realize_inf, Formula.realize_inf,
    Formula.realize_not, Formula.realize_relabel, decRealize_doneF]
  exact Iff.rfl

omit [L.IsRelational] [LinearOrder A] in
theorem decSplitArgs_append {m : ℕ} (x : Fin m → A) (c : Fin k → A) :
    (Sum.elim c x ∘ decSplitArgs k m) = Fin.append x c := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Function.comp, decSplitArgs, Fin.addCases_left, Sum.elim_inr, Fin.append_left]
  · simp only [Function.comp, decSplitArgs, Fin.addCases_right, Sum.elim_inl, Fin.append_right]

omit [L.IsRelational] in
theorem decRealize_fixedF {ι : Type} [Finite ι] (ar : ι → ℕ)
    (atom step : ∀ i : ι,
      ((L.sum Language.order).sum (decBlock B B' k).lang).Formula (Fin (ar i + k)))
    (c : Fin k → A) :
    (@Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
      (decFixedF ar atom step) c) ↔
      ∀ (i : ι) (x : Fin (ar i) → A),
        (@Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
          (atom i) (Fin.append x c)) ↔
        @Formula.Realize _ A ((decBlock B B' k).structure₁ (L := L.sum Language.order) σ) _
          (step i) (Fin.append x c) := by
  let := (decBlock B B' k).structure₁ (L := L.sum Language.order) σ
  let := Fintype.ofFinite ι
  rw [decFixedF, realize_listInf]
  constructor
  · intro h i x
    have := h _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
    rw [Formula.realize_iAlls] at this
    have hx := this x
    rw [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel,
      decSplitArgs_append] at hx
    exact hx
  · intro h φ hφ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
    rw [Formula.realize_iAlls]
    intro x
    rw [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel, decSplitArgs_append]
    exact h i x

omit [L.IsRelational] [LinearOrder A] in
/-- The parameters of a tuple of arguments followed by parameters. -/
theorem decNatAdd_append {m : ℕ} (x : Fin m → A) (c : Fin k → A) :
    (fun j => Fin.append x c (Fin.natAdd m j)) = c :=
  funext fun j => Fin.append_right x c j

end DecRealize

/-! ### One step of the composite, read at a tuple -/

namespace StepDef

variable {d d' : StepDef ((paramVocab L k).sum Language.order)}
variable {A : Type} [L.Structure A] [LinearOrder A]
  (σ : (decBlock d.B d'.B k).Assignment A)

/-- The first definition's step formula, read in the composite, is one step of
the parametrized first definition. -/
private theorem realize_decInl_stepK (i : d.B.ι) (y : Fin (d.B.arity i + k) → A) :
    (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) _
      ((decInl L d.B d'.B k).onFormula (d.stepK i)) y) ↔ d.paramK.next (decFst σ) i y := by
  exact @LHom.realize_onFormula _ _ A
    (d.paramK.B.structure₁ (L := L.sum Language.order) (decFst σ))
    _ ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) (decInl L d.B d'.B k)
    (decInl_isExpansionOn σ) (d.stepK i) y

private theorem realize_decInr_stepK (i : d'.B.ι) (y : Fin (d'.B.arity i + k) → A) :
    (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) _
      ((decInr L d.B d'.B k).onFormula (d'.stepK i)) y) ↔ d'.paramK.next (decSnd σ) i y := by
  exact @LHom.realize_onFormula _ _ A
    (d'.paramK.B.structure₁ (L := L.sum Language.order) (decSnd σ))
    _ ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) (decInr L d.B d'.B k)
    (decInr_isExpansionOn σ) (d'.stepK i) y

private theorem realize_decInl_outK (c : Fin k → A) :
    (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) _
      ((decInl L d.B d'.B k).onFormula d.outK) c) ↔
      @Sentence.Realize _ A (@SOBlock.structure₁ ((paramVocab L k).sum Language.order) d.B A
        (paramInst (L := L) c) (d.B.atParams (decFst σ) c)) d.out := by
  exact (@LHom.realize_onFormula _ _ A
    (d.paramK.B.structure₁ (L := L.sum Language.order) (decFst σ))
    _ ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) (decInl L d.B d'.B k)
    (decInl_isExpansionOn σ) d.outK c).trans (realize_outK (decFst σ) c)

private theorem realize_decInr_outK (c : Fin k → A) :
    (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) _
      ((decInr L d.B d'.B k).onFormula d'.outK) c) ↔
      @Sentence.Realize _ A (@SOBlock.structure₁ ((paramVocab L k).sum Language.order) d'.B A
        (paramInst (L := L) c) (d'.B.atParams (decSnd σ) c)) d'.out := by
  exact (@LHom.realize_onFormula _ _ A
    (d'.paramK.B.structure₁ (L := L.sum Language.order) (decSnd σ))
    _ ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ) (decInr L d.B d'.B k)
    (decInr_isExpansionOn σ) d'.outK c).trans (realize_outK (decSnd σ) c)

/-- **The first definition's slice of one step**, where the run is undecided:
one step of the first definition in its instance. -/
theorem atParams_decFst_next_of_not_done {c : Fin k → A} (h : ¬DecDone σ c) :
    d.B.atParams (decFst ((d.decideParam d').next σ)) c =
      @StepDef.next _ d A (paramInst (L := L) c) (d.B.atParams (decFst σ) c) := by
  rw [← next_paramK]
  funext i x
  refine propext ?_
  change (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
    _ (decFrozenStep (decFstAtomF L d.B d'.B k i) ((decInl L d.B d'.B k).onFormula (d.stepK i)))
    (Fin.append x c)) ↔ _
  rw [decRealize_frozenStep, decNatAdd_append, realize_decInl_stepK]
  exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 h) And.right, fun h' => Or.inr ⟨h, h'⟩⟩

/-- **The first definition's slice of one step**, where the run is decided:
frozen. -/
theorem atParams_decFst_next_of_done {c : Fin k → A} (h : DecDone σ c) :
    d.B.atParams (decFst ((d.decideParam d').next σ)) c = d.B.atParams (decFst σ) c := by
  funext i x
  refine propext ?_
  change (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
    _ (decFrozenStep (decFstAtomF L d.B d'.B k i) ((decInl L d.B d'.B k).onFormula (d.stepK i)))
    (Fin.append x c)) ↔ _
  rw [decRealize_frozenStep, decNatAdd_append, decRealize_fstAtomF]
  exact ⟨fun h' => h'.elim And.right (fun h' => absurd h h'.1), fun h' => Or.inl ⟨h, h'⟩⟩

theorem atParams_decSnd_next_of_not_done {c : Fin k → A} (h : ¬DecDone σ c) :
    d'.B.atParams (decSnd ((d.decideParam d').next σ)) c =
      @StepDef.next _ d' A (paramInst (L := L) c) (d'.B.atParams (decSnd σ) c) := by
  rw [← next_paramK]
  funext i x
  refine propext ?_
  change (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
    _ (decFrozenStep (decSndAtomF L d.B d'.B k i) ((decInr L d.B d'.B k).onFormula (d'.stepK i)))
    (Fin.append x c)) ↔ _
  rw [decRealize_frozenStep, decNatAdd_append, realize_decInr_stepK]
  exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 h) And.right, fun h' => Or.inr ⟨h, h'⟩⟩

theorem atParams_decSnd_next_of_done {c : Fin k → A} (h : DecDone σ c) :
    d'.B.atParams (decSnd ((d.decideParam d').next σ)) c = d'.B.atParams (decSnd σ) c := by
  funext i x
  refine propext ?_
  change (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
    _ (decFrozenStep (decSndAtomF L d.B d'.B k i) ((decInr L d.B d'.B k).onFormula (d'.stepK i)))
    (Fin.append x c)) ↔ _
  rw [decRealize_frozenStep, decNatAdd_append, decRealize_sndAtomF]
  exact ⟨fun h' => h'.elim And.right (fun h' => absurd h h'.1), fun h' => Or.inl ⟨h, h'⟩⟩

/-- The first definition's run at a tuple is at a fixed point satisfying its
output. -/
def FstAccepts (c : Fin k → A) : Prop :=
  IsFixedPt (@StepDef.next _ d A (paramInst (L := L) c)) (d.B.atParams (decFst σ) c) ∧
    @Sentence.Realize _ A (@SOBlock.structure₁ ((paramVocab L k).sum Language.order) d.B A
      (paramInst (L := L) c) (d.B.atParams (decFst σ) c)) d.out

/-- The second definition's run at a tuple is at a fixed point satisfying its
output. -/
def SndAccepts (c : Fin k → A) : Prop :=
  IsFixedPt (@StepDef.next _ d' A (paramInst (L := L) c)) (d'.B.atParams (decSnd σ) c) ∧
    @Sentence.Realize _ A (@SOBlock.structure₁ ((paramVocab L k).sum Language.order) d'.B A
      (paramInst (L := L) c) (d'.B.atParams (decSnd σ) c)) d'.out

/-- A slice is at a fixed point exactly when every variable agrees with its
step. -/
private theorem isFixedPt_atParams_iff (c : Fin k → A) :
    IsFixedPt (@StepDef.next _ d A (paramInst (L := L) c)) (d.B.atParams (decFst σ) c) ↔
      ∀ (i : d.B.ι) (x : Fin (d.B.arity i) → A),
        decFst σ i (Fin.append x c) ↔ d.paramK.next (decFst σ) i (Fin.append x c) := by
  rw [IsFixedPt, ← next_paramK]
  constructor
  · intro h i x
    exact iff_of_eq (congrFun (congrFun h i) x).symm
  · intro h
    funext i x
    exact propext (h i x).symm

private theorem isFixedPt_atParams_iff' (c : Fin k → A) :
    IsFixedPt (@StepDef.next _ d' A (paramInst (L := L) c)) (d'.B.atParams (decSnd σ) c) ↔
      ∀ (i : d'.B.ι) (x : Fin (d'.B.arity i) → A),
        decSnd σ i (Fin.append x c) ↔ d'.paramK.next (decSnd σ) i (Fin.append x c) := by
  rw [IsFixedPt, ← next_paramK]
  constructor
  · intro h i x
    exact iff_of_eq (congrFun (congrFun h i) x).symm
  · intro h
    funext i x
    exact propext (h i x).symm

/-- **The acceptance gate after one step**: set before, or the first
definition's run is at a fixed point satisfying its output. -/
theorem decAcc_next (c : Fin k → A) :
    decAcc ((d.decideParam d').next σ) c ↔ decAcc σ c ∨ FstAccepts σ c := by
  change (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
    _ (decGateF L d.B d'.B k true ⊔
      (decFixedF d.B.arity (decFstAtomF L d.B d'.B k)
          (fun i => (decInl L d.B d'.B k).onFormula (d.stepK i)) ⊓
        (decInl L d.B d'.B k).onFormula d.outK)) c) ↔ _
  let := (decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ
  rw [Formula.realize_sup, Formula.realize_inf, decRealize_gateF, decRealize_fixedF,
    realize_decInl_outK]
  refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [isFixedPt_atParams_iff]
  exact forall_congr' fun i => forall_congr' fun x =>
    iff_congr (decRealize_fstAtomF σ i _) (realize_decInl_stepK σ i _)

/-- **The rejection gate after one step.** -/
theorem decRej_next (c : Fin k → A) :
    decRej ((d.decideParam d').next σ) c ↔ decRej σ c ∨ SndAccepts σ c := by
  change (@Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
    _ (decGateF L d.B d'.B k false ⊔
      (decFixedF d'.B.arity (decSndAtomF L d.B d'.B k)
          (fun i => (decInr L d.B d'.B k).onFormula (d'.stepK i)) ⊓
        (decInr L d.B d'.B k).onFormula d'.outK)) c) ↔ _
  let := (decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ
  rw [Formula.realize_sup, Formula.realize_inf, decRealize_gateF, decRealize_fixedF,
    realize_decInr_outK]
  refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
  rw [isFixedPt_atParams_iff']
  exact forall_congr' fun i => forall_congr' fun x =>
    iff_congr (decRealize_sndAtomF σ i _) (realize_decInr_stepK σ i _)

/-! ### The composite converges, and its gate records the answer -/

section Converge

variable {d d' : StepDef ((paramVocab L k).sum Language.order)}
variable {A : Type} [L.Structure A] [LinearOrder A]

/-- `d` decides `Q` and `d'` its complement, in the instance of every
tuple. -/
structure ParamDecides (d d' : StepDef ((paramVocab L k).sum Language.order)) (A : Type)
    [L.Structure A] [LinearOrder A] (Q : (Fin k → A) → Prop) : Prop where
  /-- The first definition holds exactly where `Q` does. -/
  fst : ∀ c, @StepDef.PFPHolds _ d A (paramInst (L := L) c) ↔ Q c
  /-- The second definition holds exactly where `Q` does not. -/
  snd : ∀ c, @StepDef.PFPHolds _ d' A (paramInst (L := L) c) ↔ ¬Q c

/-- The run that decides the tuple has reached a fixed point at stage `n`:
the first definition's where `Q` holds, the second's elsewhere. -/
def StableAt (d d' : StepDef ((paramVocab L k).sum Language.order)) (Q : (Fin k → A) → Prop)
    (c : Fin k → A) (n : ℕ) : Prop :=
  (Q c → IsFixedPt (@StepDef.next _ d A (paramInst (L := L) c))
      (@StepDef.partStage _ d A (paramInst (L := L) c) n)) ∧
    (¬Q c → IsFixedPt (@StepDef.next _ d' A (paramInst (L := L) c))
      (@StepDef.partStage _ d' A (paramInst (L := L) c) n))

variable {Q : (Fin k → A) → Prop}

omit [L.IsRelational] in
/-- A slice equal to a stage of the first definition, at a fixed point
satisfying the output, is a yes-instance. -/
private theorem fstAccepts_imp (h : ParamDecides d d' A Q)
    {σ : (decBlock d.B d'.B k).Assignment A} {c : Fin k → A} {n : ℕ}
    (hs : d.B.atParams (decFst σ) c = @StepDef.partStage _ d A (paramInst (L := L) c) n)
    (ha : FstAccepts σ c) : Q c := by
  obtain ⟨h1, h2⟩ := ha
  rw [hs] at h1 h2
  exact (h.fst c).mp ⟨n, h1, h2⟩

omit [L.IsRelational] in
private theorem sndAccepts_imp (h : ParamDecides d d' A Q)
    {σ : (decBlock d.B d'.B k).Assignment A} {c : Fin k → A} {n : ℕ}
    (hs : d'.B.atParams (decSnd σ) c = @StepDef.partStage _ d' A (paramInst (L := L) c) n)
    (ha : SndAccepts σ c) : ¬Q c := by
  obtain ⟨h1, h2⟩ := ha
  rw [hs] at h1 h2
  exact (h.snd c).mp ⟨n, h1, h2⟩

/-- **Before the run at a tuple is stable**, the composite holds the stages of
both definitions and neither gate is set. -/
private theorem state_of_unstable (h : ParamDecides d d' A Q) (c : Fin k → A) :
    ∀ n, (∀ m < n, ¬StableAt d d' Q c m) →
      d.B.atParams (decFst ((d.decideParam d').partStage A n)) c =
          @StepDef.partStage _ d A (paramInst (L := L) c) n ∧
        d'.B.atParams (decSnd ((d.decideParam d').partStage A n)) c =
          @StepDef.partStage _ d' A (paramInst (L := L) c) n ∧
        ¬decAcc ((d.decideParam d').partStage A n) c ∧
        ¬decRej ((d.decideParam d').partStage A n) c
  | 0, _ => ⟨rfl, rfl, fun hf => hf, fun hf => hf⟩
  | n + 1, hun => by
    obtain ⟨h1, h2, h3, h4⟩ := state_of_unstable h c n fun m hm => hun m (Nat.lt_succ_of_lt hm)
    have hnd : ¬DecDone ((d.decideParam d').partStage A n) c := fun hd => hd.elim h3 h4
    rw [(d.decideParam d').partStage_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [atParams_decFst_next_of_not_done _ hnd, h1,
        @StepDef.partStage_succ _ d A (paramInst (L := L) c)]
    · rw [atParams_decSnd_next_of_not_done _ hnd, h2,
        @StepDef.partStage_succ _ d' A (paramInst (L := L) c)]
    · rw [decAcc_next]
      rintro (hacc | hacc)
      · exact h3 hacc
      · have hq := fstAccepts_imp h h1 hacc
        refine hun n (Nat.lt_succ_self n) ⟨fun _ => ?_, fun hnq => absurd hq hnq⟩
        rw [← h1]
        exact hacc.1
    · rw [decRej_next]
      rintro (hrej | hrej)
      · exact h4 hrej
      · have hq := sndAccepts_imp h h2 hrej
        refine hun n (Nat.lt_succ_self n) ⟨fun hq' => absurd hq' hq, fun _ => ?_⟩
        rw [← h2]
        exact hrej.1

/-- **One stage after the run at a tuple first becomes stable**, the gate of
the definition that holds is set, and the other is not. -/
private theorem state_of_stable (h : ParamDecides d d' A Q) (c : Fin k → A) (n : ℕ)
    (hun : ∀ m < n, ¬StableAt d d' Q c m) (hst : StableAt d d' Q c n) :
    d.B.atParams (decFst ((d.decideParam d').partStage A (n + 1))) c =
        @StepDef.partStage _ d A (paramInst (L := L) c) (n + 1) ∧
      d'.B.atParams (decSnd ((d.decideParam d').partStage A (n + 1))) c =
        @StepDef.partStage _ d' A (paramInst (L := L) c) (n + 1) ∧
      (decAcc ((d.decideParam d').partStage A (n + 1)) c ↔ Q c) ∧
      (decRej ((d.decideParam d').partStage A (n + 1)) c ↔ ¬Q c) := by
  obtain ⟨h1, h2, h3, h4⟩ := state_of_unstable h c n hun
  have hnd : ¬DecDone ((d.decideParam d').partStage A n) c := fun hd => hd.elim h3 h4
  rw [(d.decideParam d').partStage_succ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [atParams_decFst_next_of_not_done _ hnd, h1,
      @StepDef.partStage_succ _ d A (paramInst (L := L) c)]
  · rw [atParams_decSnd_next_of_not_done _ hnd, h2,
      @StepDef.partStage_succ _ d' A (paramInst (L := L) c)]
  · rw [decAcc_next]
    constructor
    · rintro (hacc | hacc)
      · exact absurd hacc h3
      · exact fstAccepts_imp h h1 hacc
    · intro hq
      refine Or.inr ⟨?_, ?_⟩
      · rw [h1]
        exact hst.1 hq
      · obtain ⟨m, hm, hout⟩ := (h.fst c).mpr hq
        rw [h1, ← @StepDef.partStage_eq_of_isFixedPt _ d A (paramInst (L := L) c) m n hm
          (hst.1 hq)]
        exact hout
  · rw [decRej_next]
    constructor
    · rintro (hrej | hrej)
      · exact absurd hrej h4
      · exact sndAccepts_imp h h2 hrej
    · intro hq
      refine Or.inr ⟨?_, ?_⟩
      · rw [h2]
        exact hst.2 hq
      · obtain ⟨m, hm, hout⟩ := (h.snd c).mpr hq
        rw [h2, ← @StepDef.partStage_eq_of_isFixedPt _ d' A (paramInst (L := L) c) m n hm
          (hst.2 hq)]
        exact hout

/-- **From then on the run at the tuple is frozen.** -/
private theorem state_frozen (h : ParamDecides d d' A Q) (c : Fin k → A) (n : ℕ)
    (hun : ∀ m < n, ¬StableAt d d' Q c m) (hst : StableAt d d' Q c n) :
    ∀ m, d.B.atParams (decFst ((d.decideParam d').partStage A (n + 1 + m))) c =
        @StepDef.partStage _ d A (paramInst (L := L) c) (n + 1) ∧
      d'.B.atParams (decSnd ((d.decideParam d').partStage A (n + 1 + m))) c =
        @StepDef.partStage _ d' A (paramInst (L := L) c) (n + 1) ∧
      (decAcc ((d.decideParam d').partStage A (n + 1 + m)) c ↔ Q c) ∧
      (decRej ((d.decideParam d').partStage A (n + 1 + m)) c ↔ ¬Q c)
  | 0 => state_of_stable h c n hun hst
  | m + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := state_frozen h c n hun hst m
    have hd : DecDone ((d.decideParam d').partStage A (n + 1 + m)) c := by
      by_cases hq : Q c
      · exact Or.inl (h3.mpr hq)
      · exact Or.inr (h4.mpr hq)
    rw [show n + 1 + (m + 1) = n + 1 + m + 1 from rfl, (d.decideParam d').partStage_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [atParams_decFst_next_of_done _ hd, h1]
    · rw [atParams_decSnd_next_of_done _ hd, h2]
    · rw [decAcc_next, h3]
      exact ⟨fun h' => h'.elim id (fstAccepts_imp h h1), Or.inl⟩
    · rw [decRej_next, h4]
      exact ⟨fun h' => h'.elim id (sndAccepts_imp h h2), Or.inl⟩

variable [Finite A] [Nonempty A]

/-- **The composite converges, and its acceptance gate records the answer at
every tuple.** -/
theorem decideParam_spec (h : ParamDecides d d' A Q) :
    (d.decideParam d').PFPConverges A ∧
      ∀ c, decAcc ((d.decideParam d').pfpValue A) c ↔ Q c := by
  classical
  have hex : ∀ c, ∃ n, StableAt d d' Q c n := fun c => by
    by_cases hq : Q c
    · obtain ⟨n, hn, -⟩ := (h.fst c).mpr hq
      exact ⟨n, fun _ => hn, fun h' => absurd hq h'⟩
    · obtain ⟨n, hn, -⟩ := (h.snd c).mpr hq
      exact ⟨n, fun h' => absurd h' hq, fun _ => hn⟩
  have hfro : ∀ (c : Fin k → A) (n : ℕ), Nat.find (hex c) + 1 ≤ n →
      d.B.atParams (decFst ((d.decideParam d').partStage A n)) c =
          @StepDef.partStage _ d A (paramInst (L := L) c) (Nat.find (hex c) + 1) ∧
        d'.B.atParams (decSnd ((d.decideParam d').partStage A n)) c =
          @StepDef.partStage _ d' A (paramInst (L := L) c) (Nat.find (hex c) + 1) ∧
        (decAcc ((d.decideParam d').partStage A n) c ↔ Q c) ∧
        (decRej ((d.decideParam d').partStage A n) c ↔ ¬Q c) := by
    intro c n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact state_frozen h c (Nat.find (hex c)) (fun m hm => Nat.find_min (hex c) hm)
      (Nat.find_spec (hex c)) m
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max fun c => Nat.find (hex c) + 1
  have hfix : IsFixedPt (d.decideParam d').next
      ((d.decideParam d').partStage A (Nat.find (hex c₀) + 1)) := by
    change (d.decideParam d').next _ = _
    rw [← (d.decideParam d').partStage_succ]
    funext i y
    rcases i with (i | i) | g
    · have key : ∀ (x : Fin (d.B.arity i) → A) (c : Fin k → A),
          (d.decideParam d').partStage A (Nat.find (hex c₀) + 1 + 1) (Sum.inl (Sum.inl i))
              (Fin.append x c) =
            (d.decideParam d').partStage A (Nat.find (hex c₀) + 1) (Sum.inl (Sum.inl i))
              (Fin.append x c) := fun x c =>
        congrFun (congrFun ((hfro c _ (Nat.le_succ_of_le (hc₀ c))).1.trans
          (hfro c _ (hc₀ c)).1.symm) i) x
      have hy : Fin.append (fun j => y (Fin.castAdd k j)) (fun j => y (Fin.natAdd _ j)) = y :=
        Fin.append_castAdd_natAdd
      have := key (fun j => y (Fin.castAdd k j)) fun j => y (Fin.natAdd _ j)
      exact (congrArg _ hy).symm.trans (this.trans (congrArg _ hy))
    · have key : ∀ (x : Fin (d'.B.arity i) → A) (c : Fin k → A),
          (d.decideParam d').partStage A (Nat.find (hex c₀) + 1 + 1) (Sum.inl (Sum.inr i))
              (Fin.append x c) =
            (d.decideParam d').partStage A (Nat.find (hex c₀) + 1) (Sum.inl (Sum.inr i))
              (Fin.append x c) := fun x c =>
        congrFun (congrFun ((hfro c _ (Nat.le_succ_of_le (hc₀ c))).2.1.trans
          (hfro c _ (hc₀ c)).2.1.symm) i) x
      have hy : Fin.append (fun j => y (Fin.castAdd k j)) (fun j => y (Fin.natAdd _ j)) = y :=
        Fin.append_castAdd_natAdd
      have := key (fun j => y (Fin.castAdd k j)) fun j => y (Fin.natAdd _ j)
      exact (congrArg _ hy).symm.trans (this.trans (congrArg _ hy))
    · cases g
      · exact propext ((hfro y _ (Nat.le_succ_of_le (hc₀ y))).2.2.2.trans
          (hfro y _ (hc₀ y)).2.2.2.symm)
      · exact propext ((hfro y _ (Nat.le_succ_of_le (hc₀ y))).2.2.1.trans
          (hfro y _ (hc₀ y)).2.2.1.symm)
  refine ⟨⟨_, hfix⟩, fun c => ?_⟩
  rw [(d.decideParam d').pfpValue_eq_of_isFixedPt A hfix]
  exact (hfro c _ (hc₀ c)).2.2.1

end Converge

/-! ### The composite with the output "every tuple is accepted" -/

section All

variable (d d' : StepDef ((paramVocab L k).sum Language.order))

/-- **The decided composite, accepting when every tuple is accepted**: the
output requires the order symbol to be a linear order, and the acceptance gate
to be set at every tuple. -/
@[reducible]
noncomputable def decideParamAll : StepDef (L.sum Language.order) :=
  { d.decideParam d' with
    out := LHom.sumInl.onSentence (ordLinS L) ⊓
      Formula.iAlls (Fin k) ((decGateF L d.B d'.B k true).relabel Sum.inr) }

variable {d d'} {A : Type} [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
  {Q : (Fin k → A) → Prop}

/-- **What the composite defines**: that `Q` holds at every tuple. -/
theorem decideParamAll_pfpHolds (h : ParamDecides d d' A Q) :
    (d.decideParamAll d').PFPHolds A ↔ ∀ c, Q c := by
  obtain ⟨⟨M, hM⟩, hacc⟩ := decideParam_spec h
  have hst : ∀ n, (d.decideParamAll d').partStage A n = (d.decideParam d').partStage A n :=
    fun _ => rfl
  have hout : ∀ σ : (decBlock d.B d'.B k).Assignment A,
      @Sentence.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
        (d.decideParamAll d').out ↔ ∀ c, decAcc σ c := by
    intro σ
    let := (decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ
    change @Sentence.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order) σ)
      (LHom.sumInl.onSentence (ordLinS L) ⊓
        Formula.iAlls (Fin k) ((decGateF L d.B d'.B k true).relabel Sum.inr)) ↔ _
    rw [Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls]
    have hlin : @Formula.Realize _ A ((decBlock d.B d'.B k).structure₁ (L := L.sum Language.order)
        σ) _ (LHom.sumInl.onSentence (ordLinS L)) default := by
      refine (@LHom.realize_onSentence _ _ A _ _ LHom.sumInl
        (@LHom.sumInl_isExpansionOn _ _ A _ ((decBlock d.B d'.B k).structure σ)) _).mpr ?_
      exact (realize_ordLinS A).mpr (isLinOrd_sumOrderStructure A)
    refine ⟨fun h' c => ?_, fun h' => ⟨hlin, fun c => ?_⟩⟩
    · have := h'.2 c
      rw [Formula.realize_relabel] at this
      exact (decRealize_gateF σ true c).mp this
    · rw [Formula.realize_relabel]
      exact (decRealize_gateF σ true c).mpr (h' c)
  constructor
  · rintro ⟨n, hn, ho⟩
    rw [hst] at hn ho
    rw [(d.decideParam d').pfpValue_eq_of_isFixedPt A hn] at hacc
    intro c
    exact (hacc c).mp ((hout _).mp ho c)
  · intro hq
    refine ⟨M, hM, (hout _).mpr fun c => ?_⟩
    change decAcc ((d.decideParam d').partStage A M) c
    rw [← (d.decideParam d').pfpValue_eq_of_isFixedPt A hM]
    exact (hacc c).mpr (hq c)

end All

end StepDef

end DescriptiveComplexity
