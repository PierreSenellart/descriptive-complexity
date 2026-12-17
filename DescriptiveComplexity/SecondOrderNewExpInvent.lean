/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.SecondOrderNewExpPull
public import DescriptiveComplexity.SecondOrderNewExp
public import DescriptiveComplexity.Exponential.Class
public import DescriptiveComplexity.RecursivelyEnumerable
public import DescriptiveComplexity.SecondOrderNewExpBuild
import all DescriptiveComplexity.SecondOrderNewExpBuild
import all DescriptiveComplexity.SecondOrderNewExpPull
import all DescriptiveComplexity.SecondOrderNewPoint
import all DescriptiveComplexity.SecondOrderNewMeansB
import all DescriptiveComplexity.SecondOrderNewOrdered
import all DescriptiveComplexity.SubstFormula

/-!
# Value invention absorbs an exponential expansion

A problem that is recursively enumerable *over an exponential expansion* is
recursively enumerable: `DescriptiveComplexity.RE_exp_subset_RE`. With
`DescriptiveComplexity.ComplexityClass.exp_mono`, this is what places the
exponential classes inside RE with no machine: a class contained in RE stays
contained in RE one exponential up.

## The construction

`DescriptiveComplexity.SecondOrderNewExpPull` rewrites a `Σ₁` definition over an
expansion as one with value invention: the invented values are the *names* of
the assignments of the expansion's block, and guards make the naming a
bijection. Here the source definition invents values of its own, over the
expansion, and no function of the instance bounds their number. So the invented
values are of two kinds, told apart by one more guessed unary relation:

* the **names**, which the guards of the bounded translation constrain exactly
  as before, read among the original elements and the names only
  (`DescriptiveComplexity.ExpInvent.meanGuardRelS`, a relativization, whose
  reading `DescriptiveComplexity.ExpInvent.realize_meanGuardRelS` reduces to
  the guard of the bounded translation over a smaller extension);
* the **other invented values**, which stand for the values the source
  definition invents.

The source kernel is then read in the part of the universe made of the points
and of those other values (`DescriptiveComplexity.ExpInvent.kerDom`), the marker
of *its* original elements being “is a point”
(`DescriptiveComplexity.ExpInvent.kerSubst`,
`DescriptiveComplexity.ExpInvent.Split.realize_kernel`).

Everything about the names is inherited from the bounded translation: the
backward direction restricts the guess to the original elements and the names
(`DescriptiveComplexity.ExpInvent.restrict`), and the forward direction builds a
guess whose restriction is the one that translation builds
(`DescriptiveComplexity.ExpInvent.restrict_fwd`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure ExpExpansion

namespace ExpInvent

/-- A language map, as an interpretation by atoms. -/
def atomSubst {L₁ L₂ : Language.{0, 0}} (φ : L₁ →ᴸ L₂) : FormulaSubst L₁ L₂ where
  rel r := Relations.formula (φ.onRelation r) Term.var

variable {L : Language.{0, 0}} [L.IsRelational] (X : ExpExpansion L) (C : SOBlock)

/-! ### The block and its symbols -/

/-- The block the sentence guesses. -/
abbrev invBlock : SOBlock := pullBlock X (usedBlock C)

/-- The vocabulary the sentence is written in. -/
abbrev invLang : Language.{0, 0} := pullLang X (usedBlock C)

/-- The index of the marker of the names. -/
def nameIx : (invBlock X C).ι := Sum.inr (Sum.inr (Sum.inr ()))

/-- The index of a variable of the source problem's block. -/
def certIx (j : C.ι) : (invBlock X C).ι := Sum.inr (Sum.inr (Sum.inl j))

/-- The marker of the names, as a symbol. -/
def nameSym : (invLang X C).Relations 1 := Sum.inr ⟨nameIx X C, rfl⟩

/-- The marker of the original elements, as a symbol. -/
def oldSymI : (invLang X C).Relations 1 := Sum.inl (Sum.inr Language.oldSym)

/-- The meaning relation of a variable of the tagged block, as a symbol. -/
def meanSymI (i : (taggedBlock X).ι) :
    (invLang X C).Relations ((taggedBlock X).arity i + 1) :=
  Sum.inr ⟨meanHom X (usedBlock C) i, rfl⟩

section Atoms

variable {α : Type}

/-- The atom “`x` is a name”. -/
noncomputable def nameF (x : α) : (invLang X C).Formula α :=
  Relations.formula (nameSym X C) fun _ => Term.var x

/-- The atom “`x` is an original element”. -/
noncomputable def oldF (x : α) : (invLang X C).Formula α :=
  Relations.formula (oldSymI X C) fun _ => Term.var x

/-- The atom `Mᵢ v w`. -/
noncomputable def meanF (i : (taggedBlock X).ι) (v : α)
    (w : Fin ((taggedBlock X).arity i) → α) : (invLang X C).Formula α :=
  Relations.formula (meanSymI X C i) (Fin.cases (Term.var v) fun j => Term.var (w j))

end Atoms

/-! ### The guards -/

/-- A name is an invented value. -/
noncomputable def nameNewS : (invLang X C).Sentence :=
  Formula.iAlls (Fin 1) (nameF X C (Sum.inr 0) ⟹ ∼(oldF X C (Sum.inr 0)))

/-- A meaning relates a name to original elements, and nothing else. -/
noncomputable def meanShapedS : (invLang X C).Sentence :=
  Formula.iInf fun i : (taggedBlock X).ι =>
    Formula.iAlls (Option (Fin ((taggedBlock X).arity i)))
      (meanF X C i (Sum.inr none) (fun j => Sum.inr (some j)) ⟹
        (nameF X C (Sum.inr none) ⊓
          Formula.iInf fun j : Fin ((taggedBlock X).arity i) => oldF X C (Sum.inr (some j))))

/-- The map carrying the meaning guard into the vocabulary of the block. -/
noncomputable def meanGuardHom : meanHostB L (taggedBlock X) →ᴸ invLang X C :=
  LHom.sumMap (LHom.id (newLang L))
    (SOBlock.homLHom (meanHom X (usedBlock C)) (meanHom_arity X (usedBlock C)))

/-- The original elements and the names: the part of the universe the meaning
guard is read in. -/
noncomputable def nameDom : (invLang X C).Formula (Fin 1) :=
  oldF X C 0 ⊔ nameF X C 0

/-- The meaning guard, read among the original elements and the names. -/
noncomputable def meanGuardRelS : (invLang X C).Sentence :=
  (atomSubst (meanGuardHom X C)).substSentence (nameDom X C) (meanGuardB L (taggedBlock X))

/-! ### The kernel -/

/-- The formulas interpreting the source problem's vocabulary – the expanded
one, the marker of *its* original elements, and its own block – over the
extended universe: an atom of the expansion is
`DescriptiveComplexity.pointRelF`, the marker is “is a point”, and an atom of
the block is the block variable itself. -/
noncomputable def kerSubst : FormulaSubst ((newLang X.E).sum C.lang) (invLang X C) where
  rel {_n} r :=
    match r with
    | Sum.inl (Sum.inl s) => pointRelF (pullPointSyms X (usedBlock C)) s id
    | Sum.inl (Sum.inr o) =>
        match o with
        | .old => isPointF (pullPointSyms X (usedBlock C)) 0
    | Sum.inr c =>
        Relations.formula
          (Sum.inr ⟨certIx X C c.val, c.property⟩ : (invLang X C).Relations _) Term.var

/-- The universe the source kernel is read in: the points, and the invented
values that are not names. -/
noncomputable def kerDom : (invLang X C).Formula (Fin 1) :=
  isPointF (pullPointSyms X (usedBlock C)) 0 ⊔ (∼(oldF X C 0) ⊓ ∼(nameF X C 0))

/-- **The sentence**: the order guard, the three guards on the names, and the
translated kernel. -/
noncomputable def invSentence (φ : ((newLang X.E).sum C.lang).Sentence) :
    (invLang X C).Sentence :=
  extLinearGuard L (guessBlock X (usedBlock C)) ⊓ nameNewS X C ⊓ meanShapedS X C ⊓
    meanGuardRelS X C ⊓ (kerSubst X C).substSentence (kerDom X C) φ

/-! ### What an assignment reads as -/

section Reading

variable {X C} {A : Type} [L.Structure A] {M : ℕ}
variable (ρ : (invBlock X C).Assignment (A ⊕ Fin M))

/-- The values the guess marks as names. -/
def IsName (v : A ⊕ Fin M) : Prop := ρ (nameIx X C) fun _ => v

variable {α : Type}

theorem realize_nameF (x : α) (v : α → A ⊕ Fin M) :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    (nameF X C x).Realize v ↔ IsName ρ (v x) :=
  Iff.rfl

theorem realize_oldF (x : α) (v : α → A ⊕ Fin M) :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    (oldF X C x).Realize v ↔ IsOld (v x) :=
  Iff.rfl

theorem realize_meanF (i : (taggedBlock X).ι) (x : α)
    (w : Fin ((taggedBlock X).arity i) → α) (v : α → A ⊕ Fin M) :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    (meanF X C i x w).Realize v ↔
      meaningOfB (pullMeanPart ρ) i (v x) fun j => v (w j) := by
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  refine iff_of_eq (congrArg (ρ (meanHom X (usedBlock C) i)) (funext fun j => ?_))
  induction j using Fin.cases <;> rfl

theorem realize_nameNewS :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    ((A ⊕ Fin M) ⊨ nameNewS X C) ↔ ∀ v : A ⊕ Fin M, IsName ρ v → ¬IsOld v := by
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  rw [nameNewS, Sentence.Realize, Formula.realize_iAlls]
  simp only [Formula.realize_imp, Formula.realize_not, realize_nameF, realize_oldF]
  exact ⟨fun h v => h fun _ => v, fun h u => h (u 0)⟩

theorem realize_meanShapedS :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    ((A ⊕ Fin M) ⊨ meanShapedS X C) ↔
      ∀ (i : (taggedBlock X).ι) (v : A ⊕ Fin M)
        (w : Fin ((taggedBlock X).arity i) → A ⊕ Fin M),
        meaningOfB (pullMeanPart ρ) i v w → IsName ρ v ∧ ∀ j, IsOld (w j) := by
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  rw [meanShapedS, Sentence.Realize, Formula.realize_iInf]
  simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iInf, realize_nameF, realize_oldF, realize_meanF]
  exact ⟨fun h i v w hM => h i (fun o => o.elim v w) hM,
    fun h i u hM => h i (u none) (fun j => u (some j)) hM⟩

/-! ### The names, as an extension of their own -/

variable {m₁ : ℕ} (ι₁ : Fin m₁ → Fin M)

/-- The original elements and the names, inside the whole universe. -/
def emb₁ : A ⊕ Fin m₁ → A ⊕ Fin M := Sum.map id ι₁

/-- The guess, read among the original elements and the names. -/
def restrict : (invBlock X C).Assignment (A ⊕ Fin m₁) :=
  fun idx u => ρ idx fun j => emb₁ ι₁ (u j)

omit [L.IsRelational] [L.Structure A] in
theorem emb₁_eq_inl (x : A ⊕ Fin m₁) (a : A) : emb₁ ι₁ x = Sum.inl a ↔ x = Sum.inl a := by
  cases x with
  | inl b => exact ⟨fun h => congrArg Sum.inl (Sum.inl_injective h), fun h => h ▸ rfl⟩
  | inr k => exact ⟨fun h => absurd h (by simp [emb₁]), fun h => absurd h (by simp)⟩

/-- **The relativized meaning guard is the meaning guard of the names.** -/
theorem realize_meanGuardRelS (hι : Function.Injective ι₁)
    (hr : ∀ k : Fin M, IsName ρ (Sum.inr k) ↔ ∃ k₁, ι₁ k₁ = k) :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    (((A ⊕ Fin M) ⊨ meanGuardRelS X C) ↔
      @Sentence.Realize _ (A ⊕ Fin m₁)
        (meanStrucB (L := L) (pullMeanPart (restrict ρ ι₁))) (meanGuardB L (taggedBlock X))) := by
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  have hinj : Function.Injective (emb₁ (A := A) ι₁) :=
    Sum.map_injective.mpr ⟨Function.injective_id, hι⟩
  have hD : ∀ x : A ⊕ Fin M, (nameDom X C).Realize ![x] ↔ ∃ p, emb₁ ι₁ p = x := by
    intro x
    rw [nameDom, Formula.realize_sup, realize_oldF, realize_nameF]
    cases x with
    | inl a => exact ⟨fun _ => ⟨Sum.inl a, rfl⟩, fun _ => Or.inl trivial⟩
    | inr k =>
      constructor
      · rintro (h | h)
        · exact absurd h (not_isOld_inr k)
        · obtain ⟨k₁, rfl⟩ := (hr k).mp h
          exact ⟨Sum.inr k₁, rfl⟩
      · rintro ⟨p, hp⟩
        cases p with
        | inl a => exact absurd hp (by simp [emb₁])
        | inr k₁ =>
          refine Or.inr ((hr k).mpr ⟨k₁, ?_⟩)
          exact Sum.inr_injective hp
  refine (FormulaSubst.realize_substSentence hinj hD _).trans ?_
  refine realize_sentence_of_equiv
    (@Language.Equiv.mk _ (A ⊕ Fin m₁) (A ⊕ Fin m₁)
      ((atomSubst (meanGuardHom X C)).strucOn (emb₁ ι₁))
      (meanStrucB (L := L) (pullMeanPart (restrict ρ ι₁))) (Equiv.refl _)
      (fun {_} f _ => isEmptyElim f) fun {n} r x => ?_) _
  cases r with
  | inl r =>
    cases r with
    | inl s =>
      change (∃ y, (∀ i, x i = Sum.inl (y i)) ∧ RelMap s y) ↔
        ∃ y, (∀ i, emb₁ ι₁ (x i) = Sum.inl (y i)) ∧ RelMap s y
      exact exists_congr fun y => and_congr
        (forall_congr' fun i => (emb₁_eq_inl ι₁ (x i) (y i)).symm) Iff.rfl
    | inr o =>
      cases o with
      | old =>
        change IsOld (x 0) ↔ IsOld (emb₁ ι₁ (x 0))
        cases x 0 <;> exact Iff.rfl
  | inr c => exact Iff.rfl

end Reading

/-! ### The points and the other invented values -/

section Core

variable {X C} {A : Type} [L.Structure A] [LinearOrder A] [Finite A] {M m₁ m' : ℕ}
variable (ρ : (invBlock X C).Assignment (A ⊕ Fin M))
variable (ι₁ : Fin m₁ → Fin M) (ι₂ : Fin m' → Fin M)

/-- **What the guards give**: the names and the other invented values split the
invented values, the meanings relate names to original elements, the order
variable is the order of the instance, and the names enumerate the assignments
of the tagged block. -/
structure Split : Prop where
  /-- The names are enumerated without repetition. -/
  inj₁ : Function.Injective ι₁
  /-- So are the other invented values. -/
  inj₂ : Function.Injective ι₂
  /-- The first enumeration is that of the names. -/
  range₁ : ∀ k : Fin M, IsName ρ (Sum.inr k) ↔ ∃ k₁, ι₁ k₁ = k
  /-- The second is that of the invented values that are not names. -/
  range₂ : ∀ k : Fin M, ¬IsName ρ (Sum.inr k) ↔ ∃ j, ι₂ j = k
  /-- A meaning relates a name to original elements. -/
  shaped : ∀ (i : (taggedBlock X).ι) (v : A ⊕ Fin M)
    (w : Fin ((taggedBlock X).arity i) → A ⊕ Fin M),
    meaningOfB (pullMeanPart ρ) i v w → IsName ρ v ∧ ∀ j, IsOld (w j)
  /-- A name is an invented value. -/
  new : ∀ v : A ⊕ Fin M, IsName ρ v → ¬IsOld v
  /-- The order variable is the order of the instance. -/
  le : ∀ a b : A, a ≤ b ↔ pullLe ρ a b
  /-- The names enumerate the assignments of the tagged block. -/
  bij : Function.Bijective (meanAtB (pullMeanPart (restrict ρ ι₁)))

omit [L.IsRelational] [L.Structure A] [LinearOrder A] [Finite A] in
theorem meaning_restrict (i : (taggedBlock X).ι) (v : A ⊕ Fin m₁)
    (w : Fin ((taggedBlock X).arity i) → A ⊕ Fin m₁) :
    meaningOfB (pullMeanPart (restrict ρ ι₁)) i v w ↔
      meaningOfB (pullMeanPart ρ) i (emb₁ ι₁ v) fun j => emb₁ ι₁ (w j) := by
  refine iff_of_eq (congrArg (ρ (meanHom X (usedBlock C) i)) (funext fun j => ?_))
  induction j using Fin.cases <;> rfl

omit [L.IsRelational] [L.Structure A] [LinearOrder A] [Finite A] in
theorem pullMeans_emb₁ (v : A ⊕ Fin m₁) :
    pullMeans ρ (emb₁ ι₁ v) = pullMeans (restrict ρ ι₁) v := by
  funext i ts
  refine congrArg (ρ (Sum.inr (Sum.inl (Sum.inl i)))) (funext fun j => ?_)
  induction j using Fin.cases <;> rfl

omit [L.IsRelational] [L.Structure A] [LinearOrder A] [Finite A] in
theorem isOld_emb₁ (v : A ⊕ Fin m₁) : IsOld (emb₁ ι₁ v) ↔ IsOld v := by
  cases v <;> exact Iff.rfl

variable {ρ ι₁ ι₂} (hs : Split ρ ι₁ ι₂)

include hs in
omit [L.IsRelational] [L.Structure A] [Finite A] in
theorem Split.shaped₁ (i : (taggedBlock X).ι) (v : A ⊕ Fin m₁)
    (w : Fin ((taggedBlock X).arity i) → A ⊕ Fin m₁)
    (h : meaningOfB (pullMeanPart (restrict ρ ι₁)) i v w) : ¬IsOld v ∧ ∀ j, IsOld (w j) := by
  obtain ⟨hn, ho⟩ := hs.shaped i _ _ ((meaning_restrict ρ ι₁ i v w).mp h)
  exact ⟨fun hv => hs.new _ hn ((isOld_emb₁ ι₁ v).mpr hv), fun j => (isOld_emb₁ ι₁ (w j)).mp (ho j)⟩

variable (ρ ι₁ ι₂) in
/-- **The value standing for an element of the source kernel's universe**: a
point is its name, another invented value is itself. -/
noncomputable def emb₂ (hbij : Function.Bijective (meanAtB (pullMeanPart (restrict ρ ι₁)))) :
    X.Map A ⊕ Fin m' → A ⊕ Fin M :=
  Sum.elim (fun p => emb₁ ι₁ (pullName (restrict ρ ι₁) hbij p)) fun j => Sum.inr (ι₂ j)

include hs in
omit [L.IsRelational] in
theorem Split.rep : PointRep (restrict ρ ι₁) (pullName (restrict ρ ι₁) hs.bij) :=
  pullPointRep (restrict ρ ι₁) hs.bij fun i v w h => hs.shaped₁ i v w h

include hs in
omit [L.IsRelational] in
theorem Split.mean (p : X.Map A) : pullMeans ρ (emb₂ ρ ι₁ ι₂ hs.bij (Sum.inl p)) = p.val.2 :=
  (pullMeans_emb₁ ρ ι₁ _).trans (hs.rep.mean p)

include hs in
omit [L.IsRelational] in
theorem Split.tag (p : X.Map A) (t : X.Tag) :
    pullTags ρ (emb₂ ρ ι₁ ι₂ hs.bij (Sum.inl p)) t ↔ t = p.val.1 :=
  hs.rep.tag p t

include hs in
omit [L.IsRelational] [L.Structure A] [Finite A] in
theorem Split.isName_of_tag (v : A ⊕ Fin M) (t : X.Tag) (h : pullTags ρ v t) : IsName ρ v :=
  (hs.shaped (Sum.inr t) v Fin.elim0 ((pullTags_meaning ρ v t Fin.elim0).mp h)).1

include hs in
omit [L.IsRelational] in
theorem Split.not_tag (j : Fin m') (t : X.Tag) :
    ¬pullTags ρ (emb₂ ρ ι₁ ι₂ hs.bij (Sum.inr j)) t :=
  fun h => (hs.range₂ (ι₂ j)).mpr ⟨j, rfl⟩ (hs.isName_of_tag _ t h)

include hs in
omit [L.IsRelational] in
theorem Split.emb₂_injective : Function.Injective (emb₂ ρ ι₁ ι₂ hs.bij) := by
  have hinj₁ : Function.Injective (emb₁ (A := A) ι₁) :=
    Sum.map_injective.mpr ⟨Function.injective_id, hs.inj₁⟩
  rintro (p | j) (q | l) h
  · exact congrArg Sum.inl (hs.rep.inj (hinj₁ h))
  · exfalso
    refine (hs.range₂ (ι₂ l)).mpr ⟨l, rfl⟩ ?_
    have : emb₁ ι₁ (pullName (restrict ρ ι₁) hs.bij p) = Sum.inr (ι₂ l) := h
    rw [← this]
    exact (hs.range₁ _).mpr ⟨_, rfl⟩
  · exfalso
    refine (hs.range₂ (ι₂ j)).mpr ⟨j, rfl⟩ ?_
    have : Sum.inr (ι₂ j) = emb₁ ι₁ (pullName (restrict ρ ι₁) hs.bij q) := h
    rw [this]
    exact (hs.range₁ _).mpr ⟨_, rfl⟩
  · exact congrArg Sum.inr (hs.inj₂ (Sum.inr_injective h))

include hs in
omit [L.IsRelational] in
/-- Every value that is a point is the name of one. -/
theorem Split.onto (v : A ⊕ Fin M)
    (hv : ∃ t : X.Tag, pullTags ρ v t ∧ (∀ t' : X.Tag, pullTags ρ v t' → t' = t) ∧
      DomHolds (X := X) (t, pullMeans ρ v)) :
    ∃ p : X.Map A, emb₂ ρ ι₁ ι₂ hs.bij (Sum.inl p) = v := by
  obtain ⟨t, ht, huniq, hdom⟩ := hv
  have hn := hs.isName_of_tag v t ht
  obtain ⟨k, rfl⟩ : ∃ k : Fin M, Sum.inr k = v := by
    cases v with
    | inl a => exact absurd (isOld_inl (m := M) a) (hs.new _ hn)
    | inr k => exact ⟨k, rfl⟩
  obtain ⟨k₁, rfl⟩ := (hs.range₁ k).mp hn
  have hv' : (Sum.inr (ι₁ k₁) : A ⊕ Fin M) = emb₁ ι₁ (Sum.inr k₁) := rfl
  rw [hv'] at ht huniq hdom ⊢
  rw [pullMeans_emb₁] at hdom
  obtain ⟨p, hp⟩ := hs.rep.onto (Sum.inr k₁) ⟨t, ht, huniq, hdom⟩
  exact ⟨p, congrArg (emb₁ ι₁) hp⟩

variable (ρ ι₁ ι₂) in
/-- The assignment of the source problem's block that the guess carries. -/
def invCert (hbij : Function.Bijective (meanAtB (pullMeanPart (restrict ρ ι₁)))) :
    C.Assignment (X.Map A ⊕ Fin m') :=
  fun j ts => ρ (certIx X C j) fun l => emb₂ ρ ι₁ ι₂ hbij (ts l)

end Core

/-! ### The kernel, translated -/

section Kernel

variable {X C} {A : Type} [L.Structure A] [LinearOrder A] [Finite A] {M m₁ m' : ℕ}
variable {ρ : (invBlock X C).Assignment (A ⊕ Fin M)}
variable {ι₁ : Fin m₁ → Fin M} {ι₂ : Fin m' → Fin M} (hs : Split ρ ι₁ ι₂)

include hs in
omit [Finite A] in
theorem Split.pointOn :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    PointOn (pullPointSyms X (usedBlock C)) (Sum.inl : A → A ⊕ Fin M) (pullMeans ρ)
      (pullTags ρ) :=
  pullPointOn ρ hs.le

include hs in
/-- The domain formula of the kernel defines the values standing for the
elements of the source kernel's universe. -/
theorem Split.realize_kerDom (x : A ⊕ Fin M) :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    (kerDom X C).Realize ![x] ↔ ∃ q, emb₂ ρ ι₁ ι₂ hs.bij q = x := by
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  rw [kerDom, Formula.realize_sup, realize_isPointF Sum.inl_injective hs.pointOn 0 (![x]),
    Formula.realize_inf, Formula.realize_not, Formula.realize_not, realize_oldF, realize_nameF]
  constructor
  · rintro (hpt | ⟨hold, hname⟩)
    · obtain ⟨p, hp⟩ := hs.onto x hpt
      exact ⟨Sum.inl p, hp⟩
    · cases x with
      | inl a => exact absurd (isOld_inl (m := M) a) hold
      | inr k =>
        obtain ⟨j, hj⟩ := (hs.range₂ k).mp hname
        exact ⟨Sum.inr j, congrArg Sum.inr hj⟩
  · rintro ⟨q, rfl⟩
    cases q with
    | inl p =>
      refine Or.inl ⟨p.val.1, (hs.tag p _).mpr rfl, fun t' ht' => (hs.tag p t').mp ht', ?_⟩
      have hm : pullMeans ρ (![emb₂ ρ ι₁ ι₂ hs.bij (Sum.inl p)] 0) = p.val.2 := hs.mean p
      rw [hm]
      exact p.property
    | inr j => exact Or.inr ⟨not_isOld_inr _, (hs.range₂ _).mpr ⟨j, rfl⟩⟩

include hs in
/-- **The structure the kernel's formulas define is the one the source kernel is
read in**: the extension of the expansion by the invented values that are not
names, and the source problem's block read at the values standing for its
elements. -/
private theorem Split.kerSubst_rel {n : ℕ} (r : ((newLang X.E).sum C.lang).Relations n)
    (ts : Fin n → X.Map A ⊕ Fin m') :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    (@RelMap _ (X.Map A ⊕ Fin m') ((kerSubst X C).strucOn (emb₂ ρ ι₁ ι₂ hs.bij)) n r ts ↔
      @RelMap _ (X.Map A ⊕ Fin m')
        (C.structure₁ (L := newLang X.E) (invCert ρ ι₁ ι₂ hs.bij)) n r ts) := by
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  cases r with
  | inl r =>
    cases r with
    | inl s =>
      refine Iff.trans (realize_pointRelF Sum.inl_injective hs.pointOn s id
        fun i => emb₂ ρ ι₁ ι₂ hs.bij (ts i)) ?_
      change _ ↔ ∃ y : Fin n → X.Map A, (∀ i, ts i = Sum.inl (y i)) ∧ RelMap s y
      have hstr : ∀ (y : Fin n → X.Map A) (τ : Fin n → X.Tag),
          (@Sentence.Realize _ A ((X.B.replicate n).structure₁ (L := L.sum Language.order)
              (X.B.replicateAssign fun j =>
                pullMeans ρ (emb₂ ρ ι₁ ι₂ hs.bij (Sum.inl (y j))))) (X.relSentence s τ) ↔
            @Sentence.Realize _ A ((X.B.replicate n).structure₁ (L := L.sum Language.order)
              (X.B.replicateAssign fun j => (y j).val.2)) (X.relSentence s τ)) := fun y τ =>
        iff_of_eq (congrArg (fun σ => @Sentence.Realize _ A
          ((X.B.replicate n).structure₁ (L := L.sum Language.order) σ) (X.relSentence s τ))
          (congrArg X.B.replicateAssign (funext fun j => hs.mean (y j))))
      constructor
      · rintro ⟨τ, hτ, hφ⟩
        have hpt : ∀ j, ∃ p : X.Map A, ts j = Sum.inl p := fun j => by
          cases hj : ts j with
          | inl p => exact ⟨p, rfl⟩
          | inr l =>
            have h := hτ j
            simp only [id, hj] at h
            exact absurd h (hs.not_tag l (τ j))
        choose y hy using hpt
        refine ⟨y, hy, ?_⟩
        obtain rfl : ts = fun i => Sum.inl (y i) := funext hy
        have hτ' : τ = fun j => (y j).val.1 := funext fun j => (hs.tag (y j) (τ j)).mp (hτ j)
        subst hτ'
        exact (hstr y _).mp hφ
      · rintro ⟨y, hy, h⟩
        obtain rfl : ts = fun i => Sum.inl (y i) := funext hy
        exact ⟨fun j => (y j).val.1, fun j => (hs.tag (y j) _).mpr rfl, (hstr y _).mpr h⟩
    | inr o =>
      cases o with
      | old =>
        refine Iff.trans (realize_isPointF Sum.inl_injective hs.pointOn 0
          fun i => emb₂ ρ ι₁ ι₂ hs.bij (ts i)) ?_
        change _ ↔ IsOld (ts 0)
        cases hq : ts 0 with
        | inl p =>
          refine iff_of_true ⟨p.val.1, (hs.tag p _).mpr rfl, fun t' ht' => (hs.tag p t').mp ht', ?_⟩
            trivial
          rw [hs.mean p]
          exact p.property
        | inr j =>
          refine iff_of_false ?_ (not_isOld_inr j)
          rintro ⟨t, ht, -⟩
          exact hs.not_tag j t ht
  | inr c => exact Iff.rfl

include hs in
/-- **The kernel, translated**: it holds in the extended universe exactly when
the source kernel holds over the expansion extended by the invented values that
are not names. -/
theorem Split.realize_kernel (φ : ((newLang X.E).sum C.lang).Sentence) :
    letI := (invBlock X C).structure₁ (L := newLang L) ρ
    (((A ⊕ Fin M) ⊨ (kerSubst X C).substSentence (kerDom X C) φ) ↔
      @Sentence.Realize _ (X.Map A ⊕ Fin m')
        (C.structure₁ (L := newLang X.E) (invCert ρ ι₁ ι₂ hs.bij)) φ) := by
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  refine Iff.trans (FormulaSubst.realize_substSentence hs.emb₂_injective hs.realize_kerDom φ) ?_
  exact realize_sentence_of_equiv
    (@Language.Equiv.mk _ (X.Map A ⊕ Fin m') (X.Map A ⊕ Fin m')
      ((kerSubst X C).strucOn (emb₂ ρ ι₁ ι₂ hs.bij))
      (C.structure₁ (L := newLang X.E) (invCert ρ ι₁ ι₂ hs.bij)) (Equiv.refl _)
      (fun {_} f _ => isEmptyElim f) fun {_} r x => (hs.kerSubst_rel r x).symm) φ

end Kernel

/-! ### From an assignment to the expansion -/

section Back

variable {X C} {A : Type} [L.Structure A] [Finite A] {M : ℕ}

/-- **From an assignment to the expansion**: an assignment satisfying the
sentence carries a linear order of the instance, a number of invented values
over the expansion at that order, and an assignment of the source problem's
block there for which the source kernel holds. -/
theorem invSentence_back (φ : ((newLang X.E).sum C.lang).Sentence)
    (ρ : (invBlock X C).Assignment (A ⊕ Fin M))
    (hψ : letI := (invBlock X C).structure₁ (L := newLang L) ρ
      ((A ⊕ Fin M) ⊨ invSentence X C φ)) :
    ∃ inst : LinearOrder A, letI := inst
      ∃ (m' : ℕ) (σ : C.Assignment (X.Map A ⊕ Fin m')),
        @Sentence.Realize _ (X.Map A ⊕ Fin m') (C.structure₁ (L := newLang X.E) σ) φ := by
  classical
  let := (invBlock X C).structure₁ (L := newLang L) ρ
  obtain ⟨⟨⟨⟨hord, hnn⟩, hsh⟩, hmg⟩, hker⟩ :=
    (Sentence.realize_inf (A ⊕ Fin M)).mp hψ |>.imp
      (fun h₁ => (Sentence.realize_inf (A ⊕ Fin M)).mp h₁ |>.imp
        (fun h₂ => (Sentence.realize_inf (A ⊕ Fin M)).mp h₂ |>.imp
          (fun h₃ => (Sentence.realize_inf (A ⊕ Fin M)).mp h₃) id) id) id
  obtain ⟨-, hrefl, htrans, hanti, htotal⟩ := (realize_extLinearGuard A M ρ).mp hord
  let inst : LinearOrder A :=
    pullLinearOrder ρ (fun a => hrefl _ (isOld_inl (m := M) a))
      (fun a b c hab hbc => htrans _ _ _ hab hbc) (fun a b hab hba => Sum.inl_injective
        (hanti _ _ hab hba))
      fun a b => htotal _ _ (isOld_inl (m := M) a) (isOld_inl (m := M) b)
  have hnew := (realize_nameNewS ρ).mp hnn
  have hshaped := (realize_meanShapedS ρ).mp hsh
  obtain ⟨m₁, ⟨e₁⟩⟩ := Finite.exists_equiv_fin {k : Fin M // IsName ρ (Sum.inr k)}
  obtain ⟨m', ⟨e₂⟩⟩ := Finite.exists_equiv_fin {k : Fin M // ¬IsName ρ (Sum.inr k)}
  let ι₁ : Fin m₁ → Fin M := fun k => (e₁.symm k).val
  let ι₂ : Fin m' → Fin M := fun k => (e₂.symm k).val
  have hinj₁ : Function.Injective ι₁ := fun a b h => e₁.symm.injective (Subtype.ext h)
  have hinj₂ : Function.Injective ι₂ := fun a b h => e₂.symm.injective (Subtype.ext h)
  have hr₁ : ∀ k : Fin M, IsName ρ (Sum.inr k) ↔ ∃ k₁, ι₁ k₁ = k := fun k =>
    ⟨fun h => ⟨e₁ ⟨k, h⟩, congrArg Subtype.val (e₁.symm_apply_apply ⟨k, h⟩)⟩,
      fun ⟨k₁, hk⟩ => hk ▸ (e₁.symm k₁).property⟩
  have hr₂ : ∀ k : Fin M, ¬IsName ρ (Sum.inr k) ↔ ∃ j, ι₂ j = k := fun k =>
    ⟨fun h => ⟨e₂ ⟨k, h⟩, congrArg Subtype.val (e₂.symm_apply_apply ⟨k, h⟩)⟩,
      fun ⟨k₁, hk⟩ => hk ▸ (e₂.symm k₁).property⟩
  have hbij := bijective_meanAtB_of_guard (L := L) (pullMeanPart (restrict ρ ι₁))
    ((realize_meanGuardRelS ρ ι₁ hinj₁ hr₁).mp hmg)
  have hs : Split ρ ι₁ ι₂ :=
    ⟨hinj₁, hinj₂, hr₁, hr₂, hshaped, hnew, fun a b => Iff.rfl, hbij⟩
  exact ⟨inst, _, invCert ρ ι₁ ι₂ hs.bij, (hs.realize_kernel φ).mp hker⟩

end Back

/-! ### The guess the forward direction makes -/

section Forward

variable {X C} {A : Type} [L.Structure A] [LinearOrder A] [Finite A] {m₁ m' : ℕ}
variable (σ : C.Assignment (X.Map A ⊕ Fin m'))
variable (enum : Fin m₁ ≃ (taggedBlock X).Assignment A)

/-- The value standing for an element of the source kernel's universe, in the
guess the forward direction makes: the names come first, in the order of the
enumeration, and the other invented values after them. -/
def fwdEmb : X.Map A ⊕ Fin m' → A ⊕ Fin (m₁ + m') :=
  Sum.elim (fun p => Sum.inr (Fin.castAdd m' (enum.symm (pointAssign p))))
    fun j => Sum.inr (Fin.natAdd m₁ j)

/-- **The assignment the forward direction guesses**: the order of the
instance, one name per assignment of the tagged block, the certificate read at
the values standing for its elements, and the marker of the names. -/
noncomputable def fwdAssign : (invBlock X C).Assignment (A ⊕ Fin (m₁ + m')) := fun idx =>
  match idx with
  | Sum.inl () => fun w => ∃ a b : A,
      w = (![Sum.inl a, Sum.inl b] : Fin 2 → A ⊕ Fin (m₁ + m')) ∧ a ≤ b
  | Sum.inr (Sum.inl i) => fun u => ∃ (k : Fin m₁) (ts : Fin ((taggedBlock X).arity i) → A),
      u = (Fin.cases (Sum.inr (Fin.castAdd m' k)) fun j => Sum.inl (ts j) :
        Fin ((taggedBlock X).arity i + 1) → A ⊕ Fin (m₁ + m')) ∧ enum k i ts
  | Sum.inr (Sum.inr (Sum.inl j)) => fun w => ∃ ps : Fin (C.arity j) → X.Map A ⊕ Fin m',
      (∀ l, w l = fwdEmb enum (ps l)) ∧ σ j ps
  | Sum.inr (Sum.inr (Sum.inr ())) => fun w => ∃ k : Fin m₁,
      w = fun _ => (Sum.inr (Fin.castAdd m' k) : A ⊕ Fin (m₁ + m'))

omit [L.IsRelational] [Finite A] in
theorem isName_fwd (v : A ⊕ Fin (m₁ + m')) :
    IsName (fwdAssign σ enum) v ↔ ∃ k : Fin m₁, v = Sum.inr (Fin.castAdd m' k) :=
  ⟨fun ⟨k, hk⟩ => ⟨k, congrFun hk (show Fin 1 from 0)⟩, fun ⟨k, hk⟩ => ⟨k, funext fun _ => hk⟩⟩

omit [L.IsRelational] [Finite A] in
theorem meaning_fwd (i : (taggedBlock X).ι) (v : A ⊕ Fin (m₁ + m'))
    (w : Fin ((taggedBlock X).arity i) → A ⊕ Fin (m₁ + m')) :
    meaningOfB (pullMeanPart (fwdAssign σ enum)) i v w ↔
      ∃ (k : Fin m₁) (ts : Fin ((taggedBlock X).arity i) → A),
        v = Sum.inr (Fin.castAdd m' k) ∧ (∀ j, w j = Sum.inl (ts j)) ∧ enum k i ts := by
  constructor
  · rintro ⟨k, ts, hu, hk⟩
    obtain ⟨hv, hw⟩ := fin_cases_inj hu
    exact ⟨k, ts, hv, fun j => congrFun hw j, hk⟩
  · rintro ⟨k, ts, rfl, hw, hk⟩
    refine ⟨k, ts, funext fun j => ?_, hk⟩
    induction j using Fin.cases with
    | zero => rfl
    | succ j => rw [Fin.cases_succ]; exact hw j

omit [L.IsRelational] [Finite A] in
/-- **Among the original elements and the names, the guess is the one the
bounded translation builds**, so everything proved of that one applies. -/
theorem restrict_fwd (σ₀ : (usedBlock C).Assignment (X.Map A)) :
    pullMeanPart (restrict (fwdAssign σ enum) (Fin.castAdd m')) =
      pullMeanPart (buildAssign σ₀ enum) := by
  funext i u
  refine propext ?_
  have hcast : ∀ (k : Fin m₁) (ts : Fin ((taggedBlock X).arity i) → A),
      (fun j => emb₁ (A := A) (Fin.castAdd m') ((Fin.cases (Sum.inr k) fun j => Sum.inl (ts j) :
        Fin ((taggedBlock X).arity i + 1) → A ⊕ Fin m₁) j)) =
        (Fin.cases (Sum.inr (Fin.castAdd m' k)) fun j => Sum.inl (ts j) :
          Fin ((taggedBlock X).arity i + 1) → A ⊕ Fin (m₁ + m')) := fun k ts =>
    funext fun j => by induction j using Fin.cases <;> rfl
  have hinj : Function.Injective (emb₁ (A := A) (Fin.castAdd (n := m₁) m')) :=
    Sum.map_injective.mpr ⟨Function.injective_id, Fin.castAdd_injective m₁ m'⟩
  constructor
  · rintro ⟨k, ts, hu, hk⟩
    refine ⟨k, ts, funext fun j => hinj ?_, hk⟩
    exact (congrFun hu j).trans (congrFun (hcast k ts) j).symm
  · rintro ⟨k, ts, rfl, hk⟩
    exact ⟨k, ts, hcast k ts, hk⟩

omit [L.IsRelational] [Finite A] in
theorem fwd_ord_iff (x y : A ⊕ Fin (m₁ + m')) :
    fwdAssign σ enum (Sum.inl ()) ![x, y] ↔
      ∃ a b : A, x = Sum.inl a ∧ y = Sum.inl b ∧ a ≤ b := by
  constructor
  · rintro ⟨a, b, hw, hab⟩
    refine ⟨a, b, ?_, ?_, hab⟩
    · simpa using congrFun hw (0 : Fin 2)
    · simpa using congrFun hw (1 : Fin 2)
  · rintro ⟨a, b, rfl, rfl, hab⟩
    exact ⟨a, b, rfl, hab⟩

omit [L.IsRelational] [Finite A] in
theorem fwd_le_iff (a b : A) : pullLe (fwdAssign σ enum) a b ↔ a ≤ b := by
  refine (fwd_ord_iff σ enum _ _).trans ⟨?_, fun h => ⟨a, b, rfl, rfl, h⟩⟩
  rintro ⟨a', b', ha, hb, hab⟩
  exact (Sum.inl_injective ha) ▸ (Sum.inl_injective hb) ▸ hab

omit [Finite A] in
/-- The guess satisfies the order guard. -/
theorem fwd_ordGuard :
    letI := (invBlock X C).structure₁ (L := newLang L) (fwdAssign σ enum)
    ((A ⊕ Fin (m₁ + m')) ⊨ extLinearGuard L (guessBlock X (usedBlock C))) := by
  let := (invBlock X C).structure₁ (L := newLang L) (fwdAssign σ enum)
  have hold : ∀ x : A ⊕ Fin (m₁ + m'), IsOld x → ∃ a : A, x = Sum.inl a := by
    intro x hx
    cases x with
    | inl a => exact ⟨a, rfl⟩
    | inr c => exact absurd hx (not_isOld_inr c)
  refine (realize_extLinearGuard A (m₁ + m') (fwdAssign σ enum)).mpr
    ⟨fun x y hxy => ?_, fun x hx => ?_, fun x y z hxy hyz => ?_, fun x y hxy hyx => ?_,
      fun x y hx hy => ?_⟩
  · obtain ⟨a, b, rfl, rfl, -⟩ := (fwd_ord_iff σ enum x y).mp hxy
    exact ⟨isOld_inl (m := m₁ + m') a, isOld_inl (m := m₁ + m') b⟩
  · obtain ⟨a, rfl⟩ := hold x hx
    exact (fwd_ord_iff σ enum _ _).mpr ⟨a, a, rfl, rfl, le_refl a⟩
  · obtain ⟨a, b, rfl, hb, hab⟩ := (fwd_ord_iff σ enum x y).mp hxy
    obtain ⟨b', c, hb', rfl, hbc⟩ := (fwd_ord_iff σ enum y z).mp hyz
    obtain rfl : b = b' := Sum.inl_injective (hb.symm.trans hb')
    exact (fwd_ord_iff σ enum _ _).mpr ⟨a, c, rfl, rfl, le_trans hab hbc⟩
  · obtain ⟨a, b, rfl, rfl, hab⟩ := (fwd_ord_iff σ enum x y).mp hxy
    obtain ⟨b', a', hb', ha', hba⟩ := (fwd_ord_iff σ enum _ _).mp hyx
    obtain rfl : b = b' := Sum.inl_injective hb'
    obtain rfl : a = a' := Sum.inl_injective ha'
    exact congrArg Sum.inl (le_antisymm hab hba)
  · obtain ⟨a, rfl⟩ := hold x hx
    obtain ⟨b, rfl⟩ := hold y hy
    rcases le_total a b with h | h
    · exact Or.inl ((fwd_ord_iff σ enum _ _).mpr ⟨a, b, rfl, rfl, h⟩)
    · exact Or.inr ((fwd_ord_iff σ enum _ _).mpr ⟨b, a, rfl, rfl, h⟩)

omit [L.IsRelational] [Finite A] in
theorem fwd_bij :
    Function.Bijective (meanAtB (pullMeanPart
      (restrict (fwdAssign σ enum) (Fin.castAdd m')))) := by
  rw [restrict_fwd σ enum fun _ _ => False]
  exact bijective_meanAtB_build _ enum

omit [L.IsRelational] [Finite A] in
/-- **The guess splits as the guards ask.** -/
theorem fwd_split :
    Split (fwdAssign σ enum) (Fin.castAdd m') (Fin.natAdd m₁) where
  inj₁ := Fin.castAdd_injective m₁ m'
  inj₂ := Fin.natAdd_injective m' m₁
  range₁ k := (isName_fwd σ enum _).trans
    ⟨fun ⟨k₁, h⟩ => ⟨k₁, (Sum.inr_injective h).symm⟩, fun ⟨k₁, h⟩ => ⟨k₁, congrArg Sum.inr h.symm⟩⟩
  range₂ k := by
    rw [isName_fwd]
    induction k using Fin.addCases with
    | left k₁ =>
      refine iff_of_false (fun h => h ⟨k₁, rfl⟩) ?_
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    | right j =>
      refine iff_of_true ?_ ⟨j, rfl⟩
      rintro ⟨k₁, hk⟩
      have := congrArg Fin.val (Sum.inr_injective hk)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  shaped i v w h := by
    obtain ⟨k, ts, rfl, hw, -⟩ := (meaning_fwd σ enum i v w).mp h
    exact ⟨(isName_fwd σ enum _).mpr ⟨k, rfl⟩,
      fun j => (hw j).symm ▸ isOld_inl (m := m₁ + m') (ts j)⟩
  new v h := by
    obtain ⟨k, rfl⟩ := (isName_fwd σ enum v).mp h
    exact not_isOld_inr _
  le a b := (fwd_le_iff σ enum a b).symm
  bij := fwd_bij σ enum

omit [L.IsRelational] in
/-- The value standing for an element, as the guards read it off the guess, is
the one the guess was built with. -/
theorem emb₂_fwd :
    emb₂ (fwdAssign σ enum) (Fin.castAdd m') (Fin.natAdd m₁) (fwd_bij σ enum) =
      fwdEmb enum := by
  funext q
  cases q with
  | inr j => rfl
  | inl p =>
    change emb₁ (Fin.castAdd m') (Sum.inr _) = Sum.inr (Fin.castAdd m' _)
    refine congrArg (fun k => (Sum.inr (Fin.castAdd m' k) : A ⊕ Fin (m₁ + m'))) ?_
    refine enum.injective ?_
    rw [enum.apply_symm_apply]
    have hk : ∀ k : Fin m₁, meanAssignEquiv (pullMeanPart
        (restrict (fwdAssign σ enum) (Fin.castAdd m'))) (fwd_bij σ enum) k = enum k := by
      intro k
      funext i ts
      refine propext ?_
      change meaningOfB (pullMeanPart (restrict (fwdAssign σ enum) (Fin.castAdd m'))) i
        (Sum.inr k) (fun j => Sum.inl (ts j)) ↔ enum k i ts
      refine Iff.trans (meaning_restrict _ _ i _ _) ?_
      refine (meaning_fwd σ enum i _ _).trans ⟨?_, fun h => ⟨k, ts, rfl, fun _ => rfl, h⟩⟩
      rintro ⟨k', ts', hk', hts, h⟩
      obtain rfl : k = k' := Fin.castAdd_injective m₁ m' (Sum.inr_injective hk')
      obtain rfl : ts = ts' := funext fun j => Sum.inl_injective (hts j)
      exact h
    exact (hk _).symm.trans (Equiv.apply_symm_apply _ (pointAssign p))

omit [L.IsRelational] [Finite A] in
theorem fwdEmb_injective : Function.Injective (fwdEmb (X := X) (m' := m') enum) := by
  rintro (p | j) (q | l) h
  · have h' : (Sum.inr (Fin.castAdd m' (enum.symm (pointAssign p))) : A ⊕ Fin (m₁ + m')) =
        Sum.inr (Fin.castAdd m' (enum.symm (pointAssign q))) := h
    exact congrArg Sum.inl (pointAssign_injective (enum.symm.injective
      (Fin.castAdd_injective m₁ m' (Sum.inr_injective h'))))
  · have h' : (Sum.inr (Fin.castAdd m' (enum.symm (pointAssign p))) : A ⊕ Fin (m₁ + m')) =
        Sum.inr (Fin.natAdd m₁ l) := h
    have := congrArg Fin.val (Sum.inr_injective h')
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · have h' : (Sum.inr (Fin.natAdd m₁ j) : A ⊕ Fin (m₁ + m')) =
        Sum.inr (Fin.castAdd m' (enum.symm (pointAssign q))) := h
    have := congrArg Fin.val (Sum.inr_injective h')
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · have h' : (Sum.inr (Fin.natAdd m₁ j) : A ⊕ Fin (m₁ + m')) = Sum.inr (Fin.natAdd m₁ l) := h
    exact congrArg Sum.inr (Fin.natAdd_injective m' m₁ (Sum.inr_injective h'))

omit [L.IsRelational] in
/-- The certificate the guess carries is the one it was built from. -/
theorem invCert_fwd :
    invCert (fwdAssign σ enum) (Fin.castAdd m') (Fin.natAdd m₁) (fwd_bij σ enum) = σ := by
  funext j ts
  refine propext ⟨?_, fun h => ⟨ts, fun l => congrFun (emb₂_fwd σ enum) (ts l), h⟩⟩
  rintro ⟨ps, hps, hσ⟩
  have hpt : ps = ts := funext fun l =>
    (fwdEmb_injective enum ((congrFun (emb₂_fwd σ enum) (ts l)).symm.trans (hps l))).symm
  exact hpt ▸ hσ

/-- **The guess satisfies the sentence**: the guards by construction, and the
kernel because the certificate it carries is the given one. -/
theorem invSentence_forward (φ : ((newLang X.E).sum C.lang).Sentence)
    (hφ : @Sentence.Realize _ (X.Map A ⊕ Fin m') (C.structure₁ (L := newLang X.E) σ) φ) :
    letI := (invBlock X C).structure₁ (L := newLang L) (fwdAssign σ enum)
    ((A ⊕ Fin (m₁ + m')) ⊨ invSentence X C φ) := by
  let := (invBlock X C).structure₁ (L := newLang L) (fwdAssign σ enum)
  have hs := fwd_split σ enum
  refine (Sentence.realize_inf _).mpr ⟨(Sentence.realize_inf _).mpr
    ⟨(Sentence.realize_inf _).mpr ⟨(Sentence.realize_inf _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact fwd_ordGuard σ enum
  · exact (realize_nameNewS _).mpr hs.new
  · exact (realize_meanShapedS _).mpr hs.shaped
  · refine (realize_meanGuardRelS _ _ hs.inj₁ hs.range₁).mpr ?_
    rw [restrict_fwd σ enum fun _ _ => False]
    exact (realize_pullMeanGuard (buildAssign (C := usedBlock C) (fun _ _ => False) enum)).mp
      (build_meanGuard _ enum)
  · refine (hs.realize_kernel φ).mpr ?_
    rw [invCert_fwd σ enum]
    exact hφ

end Forward

end ExpInvent

/-! ### The theorem -/

variable {L : Language.{0, 0}} [L.IsRelational] {P : DecisionProblem L}

open ExpInvent in
/-- **A problem that is recursively enumerable over an exponential expansion is
recursively enumerable**: the points of the expansion are invented values, as
for `DescriptiveComplexity.ExpDefinable.toSigmaSONewExp`, and the values the
source definition invents over the expansion are invented beside them. -/
theorem ExpDefinable.toSigmaSONew_of_RE (h : ExpDefinable RE P) : SigmaSONewDefinable P := by
  obtain ⟨X, Q, hQ, hX⟩ := h
  have hQ' : SigmaSONewDefinable Q := hQ
  obtain ⟨C, φ, hφ⟩ := hQ'
  refine ⟨invBlock X C, invSentence X C φ, ?_⟩
  intro A _ _ _
  constructor
  · intro hPA
    let := finiteLinearOrder A
    obtain ⟨m', σ, hσ⟩ := (hφ (X.Map A)).mp ((hX A).mp hPA)
    obtain ⟨enum⟩ : Nonempty (Fin (Nat.card ((taggedBlock X).Assignment A)) ≃
        (taggedBlock X).Assignment A) := by
      let := Fintype.ofFinite ((taggedBlock X).Assignment A)
      rw [Nat.card_eq_fintype_card]
      exact ⟨(Fintype.equivFin _).symm⟩
    exact ⟨_, fwdAssign σ enum, invSentence_forward σ enum φ hσ⟩
  · rintro ⟨M, ρ, hρ⟩
    obtain ⟨inst, h⟩ := invSentence_back φ ρ hρ
    let := inst
    obtain ⟨m', σ, hσ⟩ := h
    exact (hX A).mpr ((hφ (X.Map A)).mpr ⟨m', σ, hσ⟩)

/-- **`RE.exp ⊆ RE`**: value invention absorbs an exponential expansion. -/
theorem RE_exp_subset_RE : RE.exp ⊆ RE :=
  fun _ _ _ h => ExpDefinable.toSigmaSONew_of_RE h

end DescriptiveComplexity
