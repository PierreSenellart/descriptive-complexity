/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
public import DescriptiveComplexity.Problems.SetFamily.Defs
public import DescriptiveComplexity.SecondOrder
import all DescriptiveComplexity.Problems.SetFamily.Defs

/-!
# The set family is existential second-order definable

The membership half of the NP-completeness of Set Cover and Set Packing:
both are `Σ₁`-definable in the sense of `DescriptiveComplexity.SecondOrder`
(`DescriptiveComplexity.setCover_sigmaSODefinable`,
`DescriptiveComplexity.setPacking_sigmaSODefinable`). Hitting Set needs no definition
of its own: it FO-reduces to Set Cover
(`DescriptiveComplexity.Problems.SetFamily.Reductions`).

The two definitions share everything but their goal clause. A single
existential block (`DescriptiveComplexity.familyGuessBlock`) guesses a unary
relation – the subfamily – and a binary one – an injection witnessing the
threshold – and the first-order kernel is a conjunction of clauses built from
a common kit:

* `DescriptiveComplexity.sfFamClause`: the guessed subfamily consists of sets of the
  family (shared);
* the goal clause: `DescriptiveComplexity.sfCoverClause` (every ground element belongs
  to a guessed set) for Set Cover, `DescriptiveComplexity.sfDisjClause` (no ground
  element belongs to two distinct guessed sets) for Set Packing;
* the threshold clauses `DescriptiveComplexity.sfGuessToMarkedClause` (Set Cover, an
  upper bound: the subfamily injects into the marked set) or
  `DescriptiveComplexity.sfMarkedToGuessClause` (Set Packing, a lower bound: the marked
  set injects into the subfamily), together with the shared injectivity clause
  `DescriptiveComplexity.sfInjClause`.

The direction of the injection is the *only* semantic difference the threshold
makes, which is exactly what the embedding forms of
`DescriptiveComplexity.Problems.SetFamily.Defs`
(`DescriptiveComplexity.coversOn_iff_embedding`,
`DescriptiveComplexity.packsOn_iff_embedding`) say. This mirrors
`DescriptiveComplexity.clique_sigmaSODefinable`, whose threshold is a lower bound like
Set Packing's.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure SOBlock

section SigmaOne

/-- The single existential block shared by the `Σ₁` definitions of the set
family: a unary relation variable (the guessed subfamily) and a binary one
(the injection witnessing the threshold). -/
fo_block familyGuessBlock over Language.setSystem ss into setFamilySOLang with sf where
  /-- The guessed subfamily. -/
  guess : 1
  /-- The injection witnessing the threshold. -/
  inj : 2

/-! ### The clauses -/

/-- Kernel clause: the guessed subfamily consists of sets of the family. -/
noncomputable def sfFamClause : setFamilySOLang.Sentence :=
  fo% ∀ s, sfGuessSym(s) → sfFamSym(s)

/-- Kernel clause (Set Cover): every ground element belongs to a guessed
set. -/
noncomputable def sfCoverClause : setFamilySOLang.Sentence :=
  fo% ∀ x, sfElemSym(x) → ∃ s, sfGuessSym(s) ∧ sfMemSym(x, s)

/-- Kernel clause (Set Packing): no ground element belongs to two distinct
guessed sets. -/
noncomputable def sfDisjClause : setFamilySOLang.Sentence :=
  fo% ∀ s s' x,
    ((sfGuessSym(s) ∧ sfGuessSym(s')) ∧ ¬ s ≐ s') ∧ sfElemSym(x) →
      ¬ (sfMemSym(x, s) ∧ sfMemSym(x, s'))

/-- Kernel clause (Set Cover's threshold, an upper bound): the guessed
injection maps every member of the subfamily to a marked element. -/
private noncomputable def sfGuessToMarkedClause : setFamilySOLang.Sentence :=
  fo% ∀ s, sfGuessSym(s) → ∃ y, sfInjSym(s, y) ∧ sfMarkedSym(y)

/-- Kernel clause (Set Packing's threshold, a lower bound): the guessed
injection maps every marked element to a member of the subfamily. -/
private noncomputable def sfMarkedToGuessClause : setFamilySOLang.Sentence :=
  fo% ∀ y, sfMarkedSym(y) → ∃ s, sfInjSym(y, s) ∧ sfGuessSym(s)

/-- Kernel clause: the guessed injection is injective. -/
private noncomputable def sfInjClause : setFamilySOLang.Sentence :=
  fo% ∀ x x' y, sfInjSym(x, y) ∧ sfInjSym(x', y) → x ≐ x'

/-- The kernel of the `Σ₁` definition of Set Cover. -/
private noncomputable def setCoverKernel : setFamilySOLang.Sentence :=
  sfFamClause ⊓ (sfCoverClause ⊓ (sfGuessToMarkedClause ⊓ sfInjClause))

/-- The first-order kernel of the `Σ₁` definition of Exact Cover: the same
kit again, this time asking for a subfamily that both covers and is pairwise
disjoint – and, exactness replacing the threshold, no injection clause. -/
noncomputable def exactCoverKernel : setFamilySOLang.Sentence :=
  sfFamClause ⊓ (sfCoverClause ⊓ sfDisjClause)

/-- Kernel clause: the binary relation variable of the block is empty. Exact
Cover does not use it, and a definition that *counts* the witnesses has to say
so, or each exact cover would be counted once per binary relation. -/
noncomputable def sfNoInjClause : setFamilySOLang.Sentence :=
  fo% ∀ x y, ¬ sfInjSym(x, y)

/-- The kernel of the witness-counting definition of Exact Cover: the kernel of
its `Σ₁` definition, with the unused relation variable pinned. -/
noncomputable def sharpExactCoverKernel : setFamilySOLang.Sentence :=
  exactCoverKernel ⊓ sfNoInjClause

/-- Kernel clause (Set Splitting): every set of the family contains a
colored ground element. -/
noncomputable def sfSplitInClause : setFamilySOLang.Sentence :=
  fo% ∀ f, sfFamSym(f) → ∃ x, (sfElemSym(x) ∧ sfMemSym(x, f)) ∧ sfGuessSym(x)

/-- Kernel clause (Set Splitting): every set of the family contains an
uncolored ground element. -/
noncomputable def sfSplitOutClause : setFamilySOLang.Sentence :=
  fo% ∀ f, sfFamSym(f) → ∃ x, (sfElemSym(x) ∧ sfMemSym(x, f)) ∧ ¬ sfGuessSym(x)

/-- The first-order kernel of the `Σ₁` definition of Set Splitting: the
guessed relation is read as one color class, and every set of the family
meets it and its complement. -/
noncomputable def setSplittingKernel : setFamilySOLang.Sentence :=
  sfSplitInClause ⊓ sfSplitOutClause

/-- Kernel clause: the guessed relation holds only of ground elements. -/
noncomputable def sfGuessElemClause : setFamilySOLang.Sentence :=
  fo% ∀ x, sfGuessSym(x) → sfElemSym(x)

/-- The kernel of the witness-counting definition of Set Splitting: a color
class of ground elements splitting every set, the unused relation variable
pinned. -/
noncomputable def sharpSetSplittingKernel : setFamilySOLang.Sentence :=
  setSplittingKernel ⊓ (sfGuessElemClause ⊓ sfNoInjClause)

/-- The kernel of the `Σ₁` definition of Set Packing. -/
private noncomputable def setPackingKernel : setFamilySOLang.Sentence :=
  sfFamClause ⊓ (sfDisjClause ⊓ (sfMarkedToGuessClause ⊓ sfInjClause))

/-! ### Realization of the clauses -/

section Realize

variable {A : Type} [Language.setSystem.Structure A] (ρ : familyGuessBlock.Assignment A)

/-- Realization at a set system expanded by an assignment of the block. -/
abbrev SFRealize (φ : setFamilySOLang.Sentence) : Prop :=
  @Sentence.Realize setFamilySOLang A
    (@sumStructure _ _ A _ (familyGuessBlock.structure ρ)) φ

private theorem realize_sfFamClause :
    SFRealize ρ sfFamClause ↔ ∀ s : A, ρ .guess ![s] → SSFam s := by
  let := familyGuessBlock.structure ρ
  have hsub : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  rw [sfFamClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inr, Language.relMap_sumInl, hsub]
  exact ⟨fun h s hs => h (fun _ => s) hs, fun h i hi => h (i 0) hi⟩

private theorem realize_sfCoverClause :
    SFRealize ρ sfCoverClause ↔ ∀ x : A, SSElem x → ∃ s : A, ρ .guess ![s] ∧ SSMem x s := by
  let := familyGuessBlock.structure ρ
  have hsub : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  rw [sfCoverClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl, hsub]
  constructor
  · intro h x hx
    obtain ⟨s, hs1, hs2⟩ := h (fun _ => x) hx
    exact ⟨s 0, hs1, hs2⟩
  · intro h i hi
    obtain ⟨s, hs1, hs2⟩ := h (i 0) hi
    exact ⟨fun _ => s, hs1, hs2⟩

private theorem realize_sfDisjClause :
    SFRealize ρ sfDisjClause ↔ ∀ s s' x : A, ρ .guess ![s] → ρ .guess ![s'] → s ≠ s' →
      SSElem x → ¬(SSMem x s ∧ SSMem x s') := by
  let := familyGuessBlock.structure ρ
  have hsub : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  rw [sfDisjClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Language.relMap_sumInl, hsub]
  exact ⟨fun h s s' x hs hs' hne hx => h ![s, s', x] ⟨⟨⟨hs, hs'⟩, hne⟩, hx⟩,
    fun h i hi => h (i 0) (i 1) (i 2) hi.1.1.1 hi.1.1.2 hi.1.2 hi.2⟩

private theorem realize_sfGuessToMarkedClause :
    SFRealize ρ sfGuessToMarkedClause ↔
      ∀ s : A, ρ .guess ![s] → ∃ y : A, ρ .inj ![s, y] ∧ SSMarked y := by
  let := familyGuessBlock.structure ρ
  have hsubG : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  have hsubI : ∀ (w : Fin 2 → A),
      RelMap (L := setFamilySOLang) (M := A) sfInjSym w ↔ ρ .inj w := fun _ => Iff.rfl
  rw [sfGuessToMarkedClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl, hsubG, hsubI]
  constructor
  · intro h s hs
    obtain ⟨y, hy1, hy2⟩ := h (fun _ => s) hs
    exact ⟨y 0, hy1, hy2⟩
  · intro h i hi
    obtain ⟨y, hy1, hy2⟩ := h (i 0) hi
    exact ⟨fun _ => y, hy1, hy2⟩

private theorem realize_sfMarkedToGuessClause :
    SFRealize ρ sfMarkedToGuessClause ↔
      ∀ y : A, SSMarked y → ∃ s : A, ρ .inj ![y, s] ∧ ρ .guess ![s] := by
  let := familyGuessBlock.structure ρ
  have hsubG : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  have hsubI : ∀ (w : Fin 2 → A),
      RelMap (L := setFamilySOLang) (M := A) sfInjSym w ↔ ρ .inj w := fun _ => Iff.rfl
  rw [sfMarkedToGuessClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl, hsubG, hsubI]
  constructor
  · intro h y hy
    obtain ⟨s, hs1, hs2⟩ := h (fun _ => y) hy
    exact ⟨s 0, hs1, hs2⟩
  · intro h i hi
    obtain ⟨s, hs1, hs2⟩ := h (i 0) hi
    exact ⟨fun _ => s, hs1, hs2⟩

private theorem realize_sfInjClause :
    SFRealize ρ sfInjClause ↔ ∀ x x' y : A, ρ .inj ![x, y] → ρ .inj ![x', y] → x = x' := by
  let := familyGuessBlock.structure ρ
  have hsubI : ∀ (w : Fin 2 → A),
      RelMap (L := setFamilySOLang) (M := A) sfInjSym w ↔ ρ .inj w := fun _ => Iff.rfl
  rw [sfInjClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_rel₂, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, hsubI]
  exact ⟨fun h x x' y hxy hx'y => h ![x, x', y] ⟨hxy, hx'y⟩,
    fun h i hi => h (i 0) (i 1) (i 2) hi.1 hi.2⟩

/-- Realization of the Set Cover kernel: the guessed subfamily consists of
sets and covers every element, and the guessed binary relation injects it into
the marked set. -/
private theorem realize_setCoverKernel :
    SFRealize ρ setCoverKernel ↔
      (∀ s : A, ρ .guess ![s] → SSFam s) ∧
        (∀ x : A, SSElem x → ∃ s : A, ρ .guess ![s] ∧ SSMem x s) ∧
        (∀ s : A, ρ .guess ![s] → ∃ y : A, ρ .inj ![s, y] ∧ SSMarked y) ∧
        ∀ x x' y : A, ρ .inj ![x, y] → ρ .inj ![x', y] → x = x' := by
  rw [setCoverKernel]
  simp only [SFRealize, Sentence.Realize, Formula.realize_inf]
  exact and_congr (realize_sfFamClause ρ)
    (and_congr (realize_sfCoverClause ρ)
      (and_congr (realize_sfGuessToMarkedClause ρ) (realize_sfInjClause ρ)))

/-- Realization of the Set Packing kernel: the guessed subfamily consists of
pairwise disjoint sets, and the guessed binary relation injects the marked set
into it. -/
private theorem realize_setPackingKernel :
    SFRealize ρ setPackingKernel ↔
      (∀ s : A, ρ .guess ![s] → SSFam s) ∧
        (∀ s s' x : A, ρ .guess ![s] → ρ .guess ![s'] → s ≠ s' → SSElem x →
          ¬(SSMem x s ∧ SSMem x s')) ∧
        (∀ y : A, SSMarked y → ∃ s : A, ρ .inj ![y, s] ∧ ρ .guess ![s]) ∧
        ∀ x x' y : A, ρ .inj ![x, y] → ρ .inj ![x', y] → x = x' := by
  rw [setPackingKernel]
  simp only [SFRealize, Sentence.Realize, Formula.realize_inf]
  exact and_congr (realize_sfFamClause ρ)
    (and_congr (realize_sfDisjClause ρ)
      (and_congr (realize_sfMarkedToGuessClause ρ) (realize_sfInjClause ρ)))

/-- Realization of the Exact Cover kernel: the guessed subfamily consists of
sets of the family, covers every ground element, and no element belongs to two
distinct members. -/
private theorem realize_exactCoverKernel :
    SFRealize ρ exactCoverKernel ↔
      (∀ s : A, ρ .guess ![s] → SSFam s) ∧
        (∀ x : A, SSElem x → ∃ s : A, ρ .guess ![s] ∧ SSMem x s) ∧
        ∀ s s' x : A, ρ .guess ![s] → ρ .guess ![s'] → s ≠ s' → SSElem x →
          ¬(SSMem x s ∧ SSMem x s') := by
  rw [exactCoverKernel]
  simp only [SFRealize, Sentence.Realize, Formula.realize_inf]
  exact and_congr (realize_sfFamClause ρ)
    (and_congr (realize_sfCoverClause ρ) (realize_sfDisjClause ρ))

private theorem realize_sfNoInjClause :
    SFRealize ρ sfNoInjClause ↔ ∀ x y : A, ¬ρ .inj ![x, y] := by
  let := familyGuessBlock.structure ρ
  have hsubI : ∀ (w : Fin 2 → A),
      RelMap (L := setFamilySOLang) (M := A) sfInjSym w ↔ ρ .inj w := fun _ => Iff.rfl
  rw [sfNoInjClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_not,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, hsubI]
  exact ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩

/-- Realization of the counting kernel of Exact Cover: the guessed subfamily is
an exact cover, and the unused relation variable is empty. -/
theorem realize_sharpExactCoverKernel :
    (@Sentence.Realize setFamilySOLang A
        (@sumStructure _ _ A _ (familyGuessBlock.structure ρ)) sharpExactCoverKernel) ↔
      ExactCoverBy (SSElem (A := A)) SSFam SSMem (fun s => ρ .guess ![s]) ∧
        ∀ x y : A, ¬ρ .inj ![x, y] := by
  have h1 := realize_exactCoverKernel ρ
  have h2 := realize_sfNoInjClause ρ
  let := familyGuessBlock.structure ρ
  rw [sharpExactCoverKernel, Sentence.Realize, Formula.realize_inf]
  refine and_congr (h1.trans ?_) h2
  exact ⟨fun ⟨hf, hc, hd⟩ => ⟨hf, hc, fun s s' hs hs' hne x hx => hd s s' x hs hs' hne hx⟩,
    fun ⟨hf, hc, hd⟩ => ⟨hf, hc, fun s s' x hs hs' hne hx => hd s s' hs hs' hne x hx⟩⟩

private theorem realize_sfSplitInClause :
    SFRealize ρ sfSplitInClause ↔
      ∀ f : A, SSFam f → ∃ x : A, SSElem x ∧ SSMem x f ∧ ρ .guess ![x] := by
  let := familyGuessBlock.structure ρ
  have hsub : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  rw [sfSplitInClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel₁, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Language.relMap_sumInl, hsub]
  constructor
  · intro h f hf
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := h (fun _ => f) hf
    exact ⟨x 0, hx1, hx2, hx3⟩
  · intro h i hi
    obtain ⟨x, hx1, hx2, hx3⟩ := h (i 0) hi
    exact ⟨fun _ => x, ⟨hx1, hx2⟩, hx3⟩

private theorem realize_sfSplitOutClause :
    SFRealize ρ sfSplitOutClause ↔
      ∀ f : A, SSFam f → ∃ x : A, SSElem x ∧ SSMem x f ∧ ¬ρ .guess ![x] := by
  let := familyGuessBlock.structure ρ
  have hsub : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  rw [sfSplitOutClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Language.relMap_sumInl, hsub]
  constructor
  · intro h f hf
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := h (fun _ => f) hf
    exact ⟨x 0, hx1, hx2, hx3⟩
  · intro h i hi
    obtain ⟨x, hx1, hx2, hx3⟩ := h (i 0) hi
    exact ⟨fun _ => x, ⟨hx1, hx2⟩, hx3⟩

/-- Realization of the Set Splitting kernel. -/
private theorem realize_setSplittingKernel :
    SFRealize ρ setSplittingKernel ↔
      (∀ f : A, SSFam f → ∃ x : A, SSElem x ∧ SSMem x f ∧ ρ .guess ![x]) ∧
        ∀ f : A, SSFam f → ∃ x : A, SSElem x ∧ SSMem x f ∧ ¬ρ .guess ![x] := by
  rw [setSplittingKernel]
  simp only [SFRealize, Sentence.Realize, Formula.realize_inf]
  exact and_congr (realize_sfSplitInClause ρ) (realize_sfSplitOutClause ρ)

private theorem realize_sfGuessElemClause :
    SFRealize ρ sfGuessElemClause ↔ ∀ x : A, ρ .guess ![x] → SSElem x := by
  let := familyGuessBlock.structure ρ
  have hsub : ∀ (w : Fin 1 → A),
      RelMap (L := setFamilySOLang) (M := A) sfGuessSym w ↔ ρ .guess w := fun _ => Iff.rfl
  rw [sfGuessElemClause]
  simp only [SFRealize, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inr, Language.relMap_sumInl, hsub]
  constructor
  · intro h x hx
    exact h (fun _ => x) hx
  · intro h i hi
    have hi' : ρ .guess ![i 0] := by
      convert hi using 2
    exact h (i 0) hi'

/-- Realization of the counting kernel of Set Splitting. -/
theorem realize_sharpSetSplittingKernel :
    (@Sentence.Realize setFamilySOLang A
        (@sumStructure _ _ A _ (familyGuessBlock.structure ρ)) sharpSetSplittingKernel) ↔
      ((∀ f : A, SSFam f → ∃ x : A, SSElem x ∧ SSMem x f ∧ ρ .guess ![x]) ∧
        ∀ f : A, SSFam f → ∃ x : A, SSElem x ∧ SSMem x f ∧ ¬ρ .guess ![x]) ∧
      (∀ x : A, ρ .guess ![x] → SSElem x) ∧ ∀ x y : A, ¬ρ .inj ![x, y] := by
  have h1 := realize_setSplittingKernel ρ
  have h2 := realize_sfGuessElemClause ρ
  have h3 := realize_sfNoInjClause ρ
  let := familyGuessBlock.structure ρ
  rw [sharpSetSplittingKernel, Sentence.Realize, Formula.realize_inf, Formula.realize_inf]
  exact and_congr h1 (and_congr h2 h3)

end Realize

/-! ### The two definitions -/

/-- **Set Cover is `Σ₁`-definable**: existentially guess the covering
subfamily and an injection of it into the marked set, then check both
first-order. Since NP is defined as `Σ₁`-definability, this is the membership
half of the NP-completeness of Set Cover. -/
theorem setCover_sigmaSODefinable : SigmaSODefinable 1 SetCover := by
  refine ⟨[familyGuessBlock], rfl, setCoverKernel, ?_⟩
  intro A _ _ _
  constructor
  · rintro ⟨-, hsc⟩
    obtain ⟨G, hGfam, hcov, ⟨e⟩⟩ := (coversOn_iff_embedding _ _ _ _).mp hsc
    refine ⟨fun i => match i with
      | .guess => fun w : Fin 1 → A => G (w 0)
      | .inj => fun w : Fin 2 → A =>
          ∃ h : G (w 0), (e ⟨w 0, h⟩ : {x // SSMarked x}).val = w 1, ?_⟩
    refine (realize_setCoverKernel _).mpr
      ⟨fun s hs => hGfam s hs, fun x hx => hcov x hx,
        fun s hs => ⟨(e ⟨s, hs⟩).val, ⟨hs, rfl⟩, (e ⟨s, hs⟩).property⟩, ?_⟩
    rintro s s' y ⟨h, hs⟩ ⟨h', hs'⟩
    exact congrArg Subtype.val (e.injective (Subtype.ext (hs.trans hs'.symm)))
  · rintro ⟨ρ, hρ⟩
    obtain ⟨h1, h2, h3, h4⟩ := (realize_setCoverKernel ρ).mp hρ
    have hch : ∀ s : {x : A // ρ .guess ![x]},
        ∃ y : A, ρ .inj ![s.val, y] ∧ SSMarked y := fun s => h3 s.val s.property
    choose f hf1 hf2 using hch
    refine ⟨‹Finite A›, (coversOn_iff_embedding _ _ _ _).mpr
      ⟨fun a => ρ .guess ![a], fun s hs => h1 s hs, fun x hx => h2 x hx,
        ⟨⟨fun s => ⟨f s, hf2 s⟩, fun s s' hss' => ?_⟩⟩⟩⟩
    have hval : f s = f s' := congrArg Subtype.val hss'
    refine Subtype.ext (h4 s.val s'.val (f s) (hf1 s) ?_)
    rw [hval]
    exact hf1 s'

/-- **Set Packing is `Σ₁`-definable**: existentially guess the packing and an
injection of the marked set into it, then check both first-order. Since NP is
defined as `Σ₁`-definability, this is the membership half of the
NP-completeness of Set Packing. -/
theorem setPacking_sigmaSODefinable : SigmaSODefinable 1 SetPacking := by
  refine ⟨[familyGuessBlock], rfl, setPackingKernel, ?_⟩
  intro A _ _ _
  constructor
  · rintro ⟨-, hsp⟩
    obtain ⟨G, hGfam, hdisj, ⟨e⟩⟩ := (packsOn_iff_embedding _ _ _ _).mp hsp
    refine ⟨fun i => match i with
      | .guess => fun w : Fin 1 → A => G (w 0)
      | .inj => fun w : Fin 2 → A =>
          ∃ h : SSMarked (w 0), (e ⟨w 0, h⟩ : {s // G s}).val = w 1, ?_⟩
    refine (realize_setPackingKernel _).mpr
      ⟨fun s hs => hGfam s hs, fun s s' x hs hs' hne hx => hdisj s s' hs hs' hne x hx,
        fun y hy => ⟨(e ⟨y, hy⟩).val, ⟨hy, rfl⟩, (e ⟨y, hy⟩).property⟩, ?_⟩
    rintro y y' s ⟨h, hs⟩ ⟨h', hs'⟩
    exact congrArg Subtype.val (e.injective (Subtype.ext (hs.trans hs'.symm)))
  · rintro ⟨ρ, hρ⟩
    obtain ⟨h1, h2, h3, h4⟩ := (realize_setPackingKernel ρ).mp hρ
    have hch : ∀ y : {x : A // SSMarked x},
        ∃ s : A, ρ .inj ![y.val, s] ∧ ρ .guess ![s] := fun y => h3 y.val y.property
    choose f hf1 hf2 using hch
    refine ⟨‹Finite A›, (packsOn_iff_embedding _ _ _ _).mpr
      ⟨fun a => ρ .guess ![a], fun s hs => h1 s hs,
        fun s s' hs hs' hne x hx => h2 s s' x hs hs' hne hx,
        ⟨⟨fun y => ⟨f y, hf2 y⟩, fun y y' hyy' => ?_⟩⟩⟩⟩
    have hval : f y = f y' := congrArg Subtype.val hyy'
    refine Subtype.ext (h4 y.val y'.val (f y) (hf1 y) ?_)
    rw [hval]
    exact hf1 y'

end SigmaOne

/-- **Exact Cover is `Σ₁`-definable**: existentially guess the subfamily and
check first-order that it covers every ground element and that no element is
covered twice. Since NP is defined as `Σ₁`-definability, this is the
membership half of the NP-completeness of Exact Cover. -/
theorem exactCover_sigmaSODefinable : SigmaSODefinable 1 ExactCover := by
  refine ⟨[familyGuessBlock], rfl, exactCoverKernel, ?_⟩
  intro A _ _ _
  constructor
  · rintro ⟨G, hGfam, hcov, hdisj⟩
    refine ⟨fun i => match i with
      | .guess => fun w : Fin 1 → A => G (w 0)
      | .inj => fun _ : Fin 2 → A => False, ?_⟩
    exact (realize_exactCoverKernel _).mpr
      ⟨fun s hs => hGfam s hs, fun x hx => hcov x hx,
        fun s s' x hs hs' hne hx => hdisj s s' hs hs' hne x hx⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hGfam, hcov, hdisj⟩ := (realize_exactCoverKernel ρ).mp hρ
    exact ⟨fun s => ρ .guess ![s], hGfam, hcov,
      fun s s' hs hs' hne x hx => hdisj s s' x hs hs' hne hx⟩

/-- **Set Splitting is `Σ₁`-definable**: existentially guess one color class
and check first-order that every set of the family meets it and its
complement. -/
theorem setSplitting_sigmaSODefinable : SigmaSODefinable 1 SetSplitting := by
  refine ⟨[familyGuessBlock], rfl, setSplittingKernel, ?_⟩
  intro A _ _ _
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun i => match i with
      | .guess => fun w : Fin 1 → A => S (w 0)
      | .inj => fun _ : Fin 2 → A => False, ?_⟩
    exact (realize_setSplittingKernel _).mpr
      ⟨fun f hf => (hS f hf).1, fun f hf => (hS f hf).2⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hin, hout⟩ := (realize_setSplittingKernel ρ).mp hρ
    exact ⟨fun x => ρ .guess ![x], fun f hf => ⟨hin f hf, hout f hf⟩⟩

end DescriptiveComplexity
