/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Reduction
public import DescriptiveComplexity.Hierarchy

/-!
# The CSP of a finite template is in NP

`DescriptiveComplexity.csp_mem_NP`: for a finite template `B` over a finite
vocabulary, `CSP(B)` is `Σ₁`-definable. The definition guesses one unary
relation per element `b` of `B`, the elements of the instance sent to `b`,
and checks first-order that every element is sent to exactly one element of
`B`, and that every constraint `R(x̄)` is sent to a tuple of `R` in `B`, a
disjunction over the finitely many such tuples
(`DescriptiveComplexity.CspNP.kernel`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace CspNP

open PPRed

variable {L : Language.{0, 0}} (B : Type) [L.Structure B] [Finite B]

/-- The guessed relations: one unary relation per element of the template. -/
@[reducible] def block : SOBlock where
  ι := B
  arity := fun _ => 1

/-- The vocabulary of the kernel. -/
abbrev kLang : Language := L.sum (block B).lang

variable {B}

/-- The guessed relation of `b`. -/
def colSym (b : B) : (block B).lang.Relations 1 := ⟨b, rfl⟩

/-- The guessed relation of `b`, in the vocabulary of the kernel. -/
abbrev kColSym (b : B) : (kLang (L := L) B).Relations 1 := Sum.inr (colSym b)

/-- “`x` is sent to `b`.” -/
noncomputable def colF {α : Type} (b : B) (t : (kLang (L := L) B).Term α) :
    (kLang (L := L) B).Formula α :=
  Relations.formula₁ (kColSym b) t

variable (B) in
open Classical in
/-- The kernel: every element is sent to exactly one element of `B`, and every
constraint to a tuple of its relation. -/
noncomputable def kernel [Finite (RelSym L)] : (kLang (L := L) B).Sentence :=
  Formula.iAlls (Fin 1) (Formula.iSup fun b : B => colF b (Term.var (Sum.inr 0))) ⊓
    Formula.iAlls (Fin 1) (Formula.iInf fun bb : B × B =>
      if bb.1 = bb.2 then ⊤
      else ∼(colF bb.1 (Term.var (Sum.inr 0)) ⊓ colF bb.2 (Term.var (Sum.inr 0)))) ⊓
    Formula.iInf fun R : RelSym L => Formula.iAlls (Fin R.1)
      ((Relations.formula (Sum.inl R.2) fun j => Term.var (Sum.inr j)).imp
        (Formula.iSup fun t : {t : Fin R.1 → B // RelMap R.2 t} =>
          Formula.iInf fun j => colF (t.val j) (Term.var (Sum.inr j))))

variable {A : Type} [L.Structure A]

theorem realize_kernel [Finite (RelSym L)] (ρ : (block B).Assignment A) :
    @Sentence.Realize (kLang (L := L) B) A (@sumStructure _ _ A _ ((block B).structure ρ))
      (kernel B) ↔
      (∀ x : A, ∃ b, ρ b ![x]) ∧ (∀ (x : A) (b b' : B), b ≠ b' → ¬(ρ b ![x] ∧ ρ b' ![x])) ∧
        ∀ (R : RelSym L) (x : Fin R.1 → A), RelMap R.2 x →
          ∃ t : Fin R.1 → B, RelMap R.2 t ∧ ∀ j, ρ (t j) ![x j] := by
  classical
  let := (block B).structure ρ
  have hcolF : ∀ (b : B) {α : Type} (t : (kLang (L := L) B).Term α) (v : α → A),
      (colF b t).Realize v ↔ ρ b ![t.realize v] := fun b α t v => by
    rw [colF, Formula.realize_rel₁]
    exact Iff.rfl
  have hite : ∀ (bb : B × B) (v : Empty ⊕ Fin 1 → A),
      (if bb.1 = bb.2 then (⊤ : (kLang (L := L) B).Formula (Empty ⊕ Fin 1))
        else ∼(colF bb.1 (Term.var (Sum.inr 0)) ⊓ colF bb.2 (Term.var (Sum.inr 0)))).Realize v ↔
        (bb.1 ≠ bb.2 → ¬(ρ bb.1 ![v (Sum.inr 0)] ∧ ρ bb.2 ![v (Sum.inr 0)])) := fun bb v => by
    split_ifs with h
    · simp [h]
    · simp only [Formula.realize_not, Formula.realize_inf, hcolF, Term.realize_var]
      exact ⟨fun h' _ => h', fun h' => h' h⟩
  simp only [kernel, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iSup, Formula.realize_iInf, hite, Formula.realize_imp, hcolF,
    Term.realize_var, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun x => h1 fun _ => x,
    fun x b b' hb => h2 (fun _ => x) (b, b') hb, fun R x hx => ?_⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨fun i => h1 (i 0), fun i bb hb => h2 (i 0) _ _ hb⟩, fun R x hx => ?_⟩⟩
  · obtain ⟨t, ht⟩ := h3 R x hx
    exact ⟨t.val, t.property, ht⟩
  · obtain ⟨t, ht, hj⟩ := h3 R x hx
    exact ⟨⟨t, ht⟩, hj⟩

end CspNP

open CspNP PPRed in
/-- **The CSP of a finite template is `Σ₁`-definable.** -/
theorem csp_sigmaSODefinable {L : Language.{0, 0}} [L.IsRelational] [Finite (RelSym L)]
    (B : Type) [L.Structure B] [Finite B] : SigmaSODefinable 1 (CSP (L := L) B) := by
  refine ⟨[block B], rfl, kernel B, fun A _ _ _ => ⟨fun ⟨f⟩ => ?_, fun ⟨ρ, hρ⟩ => ?_⟩⟩
  · refine ⟨fun b (w : Fin 1 → A) => f (w 0) = b, (realize_kernel _).mpr
      ⟨fun x => ⟨f x, rfl⟩, fun x b b' hb h => hb (h.1.symm.trans h.2), fun R x hx =>
        ⟨f ∘ x, f.map_rel R.2 x hx, fun _ => rfl⟩⟩⟩
  · obtain ⟨hcover, hexcl, hrel⟩ := (realize_kernel ρ).mp hρ
    choose c hc using hcover
    refine ⟨⟨c, fun f => isEmptyElim f, fun {n} R x hx => ?_⟩⟩
    obtain ⟨t, ht, hj⟩ := hrel ⟨n, R⟩ x hx
    have : c ∘ x = t := funext fun j => by
      by_contra h
      exact hexcl (x j) _ _ h ⟨hc (x j), hj j⟩
    change RelMap R (c ∘ x)
    rw [this]
    exact ht

/-- **The CSP of a finite template over a finite vocabulary is in NP.** -/
theorem csp_mem_NP {L : Language.{0, 0}} [L.IsRelational] [Finite (PPRed.RelSym L)]
    (B : Type) [L.Structure B] [Finite B] : CSP (L := L) B ∈ NP :=
  csp_sigmaSODefinable B

end DescriptiveComplexity
