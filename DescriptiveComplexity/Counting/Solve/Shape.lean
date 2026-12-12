/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.Graph
public import DescriptiveComplexity.Defines

/-!
# The shape of a stage is said by one formula

`DescriptiveComplexity.GaussJordan.defines_newP`: over any family of
structures, the predicate `DescriptiveComplexity.GaussJordan.NewP` of a stage
of Gauss–Jordan elimination is said by one formula as soon as its parameters
are – the graphs of the matrix and of the column, the test of zero, the
arithmetic, and the lexicographic order of the indices – whatever the
variables they are read at. Indices are `s`-tuples and values `ℓ`-tuples of
elements; every parameter may also read a context of variables (`γ`): the
prime, the stage, the column.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace GaussJordan

open FirstOrder Language

universe u

variable {M : Language.{0, 0}} {E : Type u} {car : E → Type} {str : ∀ e, M.Structure (car e)}
  [∀ e, LinearOrder (car e)] {γ : Type} {s ℓ : ℕ}

/-- The parameters of the shape of a stage, over a family of structures, each
said by one formula at any variables: what
`DescriptiveComplexity.GaussJordan.defines_newP` needs. -/
structure ShapeDefs (car : E → Type) (str : ∀ e, M.Structure (car e))
    [∀ e, LinearOrder (car e)] (γ : Type) (s ℓ : ℕ) where
  /-- The graph of the matrix. -/
  prev : ∀ e, (γ → car e) → (Fin s → car e) → (Fin s → car e) → (Fin ℓ → car e) → Prop
  /-- The graph of the column. -/
  col : ∀ e, (γ → car e) → (Fin s → car e) → (Fin ℓ → car e) → Prop
  /-- The test of zero. -/
  nz : ∀ e, (γ → car e) → (Fin ℓ → car e) → Prop
  /-- The inverse. -/
  inv : ∀ e, (γ → car e) → (Fin ℓ → car e) → (Fin ℓ → car e) → Prop
  /-- The product. -/
  mul : ∀ e, (γ → car e) → (Fin ℓ → car e) → (Fin ℓ → car e) → (Fin ℓ → car e) → Prop
  /-- The sum. -/
  add : ∀ e, (γ → car e) → (Fin ℓ → car e) → (Fin ℓ → car e) → (Fin ℓ → car e) → Prop
  prev_def : ∀ {α : Type} (c : γ → α) (is js : Fin s → α) (us : Fin ℓ → α),
    Defines car str fun e v => prev e (v ∘ c) (v ∘ is) (v ∘ js) (v ∘ us)
  col_def : ∀ {α : Type} (c : γ → α) (is : Fin s → α) (us : Fin ℓ → α),
    Defines car str fun e v => col e (v ∘ c) (v ∘ is) (v ∘ us)
  nz_def : ∀ {α : Type} (c : γ → α) (us : Fin ℓ → α),
    Defines car str fun e v => nz e (v ∘ c) (v ∘ us)
  inv_def : ∀ {α : Type} (c : γ → α) (xs ys : Fin ℓ → α),
    Defines car str fun e v => inv e (v ∘ c) (v ∘ xs) (v ∘ ys)
  mul_def : ∀ {α : Type} (c : γ → α) (xs ys zs : Fin ℓ → α),
    Defines car str fun e v => mul e (v ∘ c) (v ∘ xs) (v ∘ ys) (v ∘ zs)
  add_def : ∀ {α : Type} (c : γ → α) (xs ys zs : Fin ℓ → α),
    Defines car str fun e v => add e (v ∘ c) (v ∘ xs) (v ∘ ys) (v ∘ zs)
  /-- The lexicographic order of the indices. -/
  le_def : ∀ {α : Type} (xs ys : Fin s → α),
    Defines car str fun e (v : α → car e) => toLex (v ∘ xs) ≤ toLex (v ∘ ys)

variable (D : ShapeDefs car str γ s ℓ)

namespace ShapeDefs

/-- The parameters at a context, as predicates on indices and values. -/
abbrev Prev (e : E) (c : γ → car e) : Lex (Fin s → car e) → Lex (Fin s → car e) →
    (Fin ℓ → car e) → Prop :=
  fun I J U => D.prev e c (ofLex I) (ofLex J) U

/-- The column at a context. -/
abbrev Col (e : E) (c : γ → car e) : Lex (Fin s → car e) → (Fin ℓ → car e) → Prop :=
  fun I U => D.col e c (ofLex I) U

omit [∀ e, LinearOrder (car e)] in
/-- Some index. -/
private theorem exI {α : Type} {Q : ∀ e, (α → car e) → Lex (Fin s → car e) → Prop}
    (h : Defines (α := α ⊕ Fin s) car str fun e v => Q e (v ∘ Sum.inl) (toLex (v ∘ Sum.inr))) :
    Defines car str fun e v => ∃ I : Lex (Fin s → car e), Q e v I :=
  (Defines.exT (β := Fin s) (Q := fun e v w => Q e v (toLex w)) h).congr fun _ _ =>
    ⟨fun ⟨I, hI⟩ => ⟨ofLex I, hI⟩, fun ⟨w, hw⟩ => ⟨toLex w, hw⟩⟩

omit [∀ e, LinearOrder (car e)] in
/-- Every index. -/
private theorem allI {α : Type} {Q : ∀ e, (α → car e) → Lex (Fin s → car e) → Prop}
    (h : Defines (α := α ⊕ Fin s) car str fun e v => Q e (v ∘ Sum.inl) (toLex (v ∘ Sum.inr))) :
    Defines car str fun e v => ∀ I : Lex (Fin s → car e), Q e v I :=
  (Defines.allT (β := Fin s) (Q := fun e v w => Q e v (toLex w)) h).congr fun _ _ =>
    ⟨fun h w => h (toLex w), fun h I => h (ofLex I)⟩

omit [∀ e, LinearOrder (car e)] in
/-- Some value. -/
private theorem exV {α : Type} {Q : ∀ e, (α → car e) → (Fin ℓ → car e) → Prop}
    (h : Defines (α := α ⊕ Fin ℓ) car str fun e v => Q e (v ∘ Sum.inl) (v ∘ Sum.inr)) :
    Defines car str fun e v => ∃ U : Fin ℓ → car e, Q e v U :=
  Defines.exT h

omit [∀ e, LinearOrder (car e)] in
/-- Equality of two indices. -/
private theorem eqI {α : Type} (xs ys : Fin s → α) :
    Defines car str fun e (v : α → car e) => toLex (v ∘ xs) = toLex (v ∘ ys) :=
  (Defines.eqT xs ys).congr fun _ _ => toLex_inj

/-- **The pivot predicate is said by one formula.** -/
theorem defines_pivP {α : Type} (c : γ → α) (ks is : Fin s → α) :
    Defines car str fun e (v : α → car e) =>
      PivP (D.Prev e (v ∘ c)) (D.nz e (v ∘ c)) (toLex (v ∘ ks)) (toLex (v ∘ is)) := by
  unfold PivP
  refine (D.le_def ks is).and ((exV ((D.prev_def _ _ _ _).and (D.nz_def _ _))).and
    (allI ((D.le_def _ _).imp ((exV ((D.prev_def _ _ _ _).and (D.nz_def _ _))).imp
      (D.le_def _ _)))))

/-- **The row operation predicate is said by one formula.** -/
theorem defines_opP {α : Type} (c : γ → α) (ks ps is : Fin s → α) (vs : Fin ℓ → α) :
    Defines car str fun e (v : α → car e) =>
      OpP (D.Prev e (v ∘ c)) (D.Col e (v ∘ c)) (D.inv e (v ∘ c)) (D.mul e (v ∘ c))
        (D.add e (v ∘ c)) (toLex (v ∘ ks)) (toLex (v ∘ ps)) (toLex (v ∘ is)) (v ∘ vs) := by
  unfold OpP
  refine ((eqI is ks).and (exV (exV (exV ?_)))).or
    ((eqI is ks).not.and (exI (((((eqI _ _).and (eqI _ _)).or
      ((eqI _ _).not.and (eqI _ _)))).and
      (exV (exV (exV (exV (exV (exV (exV ?_))))))))))
  · exact (D.prev_def _ _ _ _).and ((D.inv_def _ _ _).and ((D.col_def _ _ _).and
      (D.mul_def _ _ _ _)))
  · exact (D.prev_def _ _ _ _).and ((D.inv_def _ _ _).and ((D.col_def _ _ _).and
      ((D.mul_def _ _ _ _).and ((D.col_def _ _ _).and ((D.prev_def _ _ _ _).and
        ((D.mul_def _ _ _ _).and (D.add_def _ _ _ _)))))))

/-- **The shape of a stage is said by one formula.** -/
theorem defines_newP {α : Type} (c : γ → α) (ks is : Fin s → α) (vs : Fin ℓ → α) :
    Defines car str fun e (v : α → car e) =>
      NewP (D.Prev e (v ∘ c)) (D.Col e (v ∘ c)) (D.nz e (v ∘ c)) (D.inv e (v ∘ c))
        (D.mul e (v ∘ c)) (D.add e (v ∘ c)) (toLex (v ∘ ks)) (toLex (v ∘ is)) (v ∘ vs) := by
  unfold NewP
  exact (exI ((D.defines_pivP _ _ _).and (D.defines_opP _ _ _ _ _))).or
    ((exI (D.defines_pivP _ _ _)).not.and (D.col_def _ _ _))

end ShapeDefs

end GaussJordan

end DescriptiveComplexity
