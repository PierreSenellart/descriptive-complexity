/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.TruthTable
public import DescriptiveComplexity.FixedPoint

/-!
# Parameters of a fixed point as arguments of its relations

A query of a truth-table reduction (`DescriptiveComplexity.Counting.TruthTable`) is asked at a
tuple of parameters, which the formulas see as `k` unary marks, each holding
of one element (`DescriptiveComplexity.paramLang`,
`DescriptiveComplexity.paramStructure`). This file trades the marks for
variables: a least fixed point over the vocabulary with marks, computed
separately at each tuple of parameters, is one least fixed point over the
vocabulary without them, in which every relation carries the parameters as
`k` more arguments.

* `FirstOrder.Language.BoundedFormula.unparam` removes the marks from a
  formula: the atom `mark i (t)` becomes the equality of `t` with a new free
  variable (`FirstOrder.Language.BoundedFormula.realize_unparam`).
* `DescriptiveComplexity.SOBlock.param` gives `k` more arguments to every
  relation variable of a block, and `DescriptiveComplexity.HornProgram.param`
  rewrites a program accordingly: the parameters are the last `k` variables
  of every rule, passed unchanged as the last `k` arguments of every atom.
* `DescriptiveComplexity.lfpAssign_param`: the least fixed point of the
  rewritten program, at a tuple ending with the parameters `p`, is the least
  fixed point of the original program in the structure where the marks
  denote `p`.
-/

@[expose] public section

namespace FirstOrder.Language

open DescriptiveComplexity Structure

variable {M : Language.{0, 0}} {k : ℕ} {α : Type}

/-- Removing the parameters from a term: there is no function symbol on the
side of the marks, so only the variables move. -/
def Term.unparam {n : ℕ} :
    (M.sum (paramLang k)).Term (α ⊕ Fin n) → M.Term ((α ⊕ Fin k) ⊕ Fin n)
  | .var (Sum.inl a) => .var (Sum.inl (Sum.inl a))
  | .var (Sum.inr j) => .var (Sum.inr j)
  | .func (Sum.inl f) ts => .func f fun i => (ts i).unparam
  | .func (Sum.inr f) _ => nomatch f

/-- The translation of an atom about a mark: the argument equals the free
variable of the parameter. -/
def BoundedFormula.unparamMark {n : ℕ} :
    ∀ {l : ℕ}, ParamRel k l → (Fin l → M.Term ((α ⊕ Fin k) ⊕ Fin n)) →
      M.BoundedFormula (α ⊕ Fin k) n
  | _, .mark i, ts => .equal (ts 0) (.var (Sum.inl (Sum.inr i)))

/-- Removing the parameters from a formula: the mark of the `i`-th parameter
becomes the equality with a new free variable `Sum.inr i`. -/
def BoundedFormula.unparam :
    ∀ {n : ℕ}, (M.sum (paramLang k)).BoundedFormula α n → M.BoundedFormula (α ⊕ Fin k) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁.unparam t₂.unparam
  | _, .rel (Sum.inl R) ts => .rel R fun i => (ts i).unparam
  | _, .rel (Sum.inr R) ts => unparamMark R fun i => (ts i).unparam
  | _, .imp φ ψ => .imp φ.unparam ψ.unparam
  | _, .all φ => .all φ.unparam

/-- Removing the parameters from a formula with no bound variable. -/
def Formula.unparam (φ : (M.sum (paramLang k)).Formula α) : M.Formula (α ⊕ Fin k) :=
  BoundedFormula.unparam φ

variable {A : Type} [M.Structure A]

/-- The value of a term without parameters is the value of the term. -/
theorem Term.realize_unparam {n : ℕ} (p : Fin k → A) (v : α → A) (xs : Fin n → A)
    (t : (M.sum (paramLang k)).Term (α ⊕ Fin n)) :
    letI := paramStructure p
    t.unparam.realize (Sum.elim (Sum.elim v p) xs) = t.realize (Sum.elim v xs) := by
  induction t with
  | var a => rcases a with a | j <;> rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [Term.unparam, Term.realize, funMap_sumInl, ih]
    · exact nomatch f

/-- **Marks are equalities with free variables**: a formula without
parameters holds, at the parameters `p`, exactly when the formula holds in
the structure where the marks denote `p`. -/
theorem BoundedFormula.realize_unparam {n : ℕ} (p : Fin k → A) (v : α → A)
    (xs : Fin n → A) (φ : (M.sum (paramLang k)).BoundedFormula α n) :
    letI := paramStructure p
    φ.unparam.Realize (Sum.elim v p) xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.unparam, BoundedFormula.Realize, Term.realize_unparam]
  | rel R ts =>
    rcases R with R | R
    · simp only [BoundedFormula.unparam, BoundedFormula.Realize, Term.realize_unparam,
        relMap_sumInl]
    · cases R with
      | mark i =>
        simp only [BoundedFormula.unparam, BoundedFormula.unparamMark,
          BoundedFormula.Realize, Term.realize_unparam]
        exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    simp only [BoundedFormula.unparam, BoundedFormula.Realize, ihφ, ihψ]
  | all φ ih =>
    simp only [BoundedFormula.unparam, BoundedFormula.Realize, ih]

/-- The `Formula` version of
`FirstOrder.Language.BoundedFormula.realize_unparam`. -/
theorem Formula.realize_unparam (p : Fin k → A) (v : α → A)
    (φ : (M.sum (paramLang k)).Formula α) :
    letI := paramStructure p
    φ.unparam.Realize (Sum.elim v p) ↔ φ.Realize v :=
  BoundedFormula.realize_unparam p v default φ

/-- **Reading the parameters as variables**: a formula with `k` more free
variables, as a formula over the vocabulary with marks in which these
variables denote the parameters. The converse of
`FirstOrder.Language.Formula.unparam`, for writing a query. -/
noncomputable def Formula.atParams (φ : M.Formula (α ⊕ Fin k)) :
    (M.sum (paramLang k)).Formula α :=
  Formula.iExs (Fin k)
    (Formula.iInf (fun j : Fin k =>
        Relations.formula (Sum.inr (ParamRel.mark j) : (M.sum (paramLang k)).Relations 1)
          fun _ => Term.var (Sum.inr j)) ⊓
      LHom.sumInl.onFormula φ)

theorem Formula.realize_atParams (p : Fin k → A) (v : α → A) (φ : M.Formula (α ⊕ Fin k)) :
    letI := paramStructure p
    φ.atParams.Realize v ↔ φ.Realize (Sum.elim v p) := by
  let := paramStructure p
  simp only [Formula.atParams, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    LHom.realize_onFormula]
  constructor
  · rintro ⟨q, hq, hφ⟩
    have : q = p := funext fun j => hq j
    rwa [this] at hφ
  · intro hφ
    exact ⟨p, fun j => rfl, hφ⟩

end FirstOrder.Language

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-- The block whose relation variables have `k` more arguments each, meant to
carry a tuple of parameters. -/
@[reducible]
def SOBlock.param (B : SOBlock) (k : ℕ) : SOBlock where
  ι := B.ι
  arity i := B.arity i + k

variable {M : Language.{0, 0}} {B : SOBlock} {n k : ℕ}

/-- An atom with the parameters – the last `k` variables – as its last `k`
arguments. -/
def SOAtom.param (k : ℕ) (a : SOAtom B n) : SOAtom (B.param k) (n + k) where
  idx := a.idx
  args := Fin.append (fun j => Fin.castAdd k (a.args j)) (Fin.natAdd n)

/-- The first arguments of a parametrized atom are those of the atom. -/
theorem SOAtom.param_args_castAdd (a : SOAtom B n) (j : Fin (B.arity a.idx)) :
    (a.param k).args (Fin.castAdd k j) = Fin.castAdd k (a.args j) := by
  unfold SOAtom.param
  dsimp only
  exact Fin.append_left _ _ j

/-- The last `k` arguments of a parametrized atom are the last `k`
variables. -/
theorem SOAtom.param_args_natAdd (a : SOAtom B n) (j : Fin k) :
    (a.param k).args (Fin.natAdd (B.arity a.idx) j) = Fin.natAdd n j := by
  unfold SOAtom.param
  dsimp only
  exact Fin.append_right _ _ j

/-- The arguments of a parametrized atom, at a valuation that ends with the
parameters: those of the atom, then the parameters. -/
theorem SOAtom.param_args_append {A : Type} (a : SOAtom B n) (v : Fin n → A)
    (p : Fin k → A) :
    (fun j => Fin.append v p ((a.param k).args j)) =
      Fin.append (fun j => v (a.args j)) p := by
  funext j
  refine Fin.addCases (m := B.arity a.idx) (fun j => ?_) (fun j => ?_) j
  · exact (congrArg (Fin.append v p) (a.param_args_castAdd j)).trans
      ((Fin.append_left v p _).trans (Fin.append_left (fun j => v (a.args j)) p j).symm)
  · exact (congrArg (Fin.append v p) (a.param_args_natAdd j)).trans
      ((Fin.append_right v p _).trans (Fin.append_right (fun j => v (a.args j)) p j).symm)

/-- A clause over the vocabulary with marks, as a clause without them: the
parameters are `k` more variables, the last ones, which the guard reads in
place of the marks and which every atom passes on. -/
def HornClause.param (c : HornClause (M.sum (paramLang k)) B n) :
    HornClause M (B.param k) (n + k) where
  guard := c.guard.unparam.relabel (Sum.elim (Fin.castAdd k) (Fin.natAdd n))
  body := c.body.map (SOAtom.param k)
  head := c.head.map (SOAtom.param k)

/-- A program over the vocabulary with marks, as a program without them, on
relations with `k` more arguments. -/
def HornProgram.param (prog : List (HornClause (M.sum (paramLang k)) B n)) :
    List (HornClause M (B.param k) (n + k)) :=
  prog.map HornClause.param

variable {A : Type} [M.Structure A]

/-- The guard of a parametrized clause holds when the guard of the clause
does, the marks denoting the values of the last `k` variables. -/
theorem HornClause.realize_param_guard (c : HornClause (M.sum (paramLang k)) B n)
    (w : Fin (n + k) → A) :
    letI := paramStructure fun j => w (Fin.natAdd n j)
    c.param.guard.Realize w ↔ c.guard.Realize fun j => w (Fin.castAdd k j) := by
  rw [← Formula.realize_unparam (fun j => w (Fin.natAdd n j)), HornClause.param,
    Formula.realize_relabel]
  have : w ∘ Sum.elim (Fin.castAdd k) (Fin.natAdd n) =
      Sum.elim (fun j => w (Fin.castAdd k j)) fun j => w (Fin.natAdd n j) := by
    funext j
    rcases j with j | j <;> rfl
  rw [this]

/-- The least fixed point in the structure where the marks denote `p` only
depends on the value of `p`. -/
private theorem lfpAssign_paramStructure_congr
    (prog : List (HornClause (M.sum (paramLang k)) B n)) (i : B.ι)
    {p p' : Fin k → A} {x x' : Fin (B.arity i) → A} (hp : p = p') (hx : x = x') :
    @lfpAssign (M.sum (paramLang k)) B n A
        (@sumStructure M (paramLang k) A _ (paramStructure p)) prog i x ↔
      @lfpAssign (M.sum (paramLang k)) B n A
        (@sumStructure M (paramLang k) A _ (paramStructure p')) prog i x' := by
  subst hp hx
  exact Iff.rfl

/-- What the parametrized program derives, the program derives at the first
half of the tuple, the marks denoting the second half. -/
private theorem lfpAssign_param_mp (prog : List (HornClause (M.sum (paramLang k)) B n))
    {q : Σ i : B.ι, Fin (B.arity i + k) → A}
    (h : Derives (B := B.param k) (HornProgram.param prog) q) :
    @lfpAssign (M.sum (paramLang k)) B n A
      (@sumStructure M (paramLang k) A _
        (paramStructure fun j => q.2 (Fin.natAdd (B.arity q.1) j)))
      prog q.1 fun j => q.2 (Fin.castAdd k j) := by
  refine lfpAssign_least_of_closed (B := B.param k) (rules := HornProgram.param prog)
    (ρ := fun i y => @lfpAssign (M.sum (paramLang k)) B n A
      (@sumStructure M (paramLang k) A _
        (paramStructure fun j => y (Fin.natAdd (B.arity i) j)))
      prog i fun j => y (Fin.castAdd k j)) ?_ h
  intro c' hc' a' ha' w hg hb
  obtain ⟨c, hc, hcc⟩ := List.mem_map.mp hc'
  subst hcc
  obtain ⟨a, ha, haa⟩ := Option.map_eq_some_iff.mp ha'
  subst haa
  have tr : ∀ b : SOAtom B n,
      (b.param k).Holds (fun i y => @lfpAssign (M.sum (paramLang k)) B n A
        (@sumStructure M (paramLang k) A _
          (paramStructure fun j => y (Fin.natAdd (B.arity i) j)))
        prog i fun j => y (Fin.castAdd k j)) w ↔
      @lfpAssign (M.sum (paramLang k)) B n A
        (@sumStructure M (paramLang k) A _
          (paramStructure fun j => w (Fin.natAdd n j)))
        prog b.idx fun j => w (Fin.castAdd k (b.args j)) := fun b =>
    lfpAssign_paramStructure_congr prog b.idx
      (funext fun j => congrArg w (b.param_args_natAdd j))
      (funext fun j => congrArg w (b.param_args_castAdd j))
  refine (tr a).mpr ?_
  exact @Derives.rule (M.sum (paramLang k)) B n A
    (@sumStructure M (paramLang k) A _ (paramStructure fun j => w (Fin.natAdd n j)))
    prog c hc a ha (fun j => w (Fin.castAdd k j))
    ((c.realize_param_guard w).mp hg) fun b hbmem =>
      (tr b).mp (hb (b.param k) (List.mem_map.mpr ⟨b, hbmem, rfl⟩))

/-- What the program derives in the structure where the marks denote `p`, the
parametrized program derives with `p` appended. -/
private theorem lfpAssign_param_mpr (prog : List (HornClause (M.sum (paramLang k)) B n))
    (p : Fin k → A) {q : Σ i : B.ι, Fin (B.arity i) → A}
    (h : @Derives (M.sum (paramLang k)) B n A
      (@sumStructure M (paramLang k) A _ (paramStructure p)) prog q) :
    lfpAssign (HornProgram.param prog) (B := B.param k) q.1 (Fin.append q.2 p) := by
  refine @lfpAssign_least_of_closed (M.sum (paramLang k)) B n A
    (@sumStructure M (paramLang k) A _ (paramStructure p)) prog
    (fun i x => lfpAssign (HornProgram.param prog) (B := B.param k) i (Fin.append x p))
    ?_ q h
  intro c hc a ha v hg hb
  have hl : (fun j => Fin.append v p (Fin.castAdd k j)) = v :=
    funext fun j => Fin.append_left v p j
  have hr : (fun j => Fin.append v p (Fin.natAdd n j)) = p :=
    funext fun j => Fin.append_right v p j
  have tr : ∀ b : SOAtom B n,
      (b.param k).Holds (lfpAssign (HornProgram.param prog)) (Fin.append v p) ↔
        lfpAssign (HornProgram.param prog) (B := B.param k) b.idx
          (Fin.append (fun j => v (b.args j)) p) := fun b => by
    rw [SOAtom.Holds, b.param_args_append]
    exact Iff.rfl
  have hrule := lfpAssign_rule (rules := HornProgram.param prog)
    (List.mem_map.mpr ⟨c, hc, rfl⟩) (a := a.param k)
    (by rw [HornClause.param, ha, Option.map_some]) (Fin.append v p)
  rw [HornClause.Holds, HornClause.HeadHolds, HornClause.param, ha, Option.map_some,
    Option.elim_some] at hrule
  refine (tr a).mp (hrule ⟨?_, ?_⟩)
  · have hgd := (c.realize_param_guard (Fin.append v p)).mpr
    rw [hl, hr] at hgd
    exact hgd hg
  · intro b' hb'
    obtain ⟨b, hbmem, hbb⟩ := List.mem_map.mp hb'
    subst hbb
    exact (tr b).mpr (hb b hbmem)

/-- **Parameters as arguments**: the least fixed point of the parametrized
program, at a tuple followed by the parameters `p`, is the least fixed point
of the program at the tuple, in the structure where the marks denote `p`. -/
theorem lfpAssign_param (prog : List (HornClause (M.sum (paramLang k)) B n)) (i : B.ι)
    (x : Fin (B.arity i) → A) (p : Fin k → A) :
    letI := paramStructure p
    lfpAssign (HornProgram.param prog) (B := B.param k) i (Fin.append x p) ↔
      lfpAssign prog i x := by
  constructor
  · intro h
    exact (lfpAssign_paramStructure_congr prog i
      (funext fun j => Fin.append_right x p j)
      (funext fun j => Fin.append_left x p j)).mp
      (lfpAssign_param_mp prog (q := ⟨i, Fin.append x p⟩) h)
  · intro h
    exact lfpAssign_param_mpr prog p (q := ⟨i, x⟩) h

/-- **Parameters as arguments**, for an arbitrary tuple: the least fixed
point of the parametrized program holds of a tuple exactly when the least
fixed point of the program holds of its first half, the marks denoting its
second half. -/
theorem lfpAssign_param_tuple (prog : List (HornClause (M.sum (paramLang k)) B n))
    (i : B.ι) (y : Fin (B.arity i + k) → A) :
    letI := paramStructure fun j => y (Fin.natAdd (B.arity i) j)
    lfpAssign (HornProgram.param prog) (B := B.param k) i y ↔
      lfpAssign prog i fun j => y (Fin.castAdd k j) := by
  have h := lfpAssign_param prog i (fun j => y (Fin.castAdd k j))
    fun j => y (Fin.natAdd (B.arity i) j)
  rwa [Fin.append_castAdd_natAdd] at h

end DescriptiveComplexity
