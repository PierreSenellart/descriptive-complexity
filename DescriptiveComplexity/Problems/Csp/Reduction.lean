/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Defs
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Option

/-!
# A pp-interpretation gives a first-order reduction between CSPs

`DescriptiveComplexity.PPInterpretation.cspReduction`: when `B'` pp-interprets
`B`, `CSP(B) ≤ᶠᵒ CSP(B')`, for a template `B` over a finite relational
vocabulary.

## The instance

An instance `A` of `CSP(B)` becomes an instance of `CSP(B')` whose points are
tagged tuples of `A` (`DescriptiveComplexity.PPRed.Tag`):

* for each element `a` and each coordinate `i < d`, a variable `(var i, a…a)`
  standing for the `i`-th coordinate of the tuple of `B'` that `a` is sent to;
* for each element `a`, a witness `(dw z, a…a)` for each quantified variable
  `z` of the domain formula;
* for each constraint `R(ā)` of `A` and each element `b`, a witness
  `(cw R z, ā b…b)` for each quantified variable `z` of the formula of `R`.
  The padding `b` gives every constraint some copies of its witnesses, which
  is harmless, and needs no order to make the tuples canonical;
* a junk tag `none`.

Each atom of the domain formula is imposed at every element, and each atom of
the formula of `R` at every constraint `R(ā)`. Every other tagged tuple is a
variable with no constraint, free to take any value, which is why the
interpretation needs no domain formula.

## Correctness

A homomorphism `A → B` is lifted by choosing, for each element, a tuple of
`B'` mapped to its image and witnesses of the domain formula, and for each
constraint, witnesses of the formula of its relation, which exist by
`DescriptiveComplexity.PPInterpretation.rel_iff`. Conversely, a homomorphism
from the new instance to `B'` sends the variables of each element to a tuple
in the domain, its witnesses showing it, and the map of the interpretation
then sends `A` to `B`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

namespace PPRed

/-- The relation symbols of a vocabulary. -/
abbrev RelSym (L : Language.{0, 0}) : Type := Σ n, L.Relations n

/-- A strict bound on the arities of a finite vocabulary; also the dimension of
the interpretation. -/
noncomputable def arityBound (L : Language.{0, 0}) [Finite (RelSym L)] : ℕ :=
  letI := Fintype.ofFinite (RelSym L)
  Finset.univ.sup (fun R : RelSym L => R.1) + 1

theorem lt_arityBound {L : Language.{0, 0}} [Finite (RelSym L)] (R : RelSym L) :
    R.1 < arityBound L := by
  let := Fintype.ofFinite (RelSym L)
  have := Finset.le_sup (f := fun R : RelSym L => R.1) (Finset.mem_univ R)
  unfold arityBound
  convert Nat.lt_succ_of_le this

theorem pos_arityBound {L : Language.{0, 0}} [Finite (RelSym L)] : 0 < arityBound L := by
  unfold arityBound
  omega

variable {L L' : Language.{0, 0}} {B B' : Type} [L.Structure B] [L'.Structure B']

/-- The tags: variables, witnesses of the domain formula, witnesses of the
formulas of the relations, and junk. -/
abbrev Tag (I : PPInterpretation (L := L) (L' := L') B B') : Type :=
  Option (Fin I.d ⊕ Fin I.dom.e ⊕ Σ R : RelSym L, Fin (I.rel R.2).e)

variable (I : PPInterpretation (L := L) (L' := L') B B')

instance [Finite (RelSym L)] : Finite (Tag I) := by
  unfold Tag
  infer_instance

/-- The tag of a variable of the domain formula. -/
def domTag : Fin I.d ⊕ Fin I.dom.e → Tag I
  | .inl i => some (.inl i)
  | .inr z => some (.inr (.inl z))

/-- The tag of a variable of the formula of `R`. -/
def relTag (R : RelSym L) : (Fin R.1 × Fin I.d) ⊕ Fin (I.rel R.2).e → Tag I
  | .inl (_, i) => some (.inl i)
  | .inr z => some (.inr (.inr ⟨R, z⟩))

variable {A : Type} {D : ℕ}

/-- A constant tuple. -/
def constTup (a : A) : Fin D → A := fun _ => a

/-- The tuple of a constraint `R(ā)`, padded with `b`. -/
def srcTup (R : RelSym L) (x : Fin R.1 → A) (b : A) : Fin D → A :=
  fun c => if h : c.val < R.1 then x ⟨c.val, h⟩ else b

/-- The tuple of a variable of the formula of `R` at the constraint `R(ā)`. -/
def expTup (R : RelSym L) (x : Fin R.1 → A) (b : A) :
    (Fin R.1 × Fin I.d) ⊕ Fin (I.rel R.2).e → Fin D → A
  | .inl (j, _) => constTup (x j)
  | .inr _ => srcTup R x b

/-! ### The formulas -/

variable {m : ℕ}

/-- “All the coordinates are equal.” -/
noncomputable def eqAllF : L.Formula (Fin m × Fin D) :=
  Formula.iExs (Fin 1) (Formula.iInf fun kc : Fin m × Fin D =>
    Term.equal (Term.var (Sum.inl kc)) (Term.var (Sum.inr 0)))

/-- The expected value of a coordinate, at a constraint. -/
noncomputable def expT (R : RelSym L) (D : ℕ) :
    (Fin R.1 × Fin I.d) ⊕ Fin (I.rel R.2).e → Fin D →
      L.Term ((Fin m × Fin D) ⊕ (Fin R.1 ⊕ Fin 1))
  | .inl (j, _), _ => Term.var (Sum.inr (Sum.inl j))
  | .inr _, c => if h : c.val < R.1 then Term.var (Sum.inr (Sum.inl ⟨c.val, h⟩))
      else Term.var (Sum.inr (Sum.inr 0))

/-- “The points are the variables of an atom of the formula of `R`, at some
constraint `R(ā)`.” -/
noncomputable def srcF (R : RelSym L) (args : Fin m → (Fin R.1 × Fin I.d) ⊕ Fin (I.rel R.2).e) :
    L.Formula (Fin m × Fin D) :=
  Formula.iExs (Fin R.1 ⊕ Fin 1)
    (Relations.formula R.2 (fun j => Term.var (Sum.inr (Sum.inl j))) ⊓
      Formula.iInf fun kc : Fin m × Fin D =>
        Term.equal (Term.var (Sum.inl kc)) (expT I R D (args kc.1) kc.2))

open Classical in
/-- The formula defining a relation of `L'` on the new instance. -/
noncomputable def relFormula [Finite (RelSym L)] (S : L'.Relations m) (τ : Fin m → Tag I) :
    L.Formula (Fin m × Fin (arityBound L)) :=
  (Formula.iSup fun q : Fin (I.dom.atoms S).length =>
      if τ = domTag I ∘ (I.dom.atoms S)[q] then eqAllF else ⊥) ⊔
    Formula.iSup fun R : RelSym L => Formula.iSup fun q : Fin ((I.rel R.2).atoms S).length =>
      if τ = relTag I R ∘ ((I.rel R.2).atoms S)[q] then srcF I R ((I.rel R.2).atoms S)[q] else ⊥

/-- **The interpretation.** -/
noncomputable def interp [Finite (RelSym L)] :
    FOInterpretation L L' (Tag I) (arityBound L) where
  relFormula := relFormula I

/-! ### Realization -/

section Realize

variable [L.Structure A]

theorem realize_eqAllF (v : Fin m × Fin D → A) :
    (eqAllF (L := L)).Realize v ↔ ∃ a, ∀ k c, v (k, c) = a := by
  simp only [eqAllF, Formula.realize_iExs, Formula.realize_iInf, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Prod.forall]
  exact ⟨fun ⟨w, h⟩ => ⟨w 0, h⟩, fun ⟨a, h⟩ => ⟨fun _ => a, h⟩⟩

theorem realize_expT (R : RelSym L) (x : (Fin R.1 × Fin I.d) ⊕ Fin (I.rel R.2).e) (c : Fin D)
    (v : Fin m × Fin D → A) (ā : Fin R.1 → A) (b : A) :
    (expT I R D x c).realize (Sum.elim v (Sum.elim ā fun _ => b)) = expTup I R ā b x c := by
  rcases x with ⟨j, i⟩ | z
  · rfl
  · simp only [expT, expTup, srcTup]
    split_ifs <;> rfl

theorem realize_srcF (R : RelSym L) (args : Fin m → (Fin R.1 × Fin I.d) ⊕ Fin (I.rel R.2).e)
    (v : Fin m × Fin D → A) :
    (srcF I R args).Realize v ↔
      ∃ (ā : Fin R.1 → A) (b : A), RelMap R.2 ā ∧ ∀ k c, v (k, c) = expTup I R ā b (args k) c := by
  simp only [srcF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_rel,
    Formula.realize_iInf, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Prod.forall]
  constructor
  · rintro ⟨u, hR, hv⟩
    refine ⟨fun j => u (Sum.inl j), u (Sum.inr 0), hR, fun k c => ?_⟩
    have hu : u = Sum.elim (fun j => u (Sum.inl j)) fun _ => u (Sum.inr 0) := by
      funext y
      rcases y with y | y
      · rfl
      · rw [Fin.eq_zero y]
        rfl
    rw [hv k c]
    conv_lhs => rw [hu]
    exact realize_expT I R _ c v _ _
  · rintro ⟨ā, b, hR, hv⟩
    refine ⟨Sum.elim ā fun _ => b, hR, fun k c => ?_⟩
    rw [hv k c, realize_expT]

end Realize

theorem realize_ite_bot {α : Type} [L.Structure A] (c : Prop) [Decidable c] (φ : L.Formula α)
    (v : α → A) : (if c then φ else ⊥).Realize v ↔ c ∧ φ.Realize v := by
  split_ifs with h <;> simp [h]

theorem exists_getElem_iff {β : Type} (l : List β) (P : β → Prop) :
    (∃ q : Fin l.length, P l[q]) ↔ ∃ x ∈ l, P x := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨l[q], List.getElem_mem _, hq⟩
  · rintro ⟨x, hx, hP⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, hi⟩, hP⟩

/-- **The relations of the new instance**: the points are the variables of an
atom of the domain formula at some element, or of an atom of the formula of
some relation `R` at some constraint `R(ā)`. -/
theorem relMap_interp [Finite (RelSym L)] [L'.IsRelational] [L.Structure A] (S : L'.Relations m)
    (p : Fin m → (interp I).Map A) :
    RelMap S p ↔
      (∃ args ∈ I.dom.atoms S, (fun k => (p k).1) = domTag I ∘ args ∧
        ∃ a, ∀ k c, (p k).2 c = a) ∨
      ∃ R : RelSym L, ∃ args ∈ (I.rel R.2).atoms S, (fun k => (p k).1) = relTag I R ∘ args ∧
        ∃ (ā : Fin R.1 → A) (b : A), RelMap R.2 ā ∧
          ∀ k c, (p k).2 c = expTup I R ā b (args k) c := by
  classical
  rw [FOInterpretation.relMap_map]
  change (relFormula I S fun k => (p k).1).Realize (fun q => (p q.1).2 q.2) ↔ _
  simp only [relFormula, Formula.realize_sup, Formula.realize_iSup, realize_ite_bot,
    realize_eqAllF, realize_srcF]
  refine or_congr (exists_getElem_iff _ (fun args => (fun k => (p k).1) = domTag I ∘ args ∧
    ∃ a, ∀ k c, (p k).2 c = a)) (exists_congr fun R => exists_getElem_iff _
    (fun args => (fun k => (p k).1) = relTag I R ∘ args ∧ ∃ (ā : Fin R.1 → A) (b : A),
      RelMap R.2 ā ∧ ∀ k c, (p k).2 c = expTup I R ā b (args k) c))

/-! ### The map on the new instance -/

/-- A map on the points, given its values on the variables and witnesses. -/
def gOf [Finite (RelSym L)] (b₀ : B') (fv : A → Fin I.d → B') (fd : A → Fin I.dom.e → B')
    (fc : ∀ R : RelSym L, (Fin R.1 → A) → Fin (I.rel R.2).e → B') :
    Tag I → (Fin (arityBound L) → A) → B'
  | none, _ => b₀
  | some (.inl i), w => fv (w ⟨0, pos_arityBound⟩) i
  | some (.inr (.inl z)), w => fd (w ⟨0, pos_arityBound⟩) z
  | some (.inr (.inr ⟨R, z⟩)), w => fc R (fun j => w ⟨j, j.isLt.trans (lt_arityBound R)⟩) z

theorem gOf_dom [Finite (RelSym L)] (b₀ : B') (fv : A → Fin I.d → B')
    (fd : A → Fin I.dom.e → B') (fc : ∀ R : RelSym L, (Fin R.1 → A) → Fin (I.rel R.2).e → B')
    (x : Fin I.d ⊕ Fin I.dom.e) (a : A) :
    gOf I b₀ fv fd fc (domTag I x) (constTup a) = Sum.elim (fv a) (fd a) x := by
  rcases x with i | z <;> rfl

theorem gOf_rel [Finite (RelSym L)] (b₀ : B') (fv : A → Fin I.d → B')
    (fd : A → Fin I.dom.e → B') (fc : ∀ R : RelSym L, (Fin R.1 → A) → Fin (I.rel R.2).e → B')
    (R : RelSym L) (x : (Fin R.1 × Fin I.d) ⊕ Fin (I.rel R.2).e) (ā : Fin R.1 → A) (b : A) :
    gOf I b₀ fv fd fc (relTag I R x) (expTup I R ā b x) =
      Sum.elim (fun q : Fin R.1 × Fin I.d => fv (ā q.1) q.2) (fc R ā) x := by
  rcases x with ⟨j, i⟩ | z
  · rfl
  · change fc R (fun j => srcTup R ā b ⟨j, _⟩) z = fc R ā z
    congr 1
    funext j
    simp [srcTup, j.isLt]

/-! ### Correctness -/

section Correct

variable [Finite (RelSym L)] [L.IsRelational] [L'.IsRelational] [L.Structure A]

omit [L.IsRelational] in
/-- A homomorphism to `B` lifts to the new instance. -/
theorem lift [Nonempty B'] (f : A →[L] B) : Nonempty ((interp I).Map A →[L'] B') := by
  classical
  let rep : B → {x // I.dom.Realize x} := Function.surjInv I.map_surjective
  have hrep : ∀ b, I.map (rep b) = b := Function.surjInv_eq _
  let dW : B → Fin I.dom.e → B' := fun b => Classical.choose (rep b).property
  have hdW : ∀ b, I.dom.Body (rep b).val (dW b) := fun b => Classical.choose_spec (rep b).property
  have hreal : ∀ (R : RelSym L) (x : Fin R.1 → A), RelMap R.2 x →
      (I.rel R.2).Realize (fun q => (rep (f (x q.1))).val q.2) := fun R x hx => by
    rw [I.rel_iff R.2 (fun j => rep (f (x j)))]
    simp only [hrep]
    exact f.map_rel R.2 x hx
  let cW : ∀ R : RelSym L, (Fin R.1 → A) → Fin (I.rel R.2).e → B' := fun R x =>
    if h : (I.rel R.2).Realize (fun q => (rep (f (x q.1))).val q.2) then Classical.choose h
    else fun _ => Classical.arbitrary B'
  have hcW : ∀ (R : RelSym L) (x : Fin R.1 → A), RelMap R.2 x →
      (I.rel R.2).Body (fun q => (rep (f (x q.1))).val q.2) (cW R x) := fun R x hx => by
    have h := hreal R x hx
    simp only [cW, h, ↓reduceDIte]
    intro n S args hargs
    exact Classical.choose_spec h S args hargs
  let g : (interp I).Map A → B' := fun p =>
    gOf I (Classical.arbitrary B') (fun a => (rep (f a)).val) (fun a => dW (f a)) cW p.1 p.2
  refine ⟨⟨g, fun f => isEmptyElim f, fun {m} S p hp => ?_⟩⟩
  rcases (relMap_interp I S p).mp hp with
    ⟨args, hargs, hτ, a, ha⟩ | ⟨R, args, hargs, hτ, ā, b, hR, hv⟩
  · have heq : (fun k => g (p k)) = fun k => Sum.elim (rep (f a)).val (dW (f a)) (args k) := by
      funext k
      have h1 : (p k).1 = domTag I (args k) := congrFun hτ k
      have h2 : (p k).2 = constTup a := funext (ha k)
      change gOf I _ _ _ cW (p k).1 (p k).2 = _
      rw [h1, h2, gOf_dom]
    change RelMap S fun k => g (p k)
    rw [heq]
    exact hdW (f a) S args hargs
  · have heq : (fun k => g (p k)) = fun k =>
        Sum.elim (fun q : Fin R.1 × Fin I.d => (rep (f (ā q.1))).val q.2) (cW R ā) (args k) := by
      funext k
      have h1 : (p k).1 = relTag I R (args k) := congrFun hτ k
      have h2 : (p k).2 = expTup I R ā b (args k) := funext (hv k)
      change gOf I _ _ _ cW (p k).1 (p k).2 = _
      rw [h1, h2, gOf_rel]
    change RelMap S fun k => g (p k)
    rw [heq]
    exact hcW R ā hR S args hargs

/-- A homomorphism from the new instance to `B'` descends to `A`. -/
theorem descend [Nonempty A] (g : (interp I).Map A →[L'] B') : Nonempty (A →[L] B) := by
  classical
  let x : A → Fin I.d → B' := fun a i => g ((some (.inl i), constTup a) : (interp I).Map A)
  let wd : A → Fin I.dom.e → B' := fun a z =>
    g ((some (.inr (.inl z)), constTup a) : (interp I).Map A)
  have hx : ∀ a, I.dom.Body (x a) (wd a) := by
    intro a n S args hargs
    let pts : Fin n → (interp I).Map A := fun k => (domTag I (args k), constTup a)
    have hp : RelMap S pts :=
      (relMap_interp I S pts).mpr (Or.inl ⟨args, hargs, rfl, a, fun _ _ => rfl⟩)
    have heq : (fun k => Sum.elim (x a) (wd a) (args k)) = fun k => g (pts k) := by
      funext k
      simp only [pts]
      generalize args k = y
      rcases y with i | z <;> rfl
    rw [heq]
    exact g.map_rel S pts hp
  let b₀ : A := Classical.arbitrary A
  refine ⟨⟨fun a => I.map ⟨x a, wd a, hx a⟩, fun f => isEmptyElim f, fun {n} R ā hR => ?_⟩⟩
  refine (I.rel_iff R fun j => ⟨x (ā j), wd (ā j), hx (ā j)⟩).mp
    ⟨fun z => g ((some (.inr (.inr ⟨⟨n, R⟩, z⟩)), srcTup ⟨n, R⟩ ā b₀) : (interp I).Map A),
      fun {m} S args hargs => ?_⟩
  let pts : Fin m → (interp I).Map A := fun k =>
    (relTag I ⟨n, R⟩ (args k), expTup I ⟨n, R⟩ ā b₀ (args k))
  have hp : RelMap S pts :=
    (relMap_interp I S pts).mpr (Or.inr ⟨⟨n, R⟩, args, hargs, rfl, ā, b₀, hR, fun _ _ => rfl⟩)
  have heq : (fun k => Sum.elim (fun p : Fin n × Fin I.d => x (ā p.1) p.2)
      (fun z => g ((some (.inr (.inr ⟨⟨n, R⟩, z⟩)), srcTup ⟨n, R⟩ ā b₀) : (interp I).Map A))
      (args k)) = fun k => g (pts k) := by
    funext k
    simp only [pts]
    generalize args k = y
    rcases y with ⟨j, i⟩ | z <;> rfl
  rw [heq]
  exact g.map_rel S pts hp

end Correct

end PPRed

open PPRed in
/-- **A pp-interpretation gives a first-order reduction between CSPs**: when
`B'`, nonempty, pp-interprets `B`, a template over a finite vocabulary,
`CSP(B) ≤ᶠᵒ CSP(B')`. -/
noncomputable def PPInterpretation.cspReduction {L L' : Language.{0, 0}} [L.IsRelational]
    [L'.IsRelational] [Finite (RelSym L)] {B B' : Type} [L.Structure B] [L'.Structure B']
    [Nonempty B'] (I : PPInterpretation (L := L) (L' := L') B B') :
    CSP (L := L) B ≤ᶠᵒ CSP (L := L') B' where
  Tag := Tag I
  dim := arityBound L
  toInterpretation := interp I
  correct _ _ _ _ := ⟨fun ⟨f⟩ => lift I f, fun ⟨g⟩ => descend I g⟩

end DescriptiveComplexity
