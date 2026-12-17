/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.Horn
public import DescriptiveComplexity.Problems.XorSat
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Schaefer's theorem: the affine case

A Boolean template with minority, the sum modulo two of three bits, as a
polymorphism has a CSP in PTIME
(`DescriptiveComplexity.csp_mem_PTIME_of_min`), by a first-order reduction to
XOR-SAT (`DescriptiveComplexity.cspAffineRed`), which Gauss–Jordan elimination
puts in PTIME (`DescriptiveComplexity.xorSat_mem_PTIME`).

* A relation closed under minority is, if nonempty, a coset of a subspace of
  the vector space of tuples over the two-element field, hence the set of the
  solutions of the parity equations it satisfies
  (`DescriptiveComplexity.CspAffine.mem_of_affValid`): a tuple outside it is
  separated from it by a linear form.
* The reduction has one unknown per element of the instance, the constant
  tuples, and one equation per constraint and parity equation of its relation
  in the template, the tuples of the constraint. The equation of a constraint
  `R(x)` and of the parity equation `(S, c)` has as unknowns the elements that
  occur an odd number of times among the positions of `S`, which is the same
  equation once the repetitions cancel
  (`DescriptiveComplexity.CspAffine.odd_ncard_iff`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure SchaeferOp

namespace CspAffine

open PPRed CspHorn

/-! ### Affine relations are defined by parity equations -/

section Parity

variable {n : ℕ}

/-- **The parity equation `(S, c)`**: an odd number of the positions of `S`
are true exactly when `c` is. -/
def ParEq (S : Finset (Fin n)) (c : Bool) (t : Fin n → Bool) : Prop :=
  Odd (S.filter fun k => t k = true).card ↔ c = true

/-- The parity equation `(S, c)` holds throughout the relation `R`. -/
def AffValid (R : (Fin n → Bool) → Prop) (S : Finset (Fin n)) (c : Bool) : Prop :=
  ∀ t, R t → ParEq S c t

/-- A bit, in the two-element field. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- A linear form, at a tuple of bits, counts the true positions of a set
modulo two. -/
private theorem dual_bit (f : Module.Dual (ZMod 2) (Fin n → ZMod 2)) (u : Fin n → Bool) :
    f (bit ∘ u) = (((Finset.univ.filter fun k =>
      f (fun j => if k = j then 1 else 0) ≠ 0).filter fun k => u k = true).card : ZMod 2) := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ f (bit ∘ u)]
  have hterm : ∀ (b : Bool) (z : ZMod 2), bit b • z = if b = true ∧ z ≠ 0 then 1 else 0 := by
    decide
  simp only [Function.comp_apply, hterm]
  rw [Finset.sum_boole, Finset.filter_filter]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- **A relation closed under minority is the set of the solutions of the
parity equations it satisfies.** -/
theorem mem_of_affValid {R : (Fin n → Bool) → Prop}
    (hR : ∀ a b c, R a → R b → R c → R fun j => xor (xor (a j) (b j)) (c j))
    (t : Fin n → Bool) (ht : ∀ S c, AffValid R S c → ParEq S c t) : R t := by
  by_contra hnt
  by_cases hne : ∃ t₀, R t₀
  · obtain ⟨t₀, ht₀⟩ := hne
    have hzero : bit ∘ t₀ + bit ∘ t₀ = 0 := by
      funext k
      simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply]
      cases t₀ k <;> decide
    let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {v | ∃ a, R a ∧ v = bit ∘ a + bit ∘ t₀}
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          refine ⟨fun j => xor (xor (a j) (b j)) (t₀ j), hR a b t₀ ha hb ht₀, ?_⟩
          funext k
          simp only [Pi.add_apply, Function.comp_apply, bit_xor]
          ring
        zero_mem' := ⟨t₀, ht₀, hzero.symm⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          have hc : c = 0 ∨ c = 1 := by revert c; decide
          rcases hc with rfl | rfl
          · exact ⟨t₀, ht₀, by rw [zero_smul, hzero]⟩
          · exact ⟨a, ha, one_smul _ _⟩ }
    have hx : bit ∘ t + bit ∘ t₀ ∉ V := by
      rintro ⟨a, ha, he⟩
      have hta : t = a := funext fun k => bit_injective (congrFun (add_right_cancel he) k)
      exact hnt (hta ▸ ha)
    obtain ⟨f, hfx, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have hf0 : ∀ v ∈ V, f v = 0 := fun v hv =>
      (Submodule.mem_bot _).mp (hfV ▸ Submodule.mem_map_of_mem hv)
    have hkey : ∀ u : Fin n → Bool, f (bit ∘ u) ≠ 0 ↔
        Odd (((Finset.univ.filter fun k =>
          f (fun j => if k = j then 1 else 0) ≠ 0).filter fun k => u k = true).card) := by
      intro u
      rw [dual_bit, ZMod.natCast_ne_zero_iff_odd]
    have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    have h3 : ∀ x y : ZMod 2, x + y ≠ 0 → ((x ≠ 0) ↔ (y ≠ 0)) → False := by decide
    have hval : AffValid R (Finset.univ.filter fun k => f (fun j => if k = j then 1 else 0) ≠ 0)
        (decide (f (bit ∘ t₀) ≠ 0)) := by
      intro t' ht'
      have hfe : f (bit ∘ t') = f (bit ∘ t₀) := by
        refine h2 _ _ ?_
        rw [← map_add]
        exact hf0 _ ⟨t', ht', rfl⟩
      unfold ParEq
      rw [← hkey, hfe, decide_eq_true_iff]
    have hpar := ht _ _ hval
    unfold ParEq at hpar
    rw [← hkey, decide_eq_true_iff] at hpar
    exact h3 _ _ (by rwa [← map_add]) hpar
  · have hval : AffValid R ∅ true := fun t' ht' => absurd ⟨t', ht'⟩ hne
    have := (ht ∅ true hval).mpr rfl
    simp at this

end Parity

/-! ### Counting with repetitions -/

open Classical in
/-- **The repetitions of a tuple cancel modulo two**: the elements occurring
an odd number of times among the positions of `S`, and true under `h`, are
odd in number exactly when the positions of `S` true under `h` are. -/
theorem odd_ncard_iff {A : Type} [Finite A] {n : ℕ} (S : Finset (Fin n)) (w : Fin n → A)
    (h : A → Bool) :
    Odd {a | Odd (S.filter fun k => w k = a).card ∧ h a = true}.ncard ↔
      Odd (S.filter fun k => h (w k) = true).card := by
  classical
  let := Fintype.ofFinite A
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← ZMod.natCast_ne_zero_iff_odd,
    ← ZMod.natCast_ne_zero_iff_odd]
  have hodd : ∀ m : ℕ, (m : ZMod 2) = if Odd m then 1 else 0 := fun m =>
    (zmod2_eq_ite_iff _ _).mpr ZMod.natCast_ne_zero_iff_odd
  have hcount : ((S.filter fun k => h (w k) = true).card : ZMod 2) =
      ((Finset.univ.filter fun a => Odd (S.filter fun k => w k = a).card ∧ h a = true).card :
        ZMod 2) := by
    rw [← Finset.sum_boole, ← Finset.sum_boole]
    rw [← Finset.sum_fiberwise' S w fun a => if h a = true then (1 : ZMod 2) else 0]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hodd]
    by_cases ho : Odd (S.filter fun k => w k = a).card <;> by_cases hh : h a = true <;>
      simp [ho, hh]
  rw [hcount]

/-! ### The reduction to XOR-SAT -/

section Reduction

variable {L : Language.{0, 0}} [L.IsRelational] [Finite (RelSym L)] (B : L.Structure Bool)

/-- **The equations of the reduction**: a relation symbol of the vocabulary,
with a parity equation valid in its relation in the template. -/
abbrev Row : Type :=
  {t : Σ R : RelSym L, Finset (Fin R.1) × Bool // AffValid (@RelMap L Bool B _ t.1.2) t.2.1 t.2.2}

/-- The first coordinate of a tuple, which carries the element of an
unknown. -/
def z0 : Fin (arityBound L) :=
  ⟨0, by unfold arityBound; omega⟩

/-- An instance, as a member of the family of structures the formulas of the
reduction are read over. -/
structure LEnv (L : Language.{0, 0}) : Type 1 where
  /-- The universe. -/
  A : Type
  [str : L.Structure A]

attribute [instance] LEnv.str

variable {B} in
open Classical in
/-- **The unknowns of an equation**: the tuple `v (1, ·)` is constant, the
tuple `v (0, ·)` is a constraint of the relation of the equation, and the
constant occurs an odd number of times at the positions of its parity
equation. -/
def AdjP {A : Type} [L.Structure A] (t : Row B) (v : Fin 2 × Fin (arityBound L) → A) : Prop :=
  (∀ k, v (1, k) = v (1, z0)) ∧ RelMap t.val.1.2 (fun j => v (0, pos t.val.1 j)) ∧
    Odd (t.val.2.1.filter fun k => v (0, pos t.val.1 k) = v (1, z0)).card

omit [L.IsRelational] in
open Classical in
theorem defines_adjP (t : Row B) :
    Defines LEnv.A (fun x : LEnv L => x.str) fun x (v : Fin 2 × Fin (arityBound L) → x.A) =>
      AdjP t v := by
  refine (Defines.fall fun k => Defines.eq ((1 : Fin 2), k) ((1 : Fin 2), z0)).and
    (((Defines.formula (Relations.formula t.val.1.2 fun j =>
      Term.var ((0 : Fin 2), pos t.val.1 j))).congr
      fun _ _ => Iff.rfl).and ((Defines.fex fun U : Finset (Fin t.val.1.1) =>
        (Defines.prop (Odd U.card)).and (Defines.fall fun k => (Defines.prop (k ∈ U)).iff
          ((Defines.prop (k ∈ t.val.2.1)).and
            (Defines.eq ((0 : Fin 2), pos t.val.1 k) ((1 : Fin 2), z0))))).congr
            fun x v => ?_))
  constructor
  · intro h
    exact ⟨_, h, fun k => by rw [Finset.mem_filter]⟩
  · rintro ⟨U, hU, hk⟩
    have : U = t.val.2.1.filter fun k => v (0, pos t.val.1 k) = v (1, z0) :=
      Finset.ext fun k => by rw [hk k, Finset.mem_filter]
    rwa [← this]

/-- The formula of the unknowns of an equation. -/
noncomputable def adjF (t : Row B) : L.Formula (Fin 2 × Fin (arityBound L)) :=
  (defines_adjP B t).choose

/-- The formula of the constraint of an equation. -/
noncomputable def atomF (t : Row B) : L.Formula (Fin 1 × Fin (arityBound L)) :=
  Relations.formula t.val.1.2 fun j => Term.var ((0 : Fin 1), pos t.val.1 j)

/-- **The interpretation**: the untagged tuples are the unknowns, the constant
ones standing for the elements; the tuples tagged by an equation `(R, S, c)`
are its instances, at the constraints of `R`. -/
noncomputable def interp :
    FOInterpretation L Language.markedGraph (Option (Row B)) (arityBound L) where
  relFormula {n} R :=
    match n, R with
    | _, .adj => fun tg =>
      match tg 0, tg 1 with
      | some t, none => adjF B t
      | _, _ => ⊥
    | _, .marked => fun tg =>
      match tg 0 with
      | some t => if t.val.2.2 = true then atomF B t else ⊥
      | none => ⊥

variable {A : Type} [L.Structure A]

/-- The unknown of an element. -/
def varPt (a : A) : (interp B).Map A :=
  (none, fun _ => a)

/-- An instance of an equation. -/
def rowPt (t : Row B) (w : Fin (arityBound L) → A) : (interp B).Map A :=
  (some t, w)

omit [L.IsRelational] in
open Classical in
theorem mgAdj_iff (p q : (interp B).Map A) :
    MGAdj p q ↔ ∃ t : Row B, p.1 = some t ∧ q.1 = none ∧ (∀ k, q.2 k = q.2 z0) ∧
      RelMap t.val.1.2 (fun j => p.2 (pos t.val.1 j)) ∧
        Odd (t.val.2.1.filter fun k => p.2 (pos t.val.1 k) = q.2 z0).card := by
  classical
  obtain ⟨_ | tp, wp⟩ := p <;> obtain ⟨_ | tq, wq⟩ := q
  · exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩
  · exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩
  · refine Iff.trans ((defines_adjP B tp).choose_spec ⟨A⟩
      (fun r => (![((some tp, wp) : (interp B).Map A), (none, wq)] r.1).2 r.2)) ?_
    constructor
    · intro h
      exact ⟨tp, rfl, rfl, h.1, h.2.1, h.2.2⟩
    · rintro ⟨t, ht, -, h1, h2, h3⟩
      cases ht
      exact ⟨h1, h2, h3⟩
  · exact ⟨fun h => h.elim, fun ⟨_, _, h, _⟩ => by cases h⟩

omit [L.IsRelational] in
theorem mgMarked_iff (p : (interp B).Map A) :
    MGMarked p ↔ ∃ t : Row B, p.1 = some t ∧ t.val.2.2 = true ∧
      RelMap t.val.1.2 (fun j => p.2 (pos t.val.1 j)) := by
  obtain ⟨_ | ⟨⟨R, S, c⟩, hv⟩, w⟩ := p
  · exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩
  · cases c
    · exact ⟨fun h => h.elim, fun ⟨_, h, hc, _⟩ => by cases h; exact Bool.noConfusion hc⟩
    · constructor
      · intro h
        exact ⟨_, rfl, rfl, h⟩
      · rintro ⟨t, ht, -, h⟩
        cases ht
        exact h

omit [L.IsRelational] in
open Classical in
/-- **The unknowns of an equation set to one**, when its constraint holds: the
elements occurring an odd number of times at the positions of its parity
equation and whose unknown is set to one. -/
theorem adj_set (X : Set ((interp B).Map A)) (h : A → Bool)
    (hX : ∀ a, varPt B a ∈ X ↔ h a = true) (t : Row B) (w : Fin (arityBound L) → A)
    (hR : RelMap t.val.1.2 (fun j => w (pos t.val.1 j))) :
    {q | MGAdj (rowPt B t w) q ∧ q ∈ X} =
      varPt B '' {a | Odd (t.val.2.1.filter fun k => w (pos t.val.1 k) = a).card ∧ h a = true} := by
  ext q
  constructor
  · rintro ⟨hq, hqX⟩
    obtain ⟨t', ht', hq1, hconst, -, hodd⟩ := (mgAdj_iff B _ q).mp hq
    obtain rfl : t' = t := Option.some.inj (ht'.symm.trans rfl)
    have hq : q = varPt B (q.2 z0) := by
      obtain ⟨q1, q2⟩ := q
      change q1 = none at hq1
      subst hq1
      exact Prod.ext rfl (funext hconst)
    refine ⟨q.2 z0, ⟨hodd, (hX _).mp (hq ▸ hqX)⟩, hq.symm⟩
  · rintro ⟨a, ⟨hodd, ha⟩, rfl⟩
    exact ⟨(mgAdj_iff B _ _).mpr ⟨t, rfl, rfl, fun _ => rfl, hR, hodd⟩, (hX a).mpr ha⟩

omit [L.IsRelational] [L.Structure A] in
theorem varPt_injective : Function.Injective (varPt B (A := A)) :=
  fun _ _ h => congrFun (congrArg Prod.snd h) z0

/-- A tuple of the instance, extended to all the coordinates. -/
noncomputable def extT [Nonempty A] (R : RelSym L) (x : Fin R.1 → A) :
    Fin (arityBound L) → A :=
  fun i => if h : (i : ℕ) < R.1 then x ⟨i, h⟩ else Classical.arbitrary A

omit [L.IsRelational] [L.Structure A] in
theorem extT_pos [Nonempty A] (R : RelSym L) (x : Fin R.1 → A) (j : Fin R.1) :
    extT R x (pos R j) = x j := by
  simp [extT, pos]

/-- **The reduction is correct.** -/
theorem csp_iff_xorSat (hmin : IsPolymorphism (L := L) Bool min3) [Finite A] [Nonempty A] :
    (@CSP L _ Bool B).Holds A ↔ XorSat ((interp B).Map A) := by
  have hcl : ∀ (n : ℕ) (R : L.Relations n) a b c, RelMap R a → RelMap R b → RelMap R c →
      RelMap R fun j => xor (xor (a j) (b j)) (c j) := fun n R a b c ha hb hc => by
    have := hmin n R ![a, b, c] fun i => match i with | 0 => ha | 1 => hb | 2 => hc
    simpa [min3] using this
  have hnot : ∀ (t : Row B) (w : Fin (arityBound L) → A) (X : Set ((interp B).Map A)),
      ¬RelMap t.val.1.2 (fun j => w (pos t.val.1 j)) →
        ¬(Odd {q | MGAdj (rowPt B t w) q ∧ q ∈ X}.ncard ↔
          MGMarked (rowPt B t w)) → False := by
    intro t w X hR hne
    have hempty : {q | MGAdj (rowPt B t w) q ∧ q ∈ X} = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨t', ht, -, -, hR', -⟩ := (mgAdj_iff B _ q).mp hq.1
        obtain rfl : t' = t := Option.some.inj (ht.symm.trans rfl)
        exact hR hR'
    refine hne (iff_of_false (by rw [hempty, Set.ncard_empty]; decide) fun hm => ?_)
    obtain ⟨t', ht, -, hR'⟩ := (mgMarked_iff B _).mp hm
    obtain rfl : t' = t := Option.some.inj (ht.symm.trans rfl)
    exact hR hR'
  constructor
  · rintro ⟨f⟩
    let X₀ : Set ((interp B).Map A) := {p | p.1 = none ∧ f (p.2 z0) = true}
    have hX₀ : ∀ a, varPt B a ∈ X₀ ↔ f a = true := fun a => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    refine ⟨(interp B).map_finite A, X₀, fun p => ?_⟩
    rcases hp : p.1 with _ | t
    · have hempty : {q | MGAdj p q ∧ q ∈ X₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun q hq => by
          obtain ⟨_, ht, -⟩ := (mgAdj_iff B _ q).mp hq.1
          rw [hp] at ht
          cases ht
      refine iff_of_false (by rw [hempty, Set.ncard_empty]; decide) fun hm => ?_
      obtain ⟨_, ht, -⟩ := (mgMarked_iff B _).mp hm
      rw [hp] at ht
      cases ht
    · have hpe : p = rowPt B t p.2 := Prod.ext hp rfl
      rw [hpe]
      by_cases hR : RelMap t.val.1.2 (fun j => p.2 (pos t.val.1 j))
      · rw [adj_set B X₀ f hX₀ t p.2 hR, Set.ncard_image_of_injective _ (varPt_injective B),
          odd_ncard_iff]
        have hB := f.map_rel t.val.1.2 _ hR
        refine (t.property _ hB).trans ⟨fun hc => (mgMarked_iff B _).mpr ⟨t, rfl, hc, hR⟩,
          fun hm => ?_⟩
        obtain ⟨t', ht, hc, -⟩ := (mgMarked_iff B _).mp hm
        obtain rfl : t' = t := Option.some.inj (ht.symm.trans rfl)
        exact hc
      · by_contra hne
        exact hnot t p.2 _ hR hne
  · rintro ⟨_, X, hX⟩
    classical
    refine ⟨⟨fun a => decide (varPt B a ∈ X), fun f => isEmptyElim f, ?_⟩⟩
    intro n R x hx
    refine mem_of_affValid (hcl n R) _ fun S c hval => ?_
    let t : Row B := ⟨⟨⟨n, R⟩, S, c⟩, hval⟩
    have hR : RelMap t.val.1.2 (fun j => extT t.val.1 x (pos t.val.1 j)) := by
      simpa only [extT_pos] using hx
    have key := hX (rowPt B t (extT t.val.1 x))
    rw [adj_set B X (fun a => decide (varPt B a ∈ X)) (fun a => decide_eq_true_iff.symm) t _ hR,
      Set.ncard_image_of_injective _ (varPt_injective B), odd_ncard_iff] at key
    simp only [extT_pos] at key
    refine key.trans ⟨fun hm => ?_, fun hc => (mgMarked_iff B _).mpr ⟨t, rfl, hc, hR⟩⟩
    obtain ⟨t', ht, hc, -⟩ := (mgMarked_iff B _).mp hm
    obtain rfl : t' = t := Option.some.inj (ht.symm.trans rfl)
    exact hc

end Reduction

end CspAffine

open CspAffine PPRed in
/-- **The first-order reduction of an affine CSP to XOR-SAT.** -/
noncomputable def cspAffineRed {L : Language.{0, 0}} [L.IsRelational] [Finite (RelSym L)]
    (B : L.Structure Bool) (hmin : IsPolymorphism (L := L) Bool min3) :
    @CSP L _ Bool B ≤ᶠᵒ XorSat where
  Tag := Option (Row B)
  dim := arityBound L
  toInterpretation := interp B
  correct A _ _ _ := csp_iff_xorSat B (A := A) hmin

/-- **Schaefer's theorem, affine case**: the CSP of a Boolean template with
minority as a polymorphism is in PTIME. -/
theorem csp_mem_PTIME_of_min {L : Language.{0, 0}} [L.IsRelational]
    [Finite (PPRed.RelSym L)] (B : L.Structure Bool) (h : IsPolymorphism (L := L) Bool min3) :
    @CSP L _ Bool B ∈ PTIME :=
  PTIME.mem_of_foReduction (cspAffineRed B h) xorSat_mem_PTIME

end DescriptiveComplexity
