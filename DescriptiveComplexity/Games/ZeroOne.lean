/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Games.Extension
public import DescriptiveComplexity.Problems.Even
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The 0-1 law

**Fagin's 0-1 law** ([Glebskii et al. 1969][glebskii1969range];
[Fagin 1976][fagin1976probabilities]): over a finite relational vocabulary
without nullary symbols, the proportion of the structures with universe
`{0, …, n - 1}` satisfying a first-order sentence tends to `0` or to `1`
(`DescriptiveComplexity.zero_one_law`).

The structures are counted *labeled*: a structure on `Fin n` is the set of its
true atomic facts (`DescriptiveComplexity.Atom`), all equally likely, so every
fact holds independently with probability one half
(`DescriptiveComplexity.prob`). The proof is the classical one, finitely:

* almost every structure satisfies the `k`-th extension axioms
  (`DescriptiveComplexity.tendsto_prob_not_extAxioms`): a given extension of a
  given tuple of `j` points fails at each of the `n - j` other points
  independently, with probability less than one, and there are polynomially
  many tuples and a constant number of extensions;
* any two structures satisfying them are `k`-round equivalent
  (`DescriptiveComplexity.efEquiv_of_extAxioms`), so a sentence of quantifier
  rank `k` has the same truth value on all of them.

So a problem whose proportion of yes-instances does not converge to `0` or `1`
is not first-order definable without an order
(`DescriptiveComplexity.FODefinableFree.tendsto_prob`); EVEN is the standard
example (`DescriptiveComplexity.even_not_foDefinableFree_of_zero_one`). With an
order the law fails (the least element is in a unary relation with probability
one half), and nothing here is claimed for order-invariant definability.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder Language Structure Filter Topology

/-! ### Counting -/

section Counting

/-- A property and its negation partition a finite type. -/
theorem card_subtype_add_card_not {α : Type} [Finite α] (p : α → Prop) :
    Nat.card {x // p x} + Nat.card {x // ¬p x} = Nat.card α :=
  (Nat.card_sum).symm.trans (Nat.card_congr (by classical exact Equiv.sumCompl p))

/-- Counting is monotone. -/
theorem card_subtype_le_of_imp {α : Type} [Finite α] {p q : α → Prop}
    (h : ∀ x, p x → q x) : Nat.card {x // p x} ≤ Nat.card {x // q x} :=
  Nat.card_le_card_of_injective (Subtype.map id h) fun _ _ e =>
    Subtype.ext (congrArg Subtype.val e :)

/-- **The union bound.** -/
theorem card_exists_le {α ι : Type} [Finite α] [Fintype ι] (F : ι → α → Prop) :
    Nat.card {x // ∃ i, F i x} ≤ ∑ i, Nat.card {x // F i x} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Finset.univ.filter fun x => ∃ i, F i x).card
      = (Finset.univ.biUnion fun i => Finset.univ.filter (F i)).card := by
        congr 1
        ext x
        simp
    _ ≤ _ := Finset.card_biUnion_le

/-- Two truth values. -/
theorem card_prop : Nat.card Prop = 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prop]

/-- All but one of the predicates on a finite type. -/
theorem card_ne_pred {G : Type} [Finite G] (τ : G → Prop) :
    Nat.card {v : G → Prop // v ≠ τ} = 2 ^ Nat.card G - 1 := by
  have h := card_subtype_add_card_not (α := G → Prop) (· = τ)
  rw [Nat.card_unique, Nat.card_fun, card_prop] at h
  change Nat.card {v : G → Prop // ¬v = τ} = _
  omega

/-- **Independent events on disjoint blocks of coordinates**: the proportion
of the predicates on `X` differing from a prescribed pattern on each of `|I|`
disjoint blocks of `|G|` coordinates. -/
theorem card_avoid {X I G : Type} [Finite X] [Finite I] [Finite G] (e : I × G → X)
    (he : Function.Injective e) (τ : I → G → Prop) :
    (Nat.card {S : X → Prop // ∀ i, ¬∀ g, (S (e (i, g)) ↔ τ i g)} : ℝ) / Nat.card (X → Prop) =
      (1 - (1 / 2 : ℝ) ^ Nat.card G) ^ Nat.card I := by
  classical
  have := Fintype.ofFinite I
  let Y := {x // x ∉ Set.range e}
  let E : (I × G) ⊕ Y ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range e))
  let F : (X → Prop) ≃ (I → G → Prop) × (Y → Prop) :=
    (E.arrowCongr (Equiv.refl Prop)).symm.trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))
  have hF : ∀ S i g, (F S).1 i g = S (e (i, g)) := fun _ _ _ => rfl
  have hc : Nat.card {S : X → Prop // ∀ i, ¬∀ g, (S (e (i, g)) ↔ τ i g)} =
      (2 ^ Nat.card G - 1) ^ Nat.card I * 2 ^ Nat.card Y := by
    rw [Nat.card_congr (F.subtypeEquiv (p := fun S => ∀ i, ¬∀ g, (S (e (i, g)) ↔ τ i g))
      (q := fun p => ∀ i, p.1 i ≠ τ i) fun S => by
        simp only [ne_eq, funext_iff, eq_iff_iff, hF]),
      Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun f : I → G → Prop => ∀ i, f i ≠ τ i)), Nat.card_prod,
      Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i v => v ≠ τ i)), Nat.card_pi,
      Nat.card_fun, card_prop]
    simp only [card_ne_pred, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
  have ht : Nat.card (X → Prop) = (2 ^ Nat.card G) ^ Nat.card I * 2 ^ Nat.card Y := by
    rw [Nat.card_congr F, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, card_prop]
  rw [hc, ht]
  have h1 : 1 ≤ 2 ^ Nat.card G := Nat.one_le_two_pow
  push_cast [Nat.cast_sub h1]
  rw [mul_div_mul_right _ _ (by positivity), ← div_pow]
  congr 1
  rw [sub_div, div_self (by positivity), one_div_pow]

/-- The union bound, with a common bound on the proportions. -/
theorem card_exists_div_le {α ι : Type} [Finite α] [Finite ι] (F : ι → α → Prop) {T b : ℝ}
    (hT : 0 < T) (h : ∀ i, (Nat.card {x // F i x} : ℝ) / T ≤ b) :
    (Nat.card {x // ∃ i, F i x} : ℝ) / T ≤ Nat.card ι * b := by
  have := Fintype.ofFinite ι
  rw [div_le_iff₀ hT]
  calc (Nat.card {x // ∃ i, F i x} : ℝ) ≤ ∑ i, (Nat.card {x // F i x} : ℝ) := by
        exact_mod_cast card_exists_le F
    _ ≤ ∑ _i : ι, b * T := Finset.sum_le_sum fun i _ => (div_le_iff₀ hT).mp (h i)
    _ = Nat.card ι * b * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, mul_assoc]

/-- A polynomial against a geometric decay. -/
theorem tendsto_pow_mul_pow_sub (j : ℕ) (C : ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ j * C * q ^ (n - j)) atTop (𝓝 0) := by
  rcases h0.eq_or_lt with rfl | hq
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [zero_pow (by omega), mul_zero]
  · have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one j
      (abs_lt.mpr ⟨by linarith, h1⟩)).mul_const (C * (q ^ j)⁻¹))
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    have : q ^ n = q ^ (n - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hn]
    rw [this]
    field_simp

end Counting

/-! ### Random structures -/

section Random

variable {L : Language.{0, 0}}

/-- The **atomic facts** over the universe `{0, …, n - 1}`. -/
abbrev Atom (L : Language.{0, 0}) (n : ℕ) : Type :=
  Σ s : RelSym L, Fin s.1 → Fin n

/-- The structure on `{0, …, n - 1}` whose true facts are `S`. -/
def Model {n : ℕ} (_S : Atom L n → Prop) : Type :=
  Fin n

instance {n : ℕ} (S : Atom L n → Prop) : Finite (Model S) :=
  inferInstanceAs (Finite (Fin n))

instance {n : ℕ} [NeZero n] (S : Atom L n → Prop) : Nonempty (Model S) :=
  inferInstanceAs (Nonempty (Fin n))

instance [L.IsRelational] {n : ℕ} (S : Atom L n → Prop) : L.Structure (Model S) where
  funMap f := isEmptyElim f
  RelMap {l} R x := S ⟨⟨l, R⟩, x⟩

/-- **The proportion** of the structures on `{0, …, n - 1}` with property
`P`, all structures counted alike. -/
noncomputable def prob (L : Language.{0, 0}) (n : ℕ) (P : (Atom L n → Prop) → Prop) : ℝ :=
  Nat.card {S // P S} / Nat.card (Atom L n → Prop)

variable [Finite (RelSym L)] {n : ℕ}

theorem card_structures_pos : (0 : ℝ) < Nat.card (Atom L n → Prop) := by
  exact_mod_cast Nat.card_pos

omit [Finite (RelSym L)] in
theorem prob_nonneg (P : (Atom L n → Prop) → Prop) : 0 ≤ prob L n P := by
  unfold prob
  positivity

theorem prob_add_prob_not (P : (Atom L n → Prop) → Prop) :
    prob L n P + prob L n (fun S => ¬P S) = 1 := by
  unfold prob
  rw [← add_div, div_eq_one_iff_eq card_structures_pos.ne']
  exact_mod_cast card_subtype_add_card_not P

theorem prob_le_of_imp {P Q : (Atom L n → Prop) → Prop} (h : ∀ S, P S → Q S) :
    prob L n P ≤ prob L n Q :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_subtype_le_of_imp h)
    card_structures_pos.le

/-! ### Almost every structure satisfies the extension axioms -/

/-- The fact `t` at the extension of `a` by `c`, as an atomic fact. -/
def extAtom {j : ℕ} (a : Fin j → Fin n) (c : Fin n) (t : NewAtom L j) : Atom L n :=
  ⟨t.val.1, fun p => Fin.snoc (α := fun _ => Fin n) a c (t.val.2 p)⟩

/-- The extension `τ` of `a` is realized nowhere. -/
def ExtFails {j : ℕ} (a : Fin j → Fin n) (τ : NewAtom L j → Prop) (S : Atom L n → Prop) : Prop :=
  ∀ c : {c // c ∉ Set.range a}, ¬∀ t, (S (extAtom a c t) ↔ τ t)

omit [Finite (RelSym L)] in
/-- Distinct points outside an injective tuple give disjoint blocks of facts. -/
theorem extAtom_injective {j : ℕ} {a : Fin j → Fin n} (ha : Function.Injective a) :
    Function.Injective fun x : {c // c ∉ Set.range a} × NewAtom L j => extAtom a x.1 x.2 := by
  rintro ⟨⟨c, hc⟩, ⟨⟨s, g⟩, p, hp⟩⟩ ⟨⟨c', hc'⟩, ⟨⟨s', g'⟩, p', hp'⟩⟩ e
  simp only [extAtom, Sigma.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have e := congr_fun (eq_of_heq e)
  have hcc : c = c' := by
    have hp : g p = Fin.last j := hp
    have := e p
    rw [hp, Fin.snoc_last] at this
    by_cases hq : g' p = Fin.last j
    · rw [hq, Fin.snoc_last] at this
      exact this
    · rw [snoc_of_ne_last a c' hq] at this
      exact absurd ⟨_, this.symm⟩ hc
  subst hcc
  have hg : g = g' := funext fun q => Fin.snoc_injective_of_injective ha hc (e q)
  subst hg
  rfl

/-- **One extension fails with exponentially small probability.** -/
theorem prob_extFails {j : ℕ} {a : Fin j → Fin n} (ha : Function.Injective a)
    (τ : NewAtom L j → Prop) :
    prob L n (ExtFails a τ) = (1 - (1 / 2 : ℝ) ^ Nat.card (NewAtom L j)) ^ (n - j) := by
  have hI : Nat.card {c // c ∉ Set.range a} = n - j := by
    have h := card_subtype_add_card_not (α := Fin n) (· ∈ Set.range a)
    rw [show Nat.card {c // c ∈ Set.range a} = j from
      (Nat.card_range_of_injective ha).trans (Nat.card_fin j), Nat.card_fin] at h
    omega
  rw [← hI]
  exact card_avoid _ (extAtom_injective ha) fun _ => τ

omit [Finite (RelSym L)] in
/-- A structure not satisfying the `k`-th extension axioms has an extension
realized nowhere. -/
theorem exists_extFails_of_not {k : ℕ} [L.IsRelational] {S : Atom L n → Prop}
    (h : ¬ExtAxioms L k (Model S)) :
    ∃ j : Fin k, ∃ x : {a : Fin j → Fin n // Function.Injective a} × (NewAtom L j → Prop),
      ExtFails x.1.val x.2 S := by
  simp only [ExtAxioms, not_forall, not_exists, not_and] at h
  obtain ⟨j, hj, a, ha, τ, h⟩ := h
  exact ⟨⟨j, hj⟩, ⟨⟨a, ha⟩, τ⟩, fun c hc => (h c.val c.property).elim fun t ht => ht (hc t)⟩

/-- The decay rate of the extensions of `j` points. -/
noncomputable def extRate (L : Language.{0, 0}) (j : ℕ) : ℝ :=
  1 - (1 / 2 : ℝ) ^ Nat.card (NewAtom L j)

omit [Finite (RelSym L)] in
theorem extRate_nonneg (j : ℕ) : 0 ≤ extRate L j :=
  sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))

omit [Finite (RelSym L)] in
theorem extRate_lt_one (j : ℕ) : extRate L j < 1 :=
  sub_lt_self _ (by positivity)

/-- **The union bound for the extension axioms.** -/
theorem prob_not_extAxioms_le [L.IsRelational] (k : ℕ) :
    prob L n (fun S => ¬ExtAxioms L k (Model S)) ≤
      ∑ j : Fin k, (n : ℝ) ^ (j : ℕ) * 2 ^ Nat.card (NewAtom L j) * extRate L j ^ (n - j) := by
  calc prob L n (fun S => ¬ExtAxioms L k (Model S))
      ≤ prob L n (fun S => ∃ j : Fin k,
          ∃ x : {a : Fin j → Fin n // Function.Injective a} × (NewAtom L j → Prop),
            ExtFails x.1.val x.2 S) := prob_le_of_imp fun _ => exists_extFails_of_not
    _ ≤ ∑ j : Fin k, (Nat.card ({a : Fin j → Fin n // Function.Injective a} ×
          (NewAtom L j → Prop)) : ℝ) * extRate L j ^ (n - j) := by
        unfold prob
        rw [div_le_iff₀ card_structures_pos]
        calc (Nat.card {S // ∃ j : Fin k, ∃ x : {a : Fin j → Fin n // Function.Injective a} ×
                (NewAtom L j → Prop), ExtFails x.1.val x.2 S} : ℝ)
            ≤ ∑ j : Fin k, (Nat.card {S // ∃ x : {a : Fin j → Fin n // Function.Injective a} ×
                (NewAtom L j → Prop), ExtFails x.1.val x.2 S} : ℝ) := by
              have := card_exists_le (α := Atom L n → Prop) fun (j : Fin k) S =>
                ∃ x : {a : Fin j → Fin n // Function.Injective a} × (NewAtom L j → Prop),
                  ExtFails x.1.val x.2 S
              exact_mod_cast this
          _ ≤ ∑ j : Fin k, (Nat.card ({a : Fin j → Fin n // Function.Injective a} ×
                (NewAtom L j → Prop)) : ℝ) * extRate L j ^ (n - j) *
                Nat.card (Atom L n → Prop) := by
              refine Finset.sum_le_sum fun j _ => (div_le_iff₀ card_structures_pos).mp ?_
              exact card_exists_div_le _ card_structures_pos fun x =>
                (prob_extFails x.1.property x.2).le
          _ = _ := by rw [Finset.sum_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_
          (pow_nonneg (extRate_nonneg _) _)
        rw [Nat.card_prod, Nat.card_fun, card_prop]
        push_cast
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (Nat.card {a : Fin j → Fin n // Function.Injective a} : ℝ)
            ≤ Nat.card (Fin j → Fin n) := by
              exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
          _ = (n : ℝ) ^ (j : ℕ) := by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]; push_cast; rfl

/-- **Almost every structure satisfies the `k`-th extension axioms.** -/
theorem tendsto_prob_not_extAxioms [L.IsRelational] (k : ℕ) :
    Tendsto (fun n => prob L n fun S => ¬ExtAxioms L k (Model S)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ =>
    tendsto_pow_mul_pow_sub j (2 ^ Nat.card (NewAtom L j)) (extRate_nonneg (L := L) j)
      (extRate_lt_one j)
  rw [Finset.sum_const_zero] at h
  exact squeeze_zero (fun n => prob_nonneg _) (fun n => prob_not_extAxioms_le k) h

/-! ### The law -/

/-- **Fagin's 0-1 law**: over a finite relational vocabulary without nullary
symbols, the proportion of the structures on `{0, …, n - 1}` satisfying a
first-order sentence tends to `0` or to `1`. -/
theorem zero_one_law [L.IsRelational] [IsEmpty (L.Relations 0)] (φ : L.Sentence) :
    Tendsto (fun n => prob L n fun S => Model S ⊨ φ) atTop (𝓝 0) ∨
      Tendsto (fun n => prob L n fun S => Model S ⊨ φ) atTop (𝓝 1) := by
  set k := qdepth φ
  have hext := tendsto_prob_not_extAxioms (L := L) k
  have agree : ∀ {m m' : ℕ} {S : Atom L m → Prop} {S' : Atom L m' → Prop},
      ExtAxioms L k (Model S) → ExtAxioms L k (Model S') → (Model S ⊨ φ ↔ Model S' ⊨ φ) :=
    fun h h' => realize_sentence_of_efEquiv (efEquiv_of_extAxioms h h') φ le_rfl
  by_cases hφ : ∃ (m : ℕ) (S : Atom L m → Prop), ExtAxioms L k (Model S) ∧ Model S ⊨ φ
  · obtain ⟨m, S₀, h₀, hφ₀⟩ := hφ
    right
    have hle : ∀ n, prob L n (fun S => ¬Model S ⊨ φ) ≤
        prob L n fun S => ¬ExtAxioms L k (Model S) :=
      fun n => prob_le_of_imp fun S hS hE => hS ((agree hE h₀).mpr hφ₀)
    have h0 := squeeze_zero (fun n => prob_nonneg _) hle hext
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    linarith [prob_add_prob_not (L := L) (n := n) fun S => Model S ⊨ φ]
  · left
    push Not at hφ
    exact squeeze_zero (fun n => prob_nonneg _)
      (fun n => prob_le_of_imp fun S hS hE => hφ n S hE hS) hext

omit [Finite (RelSym L)] in
/-- Proportions only depend on the property up to equivalence. -/
theorem prob_congr {P Q : (Atom L n → Prop) → Prop} (h : ∀ S, P S ↔ Q S) :
    prob L n P = prob L n Q := by
  rw [funext fun S => propext (h S)]

/-- **First-order problems obey the 0-1 law**: the proportion of the
yes-instances on `{0, …, n - 1}` of a problem defined by a first-order
sentence without an order tends to `0` or to `1`. -/
theorem FODefinableFree.tendsto_prob [L.IsRelational] [IsEmpty (L.Relations 0)]
    {P : DecisionProblem L} (h : FODefinableFree P) :
    Tendsto (fun n => prob L n fun S => P (Model S)) atTop (𝓝 0) ∨
      Tendsto (fun n => prob L n fun S => P (Model S)) atTop (𝓝 1) := by
  obtain ⟨φ, hφ⟩ := h
  have e : (fun n => prob L n fun S => Model S ⊨ φ) =ᶠ[atTop]
      fun n => prob L n fun S => P (Model S) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : NeZero n := ⟨by omega⟩
    exact prob_congr fun S => (hφ (Model S)).symm
  exact (zero_one_law φ).imp (·.congr' e) (·.congr' e)

end Random

/-! ### EVEN -/

instance : IsEmpty (RelSym Language.empty) :=
  ⟨fun x => isEmptyElim x.2⟩

/-- **EVEN breaks the 0-1 law**: the proportion of its yes-instances on
`{0, …, n - 1}` is `1` for even `n` and `0` for odd `n`, so it is not
first-order definable without an order. This is the third proof of
`DescriptiveComplexity.even_not_foDefinableFree` in the library, after the game
on bare sets and pebble counting; it is here to show the hypotheses of
`DescriptiveComplexity.FODefinableFree.tendsto_prob` met. -/
theorem even_not_foDefinableFree_of_zero_one : ¬FODefinableFree EVEN := by
  intro h
  have hp : ∀ n, prob Language.empty n (fun S => EVEN (Model S)) = if Even n then 1 else 0 := by
    intro n
    have hc : ∀ S : Atom Language.empty n → Prop, EVEN (Model S) ↔ Even n := fun S => by
      rw [even_holds_iff]
      exact Iff.of_eq (congrArg Even (Nat.card_fin n))
    rw [prob_congr hc]
    split_ifs with he
    · rw [prob_congr (Q := fun _ => True) fun _ => iff_true_intro he]
      unfold prob
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]
      exact div_self card_structures_pos.ne'
    · rw [prob_congr (Q := fun _ => False) fun _ => iff_false_intro he]
      unfold prob
      rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
  rcases h.tendsto_prob with h0 | h1
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    have := hN (2 * N) (by omega)
    simp [hp] at this
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    have := hN (2 * N + 1) (by omega)
    simp [hp] at this

end DescriptiveComplexity
