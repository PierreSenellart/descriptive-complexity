/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Diophantine.Arith
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# A bounded universal quantifier preserves Diophantine sets

**`DescriptiveComplexity.forall_lt_dioph`**: if `S` is Diophantine, so is
`{v | ∀ k < f v, (k :: v) ∈ S}`. This is the theorem of Davis, Putnam and
Robinson ([Davis, Putnam, and Robinson 1961][davis1961decision]), made
unconditional by Matiyasevich's theorem that exponentiation is Diophantine
(Mathlib's `Dioph.pow_dioph`), and the step from which every recursively
enumerable set is Diophantine.

The proof is the Chinese remainder argument of
[Davis 1973][davis1973hilbert]. Write the matrix as `∃ x, P k x = 0` with
finitely many unknowns `x`, all values `x i` bounded by some `u`, and `|P|`
bounded by `Q` on the range in question. With `t = Q !`, the numbers
`1 + (k + 1) * t` for `k < y` are pairwise coprime and all their prime factors
exceed `Q`. So the `y` witnesses `x` are coded by one tuple `z` – the Chinese
remainders – and the index `k` by one number `c`, and the `y` equations
`P k x = 0` become the single congruence `P c z ≡ 0` modulo the product of the
moduli. That `z i` is small modulo each prime factor is in turn the
divisibility of `z i * (z i - 1) * ⋯ * (z i - u)` by the product.

## Main statements

* `DescriptiveComplexity.dioph_finite_dummies` – a Diophantine set is defined
  by a polynomial with *finitely many* unknowns;
* `DescriptiveComplexity.forall_lt_iff_exists_code` – the number-theoretic
  core, with no polynomial in it;
* `DescriptiveComplexity.forall_lt_dioph_option`,
  `DescriptiveComplexity.forall_lt_dioph` – the theorem.
-/

@[expose] public section

namespace DescriptiveComplexity

open Nat Finset Dioph Sum Fin2 Function

open scoped Dioph

local infixr:67 " ::ₒ " => Option.elim'

local infixr:65 " ⊗ " => Sum.elim

/-! ### Three facts about polynomials -/

/-- A polynomial depends on finitely many of its variables. -/
theorem poly_exists_support {γ : Type*} (p : Poly γ) :
    ∃ s : Finset γ, ∀ x y : γ → ℕ, (∀ i ∈ s, x i = y i) → p x = p y := by
  classical
  induction p using Poly.induction with
  | H1 i => exact ⟨{i}, fun x y h => by simpa using h i (Finset.mem_singleton_self i)⟩
  | H2 n => exact ⟨∅, fun _ _ _ => rfl⟩
  | H3 f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨s', hs'⟩ := hg
    refine ⟨s ∪ s', fun x y h => ?_⟩
    change f x - g x = f y - g y
    rw [hs x y fun i hi => h i (Finset.mem_union_left _ hi),
      hs' x y fun i hi => h i (Finset.mem_union_right _ hi)]
  | H4 f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨s', hs'⟩ := hg
    refine ⟨s ∪ s', fun x y h => ?_⟩
    change f x * g x = f y * g y
    rw [hs x y fun i hi => h i (Finset.mem_union_left _ hi),
      hs' x y fun i hi => h i (Finset.mem_union_right _ hi)]

/-- A polynomial respects congruences of its arguments. -/
theorem poly_modEq {γ : Type*} (p : Poly γ) (m : ℤ) {x y : γ → ℕ}
    (h : ∀ i, (x i : ℤ) ≡ y i [ZMOD m]) : p x ≡ p y [ZMOD m] := by
  induction p using Poly.induction with
  | H1 i => exact h i
  | H2 n => exact Int.ModEq.refl _
  | H3 f g hf hg => exact hf.sub hg
  | H4 f g hf hg => exact hf.mul hg

/-- A polynomial is bounded, on every box, by a polynomial evaluated at the
corner of the box. -/
theorem poly_exists_bound {γ : Type*} (p : Poly γ) :
    ∃ q : Poly γ, ∀ x y : γ → ℕ, (∀ i, x i ≤ y i) → ((p x).natAbs : ℤ) ≤ q y := by
  simp only [Int.natCast_natAbs]
  induction p using Poly.induction with
  | H1 i =>
    refine ⟨Poly.proj i, fun x y h => ?_⟩
    change |(x i : ℤ)| ≤ (y i : ℤ)
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast h i
  | H2 n => exact ⟨Poly.const |n|, fun _ _ _ => le_rfl⟩
  | H3 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    refine ⟨qf + qg, fun x y h => ?_⟩
    change |f x - g x| ≤ qf y + qg y
    exact (abs_sub _ _).trans (add_le_add (hqf x y h) (hqg x y h))
  | H4 f g hf hg =>
    obtain ⟨qf, hqf⟩ := hf
    obtain ⟨qg, hqg⟩ := hg
    refine ⟨qf * qg, fun x y h => ?_⟩
    change |f x * g x| ≤ qf y * qg y
    rw [abs_mul]
    exact mul_le_mul (hqf x y h) (hqg x y h) (abs_nonneg _)
      ((abs_nonneg _).trans (hqf x y h))

/-- **A Diophantine set is defined with finitely many unknowns.** The
definition of `Dioph` lets the unknowns range over an arbitrary type; a
polynomial reads finitely many of them, and the rest are dropped. -/
theorem dioph_finite_dummies {α : Type} {S : Set (α → ℕ)} (h : Dioph S) :
    ∃ (β : Type) (_ : Fintype β) (p : Poly (α ⊕ β)), ∀ v, v ∈ S ↔ ∃ t : β → ℕ, p (v ⊗ t) = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := h
  obtain ⟨s, hs⟩ := poly_exists_support p
  let f : α ⊕ β → α ⊕ Option {b : β // Sum.inr b ∈ s} := fun c =>
    match c with
    | Sum.inl a => Sum.inl a
    | Sum.inr b => if hb : Sum.inr b ∈ s then Sum.inr (some ⟨b, hb⟩) else Sum.inr none
  have hfin : Finite {b : β // (Sum.inr b : α ⊕ β) ∈ s} :=
    Finite.of_injective (fun b => (⟨Sum.inr b.val, b.property⟩ : s)) fun b b' hbb => by
      have := congrArg Subtype.val hbb
      exact Subtype.ext (Sum.inr_injective this)
  refine ⟨Option {b : β // Sum.inr b ∈ s}, Fintype.ofFinite _, p.map f, fun v => ?_⟩
  rw [hp v]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun o => o.elim 0 fun b => t b.val, ?_⟩
    rw [Poly.map_apply, ← ht]
    refine hs _ _ fun c hc => ?_
    rcases c with a | b
    · rfl
    · simp [f, hc]
  · rintro ⟨t', ht'⟩
    refine ⟨fun b => (v ⊗ t') (f (Sum.inr b)), ?_⟩
    rw [Poly.map_apply] at ht'
    rw [← ht']
    congr 1
    funext c
    rcases c with a | b <;> rfl

/-- A finite conjunction of Diophantine sets is Diophantine. -/
theorem dioph_forall_finite {α β : Type} [Finite β] {S : β → Set (α → ℕ)}
    (h : ∀ b, Dioph (S b)) : Dioph {v | ∀ b, v ∈ S b} := by
  have := Fintype.ofFinite β
  have hl := DiophList.forall ((Finset.univ : Finset β).toList.map S)
    (List.forall_iff_forall_mem.mpr fun T hT => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hT
      exact h b)
  refine Dioph.ext hl fun v => ?_
  change List.Forall _ _ ↔ ∀ b, v ∈ S b
  rw [List.forall_iff_forall_mem]
  simp

/-! ### The moduli -/

section Moduli

variable {t Q : ℕ}

private theorem not_dvd_of_dvd_one_add {p j t : ℕ} (hp : p.Prime) (h : p ∣ 1 + j * t) :
    ¬p ∣ t := fun ht =>
  hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_left (ht.mul_left j)).mp h))

/-- A prime factor of a modulus exceeds `Q`. -/
private theorem lt_of_prime_dvd {p k : ℕ} (hp : p.Prime) (h : p ∣ 1 + (k + 1) * Q !) : Q < p := by
  by_contra hle
  exact not_dvd_of_dvd_one_add hp h (Nat.dvd_factorial hp.pos (Nat.le_of_not_lt hle))

/-- The moduli are pairwise coprime. -/
private theorem coprime_moduli {y : ℕ} (hy : y ≤ Q) :
    ((range y : Finset ℕ) : Set ℕ).Pairwise (Coprime on fun k => 1 + (k + 1) * Q !) := by
  have key : ∀ k l, k < l → l < y → Coprime (1 + (k + 1) * Q !) (1 + (l + 1) * Q !) := by
    intro k l hkl hl
    refine Nat.coprime_of_dvd fun p hp hk hl' => ?_
    have hnt := not_dvd_of_dvd_one_add hp hk
    have hsub : p ∣ (l - k) * Q ! := by
      have h := Nat.dvd_sub hl' hk
      have e : ∀ t : ℕ, 1 + (l + 1) * t - (1 + (k + 1) * t) = (l - k) * t := by
        intro t
        obtain ⟨d, rfl⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
        rw [Nat.add_sub_cancel_left]
        have : 1 + (k + d + 1) * t = 1 + (k + 1) * t + d * t := by ring
        omega
      rwa [e] at h
    rcases (Nat.Prime.dvd_mul hp).mp hsub with h | h
    · have hle : p ≤ l - k := Nat.le_of_dvd (by omega) h
      exact hnt (Nat.dvd_factorial hp.pos (by omega))
    · exact hnt h
  intro k hk l hl hkl
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · exact key k l h (Finset.mem_range.mp hl)
  · exact (key l k h (Finset.mem_range.mp hk)).symm

/-- The index is recovered from its code, modulo anything coprime to `t` that
divides both `1 + (c + 1) * t` and `1 + (k + 1) * t`. -/
private theorem code_modEq {m c k : ℕ} (hco : Coprime m t) (hc : m ∣ 1 + (c + 1) * t)
    (hk : m ∣ 1 + (k + 1) * t) : c ≡ k [MOD m] := by
  have h : 1 + (c + 1) * t ≡ 1 + (k + 1) * t [MOD m] :=
    ((Nat.modEq_zero_iff_dvd).mpr hc).trans ((Nat.modEq_zero_iff_dvd).mpr hk).symm
  exact Nat.ModEq.add_right_cancel' 1
    (Nat.ModEq.cancel_right_of_coprime hco (Nat.ModEq.add_left_cancel' 1 h))

/-- The product of the moduli is `1` modulo `t`. -/
private theorem prodSeq_eq_one_add (y t : ℕ) : ∃ c, prodSeq y t = 1 + c * t := by
  induction y with
  | zero => exact ⟨0, by simp [prodSeq]⟩
  | succ y ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (y + 1) + c * t * (y + 1), ?_⟩
    unfold prodSeq at hc ⊢
    rw [Finset.prod_range_succ, hc]
    ring

/-- What the moduli all divide, their product divides. -/
private theorem prodSeq_dvd_int {y : ℕ} (hy : y ≤ Q) {w : ℤ}
    (h : ∀ k < y, ((1 + (k + 1) * Q ! : ℕ) : ℤ) ∣ w) : ((prodSeq y Q ! : ℕ) : ℤ) ∣ w := by
  unfold prodSeq
  rw [Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun k hk l hl hkl => ?_) fun k hk =>
    h k (Finset.mem_range.mp hk)
  exact Nat.isCoprime_iff_coprime.mpr (coprime_moduli hy hk hl hkl)

end Moduli

/-! ### Small residues, as a divisibility -/

/-- A number congruent to some `j ≤ u` has its falling factorial of length
`u + 1` divisible by the modulus. -/
private theorem dvd_descFactorial {m z j u : ℕ} (h : z ≡ j [MOD m]) (hj : j ≤ u) :
    m ∣ z.descFactorial (u + 1) := by
  by_cases hz : z < u + 1
  · rw [Nat.descFactorial_of_lt hz]; exact dvd_zero _
  · rw [Nat.descFactorial_eq_prod_range]
    exact ((Nat.modEq_iff_dvd' (by omega)).mp h.symm).trans
      (Finset.dvd_prod_of_mem (fun i => z - i) (Finset.mem_range.mpr (by omega)))

/-- Conversely, a prime dividing the falling factorial sees a small residue. -/
private theorem exists_modEq_of_dvd_descFactorial {p z : ℕ} (hp : p.Prime) :
    ∀ n, p ∣ z.descFactorial n → ∃ j, j < n ∧ z ≡ j [MOD p]
  | 0, h => absurd (Nat.dvd_one.mp (by simpa using h)) hp.one_lt.ne'
  | n + 1, h => by
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · by_cases hn : n ≤ z
      · exact ⟨n, Nat.lt_succ_self n, ((Nat.modEq_iff_dvd' hn).mpr h).symm⟩
      · exact ⟨z, by omega, Nat.ModEq.refl _⟩
    · obtain ⟨j, hj, hz⟩ := exists_modEq_of_dvd_descFactorial hp n h
      exact ⟨j, Nat.lt_succ_of_lt hj, hz⟩

/-! ### The core: `y` equations as one congruence -/

/-- **The Chinese remainder coding of a bounded universal quantifier.** Let
`P k x` be an integer-valued function of an index and of finitely many
unknowns that respects congruences, and whose absolute value is at most `Q` as
long as `k < y` and the unknowns are at most `u`, with `u < Q` and `y ≤ Q`.
Then `P k x = 0` has a solution bounded by `u` for every `k < y` exactly when
a code `c` of the indices and a code `z` of the solutions exist: the product of
the moduli `1 + (k + 1) * Q !` divides `1 + (c + 1) * Q !`, each falling
factorial `(z i) * ⋯ * (z i - u)`, and `P c z`. -/
theorem forall_lt_iff_exists_code {β : Type} (P : ℕ → (β → ℕ) → ℤ) {y u Q : ℕ}
    (hcong : ∀ (m : ℕ) (k k' : ℕ) (x x' : β → ℕ), k ≡ k' [MOD m] → (∀ i, x i ≡ x' i [MOD m]) →
      P k x ≡ P k' x' [ZMOD m])
    (hbound : ∀ k < y, ∀ x : β → ℕ, (∀ i, x i ≤ u) → (P k x).natAbs ≤ Q)
    (hu : u < Q) (hy : y ≤ Q) :
    (∀ k < y, ∃ x : β → ℕ, (∀ i, x i ≤ u) ∧ P k x = 0) ↔
      ∃ (c : ℕ) (z : β → ℕ), prodSeq y Q ! ∣ 1 + (c + 1) * Q ! ∧
        (∀ i, prodSeq y Q ! ∣ (z i).descFactorial (u + 1)) ∧
        ((prodSeq y Q ! : ℕ) : ℤ) ∣ P c z := by
  have hmem : ∀ k < y, 1 + (k + 1) * Q ! ∣ prodSeq y Q ! := fun k hk =>
    Finset.dvd_prod_of_mem (fun k => 1 + (k + 1) * Q !) (Finset.mem_range.mpr hk)
  constructor
  · intro h
    choose x hxu hx0 using h
    let X : ℕ → β → ℕ := fun k => if hk : k < y then x k hk else 0
    have hXu : ∀ k < y, ∀ i, X k i ≤ u := fun k hk i => by
      simp only [X, hk, ↓reduceDIte]; exact hxu k hk i
    have hX0 : ∀ k < y, P k (X k) = 0 := fun k hk => by
      simp only [X, hk, ↓reduceDIte]; exact hx0 k hk
    let z : β → ℕ := fun i =>
      (Nat.chineseRemainderOfFinset (fun k => X k i) (fun k => 1 + (k + 1) * Q !) (range y)
        (fun k _ => by omega) (coprime_moduli hy) : ℕ)
    have hz : ∀ i, ∀ k < y, z i ≡ X k i [MOD 1 + (k + 1) * Q !] := fun i k hk =>
      (Nat.chineseRemainderOfFinset (fun k => X k i) (fun k => 1 + (k + 1) * Q !) (range y)
        (fun k _ => by omega) (coprime_moduli hy)).property k (Finset.mem_range.mpr hk)
    obtain ⟨c', hc'⟩ := prodSeq_eq_one_add y Q !
    have hcd : prodSeq y Q ! ∣ 1 + (c' - 1 + 1) * Q ! := by
      rcases Nat.eq_zero_or_pos c' with h0 | h0
      · rw [hc', h0]; simp
      · rw [Nat.sub_add_cancel h0, ← hc']
    have hck : ∀ k < y, c' - 1 ≡ k [MOD 1 + (k + 1) * Q !] := fun k hk =>
      code_modEq ((Nat.coprime_add_mul_right_left 1 Q ! (k + 1)).mpr (Nat.coprime_one_left _))
        ((hmem k hk).trans hcd) dvd_rfl
    refine ⟨c' - 1, z, hcd, fun i => ?_, ?_⟩
    · have hint : ((prodSeq y Q ! : ℕ) : ℤ) ∣ (((z i).descFactorial (u + 1) : ℕ) : ℤ) :=
        prodSeq_dvd_int hy fun k hk =>
          Int.natCast_dvd_natCast.mpr (dvd_descFactorial (hz i k hk) (hXu k hk i))
      exact Int.natCast_dvd_natCast.mp hint
    · refine prodSeq_dvd_int hy fun k hk => ?_
      have h := hcong (1 + (k + 1) * Q !) (c' - 1) k z (X k) (hck k hk) fun i => hz i k hk
      rw [hX0 k hk] at h
      exact Int.modEq_zero_iff_dvd.mp h
  · rintro ⟨c, z, hc, hz, hP⟩ k hk
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (n := 1 + (k + 1) * Q !)
      (by have := Nat.factorial_pos Q; nlinarith)
    have hpD : p ∣ prodSeq y Q ! := hpk.trans (hmem k hk)
    have hQp : Q < p := lt_of_prime_dvd hp hpk
    have hco : Coprime p Q ! :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (not_dvd_of_dvd_one_add hp hpk)
    have hck : c ≡ k [MOD p] := code_modEq hco (hpD.trans hc) hpk
    have hres : ∀ i, ∃ j, j < u + 1 ∧ z i ≡ j [MOD p] := fun i =>
      exists_modEq_of_dvd_descFactorial hp _ (hpD.trans (hz i))
    choose j hju hzj using hres
    refine ⟨fun i => z i % p, fun i => ?_, ?_⟩
    · change z i % p ≤ u
      have : z i % p = j i := by
        rw [hzj i]
        exact Nat.mod_eq_of_lt (by have := hju i; omega)
      have := hju i
      omega
    · have hcg := hcong p k c (fun i => z i % p) z hck.symm fun i => Nat.mod_modEq _ _
      have hdvd : (p : ℤ) ∣ P c z := (Int.natCast_dvd_natCast.mpr hpD).trans hP
      have hdvd' : (p : ℤ) ∣ P k fun i => z i % p :=
        Int.modEq_zero_iff_dvd.mp (hcg.trans (Int.modEq_zero_iff_dvd.mpr hdvd))
      refine Int.eq_zero_of_abs_lt_dvd hdvd' ?_
      rw [← Int.natCast_natAbs]
      have hb := hbound k hk (fun i => z i % p) fun i => by
        have : z i % p = j i := by
          rw [hzj i]
          exact Nat.mod_eq_of_lt (by have := hju i; omega)
        have := hju i
        omega
      exact_mod_cast lt_of_le_of_lt hb hQp

/-! ### The Diophantine form of the code -/

section Assembly

variable {α β : Type}

/-- Where the polynomial of the matrix reads its variables in the assembled
set: the index from the code `c`, the parameters and the unknowns in place. -/
private def gP : Option α ⊕ β → Option (Option (Option α)) ⊕ β
  | Sum.inl none => Sum.inl none
  | Sum.inl (some a) => Sum.inl (some (some (some a)))
  | Sum.inr b => Sum.inr b

/-- Where the bounding polynomial reads its variables: the index from the
bound `y` of the quantifier, every unknown from the bound `u`. -/
private def gQ : Option α ⊕ β → Option (Option (Option α)) ⊕ β
  | Sum.inl none => Sum.inl (some (some none))
  | Sum.inl (some a) => Sum.inl (some (some (some a)))
  | Sum.inr _ => Sum.inl (some none)

/-- The bound `Q`: beyond the polynomial on the box, beyond `u` and `y`. -/
private def boundFn (q : Poly (Option α ⊕ β)) (w : Option (Option (Option α)) ⊕ β → ℕ) : ℕ :=
  (q (w ∘ gQ)).natAbs + w (Sum.inl (some none)) + w (Sum.inl (some (some none))) + 1

/-- The set of codes, over the variables `c`, `u`, `y`, the parameters and
`z`. -/
private def codeSet (p q : Poly (Option α ⊕ β)) : Set (Option (Option (Option α)) ⊕ β → ℕ) :=
  {w | prodMod (w (Sum.inl (some (some none)))) (boundFn q w)! ∣
        1 + (w (Sum.inl none) + 1) * (boundFn q w)! ∧
      (∀ b, prodMod (w (Sum.inl (some (some none)))) (boundFn q w)! ∣
        (w (Sum.inl (some none)) + 1)! *
          (w (Sum.inr b)).choose (w (Sum.inl (some none)) + 1)) ∧
      prodMod (w (Sum.inl (some (some none)))) (boundFn q w)! ∣ (p (w ∘ gP)).natAbs}

private theorem codeSet_dioph [Finite β] (p q : Poly (Option α ⊕ β)) : Dioph (codeSet p q) := by
  have dy : DiophFn fun w : Option (Option (Option α)) ⊕ β → ℕ =>
      w (Sum.inl (some (some none))) := proj_dioph _
  have du : DiophFn fun w : Option (Option (Option α)) ⊕ β → ℕ =>
      w (Sum.inl (some none)) := proj_dioph _
  have dc : DiophFn fun w : Option (Option (Option α)) ⊕ β → ℕ =>
      w (Sum.inl none) := proj_dioph _
  have dQ : DiophFn (boundFn q) := abs_poly_dioph (q.map gQ) D+ du D+ dy D+ D.1
  have dt : DiophFn fun w => (boundFn q w)! := factorial_dioph dQ
  have dD : DiophFn fun w : Option (Option (Option α)) ⊕ β → ℕ =>
      prodMod (w (Sum.inl (some (some none)))) (boundFn q w)! := prodMod_dioph dy dt
  exact (dD D∣ (D.1 D+ (dc D+ D.1) D* dt)) D∧
    (dioph_forall_finite fun b => dD D∣
      (factorial_dioph (du D+ D.1) D* choose_dioph (proj_dioph (Sum.inr b)) (du D+ D.1))) D∧
    (dD D∣ abs_poly_dioph (p.map gP))

end Assembly

/-! ### The theorem -/

/-- **A bounded universal quantifier preserves Diophantine sets**
(Davis–Putnam–Robinson, Matiyasevich), over an arbitrary type of
parameters: the coordinate `none` is the quantified index in `S` and its bound
in the conclusion. -/
theorem forall_lt_dioph_option {α : Type} {S : Set (Option α → ℕ)} (hS : Dioph S) :
    Dioph {v : Option α → ℕ | ∀ k < v none, (k ::ₒ v ∘ some) ∈ S} := by
  obtain ⟨β, _, p, hp⟩ := dioph_finite_dummies hS
  obtain ⟨q, hq⟩ := poly_exists_bound p
  refine Dioph.ext (ex1_dioph (ex1_dioph (ex_dioph (codeSet_dioph p q)))) fun v => ?_
  change (∃ u c, ∃ z : β → ℕ, ((c ::ₒ u ::ₒ v) ⊗ z) ∈ codeSet p q) ↔
    ∀ k < v none, (k ::ₒ v ∘ some) ∈ S
  have hgP : ∀ (u c : ℕ) (z : β → ℕ),
      ((c ::ₒ u ::ₒ v) ⊗ z) ∘ gP = (c ::ₒ v ∘ some) ⊗ z := by
    intro u c z
    funext i
    rcases i with (_ | a) | b <;> rfl
  have hgQ : ∀ (u c : ℕ) (z : β → ℕ),
      ((c ::ₒ u ::ₒ v) ⊗ z) ∘ gQ = (v none ::ₒ v ∘ some) ⊗ fun _ => u := by
    intro u c z
    funext i
    rcases i with (_ | a) | b <;> rfl
  have hB : ∀ (u c : ℕ) (z : β → ℕ), boundFn q ((c ::ₒ u ::ₒ v) ⊗ z) =
      (q ((v none ::ₒ v ∘ some) ⊗ fun _ => u)).natAbs + u + v none + 1 := by
    intro u c z
    unfold boundFn
    rw [hgQ]
    rfl
  have key : ∀ (u c : ℕ) (z : β → ℕ), ((c ::ₒ u ::ₒ v) ⊗ z) ∈ codeSet p q ↔
      prodSeq (v none) ((q ((v none ::ₒ v ∘ some) ⊗ fun _ => u)).natAbs + u + v none + 1)! ∣
          1 + (c + 1) * ((q ((v none ::ₒ v ∘ some) ⊗ fun _ => u)).natAbs + u + v none + 1)! ∧
        (∀ b, prodSeq (v none)
            ((q ((v none ::ₒ v ∘ some) ⊗ fun _ => u)).natAbs + u + v none + 1)! ∣
          (z b).descFactorial (u + 1)) ∧
        ((prodSeq (v none)
            ((q ((v none ::ₒ v ∘ some) ⊗ fun _ => u)).natAbs + u + v none + 1)! : ℕ) : ℤ) ∣
          p ((c ::ₒ v ∘ some) ⊗ z) := by
    intro u c z
    unfold codeSet
    rw [Set.mem_ofPred_eq, hB, hgP, prodMod_eq (Nat.factorial_pos _), Int.ofNat_dvd_left]
    simp only [Nat.descFactorial_eq_factorial_mul_choose]
    rfl
  simp only [key]
  constructor
  · rintro ⟨u, hcode⟩ k hk
    have hcore := (forall_lt_iff_exists_code (fun k x => p ((k ::ₒ v ∘ some) ⊗ x))
      (y := v none) (u := u)
      (Q := (q ((v none ::ₒ v ∘ some) ⊗ fun _ => u)).natAbs + u + v none + 1)
      ?_ ?_ (by omega) (by omega)).mpr hcode k hk
    · obtain ⟨x, -, hx⟩ := hcore
      exact (hp _).mpr ⟨x, hx⟩
    · intro m k k' x x' hkk hxx
      refine poly_modEq p m fun i => ?_
      rcases i with (_ | a) | b
      · exact Int.natCast_modEq_iff.mpr hkk
      · exact Int.ModEq.refl _
      · exact Int.natCast_modEq_iff.mpr (hxx b)
    · intro k hk x hx
      have h1 := hq ((k ::ₒ v ∘ some) ⊗ x) ((v none ::ₒ v ∘ some) ⊗ fun _ => u) fun i => by
        rcases i with (_ | a) | b
        · exact Nat.le_of_lt hk
        · exact le_rfl
        · exact hx b
      have h2 := Int.le_natAbs (a := q ((v none ::ₒ v ∘ some) ⊗ fun _ => u))
      omega
  · intro h
    choose x hx using fun k (hk : k < v none) => (hp _).mp (h k hk)
    classical
    let X : ℕ → β → ℕ := fun k => if hk : k < v none then x k hk else 0
    refine ⟨(range (v none)).sup fun k => Finset.univ.sup (X k), ?_⟩
    refine (forall_lt_iff_exists_code (fun k x => p ((k ::ₒ v ∘ some) ⊗ x))
      ?_ ?_ (by omega) (by omega)).mp fun k hk => ⟨X k, fun i => ?_, ?_⟩
    · intro m k k' x x' hkk hxx
      refine poly_modEq p m fun i => ?_
      rcases i with (_ | a) | b
      · exact Int.natCast_modEq_iff.mpr hkk
      · exact Int.ModEq.refl _
      · exact Int.natCast_modEq_iff.mpr (hxx b)
    · intro k hk x hx
      have h1 := hq ((k ::ₒ v ∘ some) ⊗ x) ((v none ::ₒ v ∘ some) ⊗ fun _ =>
          (range (v none)).sup fun k => Finset.univ.sup (X k)) fun i => by
        rcases i with (_ | a) | b
        · exact Nat.le_of_lt hk
        · exact le_rfl
        · exact hx b
      have h2 := Int.le_natAbs (a := q ((v none ::ₒ v ∘ some) ⊗ fun _ =>
          (range (v none)).sup fun k => Finset.univ.sup (X k)))
      omega
    · exact (Finset.le_sup (f := X k) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun k => Finset.univ.sup (X k)) (Finset.mem_range.mpr hk))
    · simp only [X, hk, ↓reduceDIte]
      exact hx k hk

open Vector3 in
/-- **A bounded universal quantifier preserves Diophantine sets**, in the
vector form the rest of the development uses: the quantified index is the
first coordinate of `S`, and its bound any Diophantine function of the
parameters. -/
theorem forall_lt_dioph {n : ℕ} {S : Set (Vector3 ℕ (n + 1))} (hS : Dioph S)
    {f : Vector3 ℕ n → ℕ} (df : DiophFn f) :
    Dioph {v : Vector3 ℕ n | ∀ k < f v, (k :: v) ∈ S} := by
  have h1 : Dioph {v : Option (Fin2 n) → ℕ | v ∘ (none :: some) ∈ S} :=
    reindex_dioph _ (none :: some) hS
  have h2 := reindex_dioph (Fin2 (n + 1)) (fz ::ₒ fs) (forall_lt_dioph_option h1)
  refine Dioph.ext (diophFn_vec_comp1 h2 df) fun v => ?_
  change (∀ k < f v, (k ::ₒ ((f v :: v) ∘ (fz ::ₒ fs)) ∘ some) ∘ (none :: some) ∈ S) ↔
    ∀ k < f v, (k :: v) ∈ S
  have e : ∀ k : ℕ, (k ::ₒ ((f v :: v) ∘ (fz ::ₒ fs)) ∘ some) ∘ (none :: some) = k :: v := by
    intro k
    funext i
    rcases i with _ | i <;> rfl
  simp only [e]
  exact Iff.rfl

end DescriptiveComplexity
