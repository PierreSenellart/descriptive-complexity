/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.PIT.Accept
public import DescriptiveComplexity.Randomized.PIT.Core
import Mathlib.Tactic.Ring

/-!
# Counting the rejecting choices

The random relations of `DescriptiveComplexity.Pit.pitB` are numbers: a
coordinate below `2 ^ n⁵` per gate and a modulus less one below `2 ^ n⁵` per
`8`-tuple, and they determine the relations (`DescriptiveComplexity.Pit.enc`,
injective). On a circuit that does not compute zero, an assignment the
verifier rejects is one where the value of an output is divisible by every
modulus, and these are at most half of all
(`DescriptiveComplexity.Pit.two_mul_card_reject_le_assign`), by
`DescriptiveComplexity.Pit.two_mul_card_reject_le_fin` with `n⁵` bits for the
point and the moduli and `n⁸` moduli
(`DescriptiveComplexity.Pit.three_mul_two_pow_le`). On a circuit that computes
zero the verifier accepts nothing (`DescriptiveComplexity.Pit.not_accepts`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits MvPolynomial

open scoped Nat.Prime

namespace Pit

/-! ### The parameters -/

private theorem key_ineq {n : ℕ} (hn : 2 ≤ n) :
    2 * n ^ 5 * (n ^ 5 * 2 ^ (n - 1)) + 2 * n ^ 5 + 2 ≤ 2 ^ (n ^ 5) := by
  have hn1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h5 : n ^ 5 ≤ 2 ^ (n * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hn1 5
  have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ']
    congr 1
    omega
  have hA : 2 * n ^ 5 * (n ^ 5 * 2 ^ (n - 1)) ≤ 2 ^ (11 * n) := by
    calc 2 * n ^ 5 * (n ^ 5 * 2 ^ (n - 1)) = n ^ 5 * n ^ 5 * (2 * 2 ^ (n - 1)) := by ring
      _ = n ^ 5 * n ^ 5 * 2 ^ n := by rw [h2n]
      _ ≤ 2 ^ (n * 5) * 2 ^ (n * 5) * 2 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
      _ = 2 ^ (11 * n) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hB : 2 * n ^ 5 + 2 ≤ 2 * n ^ 5 * (n ^ 5 * 2 ^ (n - 1)) := by
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    have h2 : 2 ≤ n ^ 5 := le_trans hn (Nat.le_self_pow (by norm_num) n)
    have h3 : 2 ≤ n ^ 5 * 2 ^ (n - 1) := le_trans h2 (Nat.le_mul_of_pos_right _ h1)
    calc 2 * n ^ 5 + 2 ≤ 2 * n ^ 5 * 2 := by omega
      _ ≤ 2 * n ^ 5 * (n ^ 5 * 2 ^ (n - 1)) := Nat.mul_le_mul_left _ h3
  have hD : 11 * n + 1 ≤ n ^ 5 := by
    have h16 : 16 ≤ n ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    calc 11 * n + 1 ≤ 16 * n := by omega
      _ ≤ n ^ 4 * n := Nat.mul_le_mul_right _ h16
      _ = n ^ 5 := by ring
  calc 2 * n ^ 5 * (n ^ 5 * 2 ^ (n - 1)) + 2 * n ^ 5 + 2
      ≤ 2 ^ (11 * n) + 2 ^ (11 * n) := by omega
    _ = 2 ^ (11 * n + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (n ^ 5) := Nat.pow_le_pow_right (by norm_num) hD

/-- **Enough moduli**: `n⁸` moduli below `2 ^ n⁵` against values below
`2 ^ (n⁵ · 2 ^ (n - 1))`. -/
theorem three_mul_two_pow_le {n : ℕ} (hn : 2 ≤ n) :
    3 * 2 ^ (n ^ 5) ≤ n ^ 8 * (π (2 ^ (n ^ 5)) - n ^ 5 * 2 ^ (n - 1)) := by
  have hL := key_ineq hn
  have H1 := two_pow_le_primeCounting (n ^ 5)
  have h6 : 6 * n ^ 5 ≤ n ^ 8 := by
    have h8 : 8 ≤ n ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    calc 6 * n ^ 5 ≤ n ^ 3 * n ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ 8 := by ring
  have hc : 0 < n ^ 5 := by positivity
  generalize π (2 ^ (n ^ 5)) = q at *
  generalize 2 ^ (n ^ 5) = P at *
  generalize n ^ 5 * 2 ^ (n - 1) = K at *
  generalize n ^ 8 = r at *
  generalize n ^ 5 = c at *
  have hqK : K < q := by
    have : c * K < c * q := by
      have : 2 * c * K = 2 * (c * K) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hqK.le
  rw [Nat.add_sub_cancel_left]
  have h1 : c * (K + t) = c * K + c * t := by ring
  have h2 : 2 * c * K = 2 * (c * K) := by ring
  have h3 : 6 * c * t ≤ r * t := Nat.mul_le_mul_right t h6
  have h4 : 6 * c * t = 6 * (c * t) := by ring
  rw [h1] at H1
  rw [h2] at hL
  rw [h4] at h3
  omega

/-! ### The random relations as numbers -/

section Enc

variable {A : Type} [Language.arithCircuit.Structure A] [LinearOrder A] [Finite A]

/-- The numbers below `2 ^ n⁵`. -/
abbrev Num (A : Type) [Finite A] [LinearOrder A] : Type :=
  Fin (2 ^ Nat.card (Lex (Fin 5 → A)))

/-- **The random relations as numbers**: the point and the moduli less
one. -/
noncomputable def enc (ρ : pitB.Assignment A) : (A → Num A) × ((Fin 8 → A) → Num A) :=
  letI := pitB.structure ρ
  (fun g => ⟨xOf g, xOf_lt g⟩, fun w => ⟨uOf w, uOf_lt w⟩)

omit [Language.arithCircuit.Structure A] in
theorem enc_injective : Function.Injective (enc (A := A)) := by
  intro ρ ρ' h
  funext b
  cases b with
  | true =>
    refine funext fun (t : Fin 6 → A) => ?_
    have h1 := congrArg Fin.val (congrFun (congrArg Prod.fst h) (t 0))
    have h2 := (bitsEquiv (P := Lex (Fin 5 → A))).symm.injective (Fin.ext h1)
    have key := congrFun h2 (toLex (Fin.tail t))
    change ρ true (Fin.cons (t 0) (Fin.tail t) : Fin 6 → A) =
      ρ' true (Fin.cons (t 0) (Fin.tail t) : Fin 6 → A) at key
    rwa [Fin.cons_self_tail] at key
  | false =>
    refine funext fun (t : Fin 13 → A) => ?_
    have h1 := congrArg Fin.val
      (congrFun (congrArg Prod.snd h) (fun k : Fin 8 => t (Fin.castAdd 5 k)))
    have h2 := (bitsEquiv (P := Lex (Fin 5 → A))).symm.injective (Fin.ext h1)
    have key := congrFun h2 (toLex fun k : Fin 5 => t (Fin.natAdd 8 k))
    change ρ false (Fin.append (fun k : Fin 8 => t (Fin.castAdd 5 k))
        (fun k : Fin 5 => t (Fin.natAdd 8 k)) : Fin 13 → A) =
      ρ' false (Fin.append (fun k : Fin 8 => t (Fin.castAdd 5 k))
        (fun k : Fin 5 => t (Fin.natAdd 8 k)) : Fin 13 → A) at key
    rwa [Fin.append_castAdd_natAdd] at key

omit [Language.arithCircuit.Structure A] [LinearOrder A] in
/-- The number of assignments of the random relations. -/
theorem card_pitB_assignment :
    Nat.card (pitB.Assignment A) = 2 ^ (Nat.card A ^ 6) * 2 ^ (Nat.card A ^ 13) := by
  have h : ∀ k : ℕ, Nat.card ((Fin k → A) → Prop) = 2 ^ (Nat.card A ^ k) := by
    intro k
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Prop),
      Fintype.card_prop]
  change Nat.card (∀ b : Bool, (Fin (cond b 6 13) → A) → Prop) = _
  rw [Nat.card_pi, Fintype.prod_bool]
  exact congrArg₂ (· * ·) (h 6) (h 13)

end Enc

/-! ### What the verifier accepts, by circuit -/

section Accepts

variable {A : Type} [Language.arithCircuit.Structure A] [pitB.lang.Structure A] [LinearOrder A]
  [Finite A]

/-- **On a circuit computing zero, the verifier accepts nothing.** -/
theorem not_accepts (h : ComputesZero A) : ¬Accepts A := by
  rintro ⟨hwf, h1, h2⟩
  rcases h with h | h
  · exact h hwf
  by_cases hn : 1 < Nat.card A
  · obtain ⟨g, hout, ⟨P, hP⟩, w, hw⟩ := h1 hn
    apply hw
    rw [resAt_eq_zero_iff hwf (Nat.succ_pos _) hP, h g hout _ P hP, map_zero]
    exact dvd_zero _
  · obtain ⟨g, hout, hl⟩ := h2 hn
    rcases hl with hl | hl
    · exact X_ne_zero (R := ℤ) g (h g hout 0 _ (valAt_zero_iff.mpr (Or.inl ⟨hl, rfl⟩)))
    · exact one_ne_zero (h g hout 0 _ (valAt_zero_iff.mpr (Or.inr ⟨hl, rfl⟩)))

omit [pitB.lang.Structure A] [LinearOrder A] [Finite A] in
/-- On one gate, a gate with a value is an input. -/
theorem isLeaf_of_valAt (hA : ∀ a b : A, a = b) :
    ∀ (d : ℕ) (g : A) (P : MvPolynomial A ℤ), ValAt d g P → IsLeaf g := by
  intro d
  induction d with
  | zero =>
    intro g P hP
    rcases valAt_zero_iff.mp hP with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  | succ d ih =>
    intro g P hP
    rcases valAt_succ_iff.mp hP with h | ⟨l, _, Pl, _, _, _, hl, _⟩
    · rcases valAt_zero_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    · rw [hA g l]
      exact ih l Pl hl

/-- **On one gate, the verifier accepts a circuit that does not compute
zero**, whatever the random choices. -/
theorem accepts_of_card_le_one (h : ¬ComputesZero A) (hn : ¬1 < Nat.card A) : Accepts A := by
  rw [ComputesZero, not_or, not_not, not_forall] at h
  obtain ⟨hwf, g, hg⟩ := h
  rw [Classical.not_imp] at hg
  obtain ⟨hout, hg⟩ := hg
  simp only [not_forall] at hg
  obtain ⟨d, P, hP, -⟩ := hg
  have hA : ∀ a b : A, a = b := fun a b =>
    Finite.card_le_one_iff_subsingleton.mp (not_lt.mp hn) |>.elim a b
  exact ⟨hwf, fun h => absurd h hn, fun _ => ⟨g, hout, isLeaf_of_valAt hA d g P hP⟩⟩

/-- **On two gates or more, a rejected choice makes the value of an output
divisible by every modulus.** -/
theorem dvd_of_not_accepts (hwf : WellFormed A) (hn : 1 < Nat.card A) {g : A}
    (hout : RelMap acOut ![g]) {P : MvPolynomial A ℤ} (hP : ValAt (Nat.card A - 1) g P)
    (hrej : ¬Accepts A) (w : Fin 8 → A) :
    ((uOf w + 1 : ℕ) : ℤ) ∣ eval (fun g => (xOf g : ℤ)) P := by
  rw [← resAt_eq_zero_iff hwf (Nat.succ_pos _) hP]
  by_contra hw
  refine hrej ⟨hwf, fun _ => ⟨g, hout, ⟨P, hP⟩, w, hw⟩, fun h => absurd hn h⟩

end Accepts

/-! ### The rejecting choices -/

section Reject

variable {A : Type} [Language.arithCircuit.Structure A] [LinearOrder A] [Finite A]

/-- **At most half of the random choices are rejected**, on a circuit of two
gates or more that does not compute zero. -/
theorem two_mul_card_reject_le_assign (h : ¬ComputesZero A) (hn : 1 < Nat.card A) :
    2 * Nat.card {ρ : pitB.Assignment A // ¬@Accepts A _ (pitB.structure ρ) _ _} ≤
      Nat.card (pitB.Assignment A) := by
  classical
  let := Fintype.ofFinite A
  rw [ComputesZero, not_or, not_not, not_forall] at h
  obtain ⟨hwf, g, hg⟩ := h
  rw [Classical.not_imp] at hg
  obtain ⟨hout, hg⟩ := hg
  simp only [not_forall] at hg
  obtain ⟨d, P₀, hP₀, hne⟩ := hg
  set n := Nat.card A with hndef
  obtain ⟨P, hP⟩ := hasVal_pred_card ⟨P₀, hP₀⟩
  have hPP : P = P₀ :=
    valAt_unique hwf (max d (n - 1)) g P P₀ (valAt_mono (le_max_right _ _) hP)
      (valAt_mono (le_max_left _ _) hP₀)
  rw [← hPP] at hne
  have hn2 : 2 ≤ n := hn
  have hc5 : Nat.card (Lex (Fin 5 → A)) = n ^ 5 := card_lex_fin 5
  have hcA : Fintype.card A = n := (Nat.card_eq_fintype_card).symm
  have hc8 : Fintype.card (Fin 8 → A) = n ^ 8 := by
    rw [Fintype.card_fun, Fintype.card_fin, hcA]
  -- the test of the core counting lemma
  have hdeg : 4 * P.totalDegree ≤ 2 ^ Nat.card (Lex (Fin 5 → A)) := by
    have hd := totalDegree_le_of_valAt (n - 1) g P hP
    have hle : n + 1 ≤ n ^ 5 := by
      have : 2 * n ≤ n ^ 5 := by
        calc 2 * n ≤ n ^ 4 * n := Nat.mul_le_mul_right _
              (le_trans (by norm_num) (Nat.pow_le_pow_left hn2 4))
          _ = n ^ 5 := by ring
      omega
    calc 4 * P.totalDegree ≤ 4 * 2 ^ (n - 1) := Nat.mul_le_mul_left 4 hd
      _ = 2 ^ (n + 1) := by
        rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
        ring
      _ ≤ 2 ^ Nat.card (Lex (Fin 5 → A)) := by
        rw [hc5]
        exact Nat.pow_le_pow_right (by norm_num) hle
  have hval : ∀ x : A → ℤ, (∀ g, 0 ≤ x g ∧ x g < 2 ^ Nat.card (Lex (Fin 5 → A))) →
      (eval x P).natAbs < 2 ^ (Nat.card (Lex (Fin 5 → A)) * 2 ^ (n - 1)) := by
    intro x hx
    refine natAbs_eval_lt_of_valAt ?_ hx (n - 1) g P hP
    rw [hc5]
    exact Nat.one_le_pow _ _ (by omega)
  have hr : 3 * 2 ^ Nat.card (Lex (Fin 5 → A)) ≤ Fintype.card (Fin 8 → A) *
      (π (2 ^ Nat.card (Lex (Fin 5 → A))) - Nat.card (Lex (Fin 5 → A)) * 2 ^ (n - 1)) := by
    rw [hc5, hc8]
    exact three_mul_two_pow_le hn2
  have core := two_mul_card_reject_le_fin (σ := A) (ι := Fin 8 → A) hne hdeg hval hr
  -- the rejected choices inject into the outcomes the test rejects
  let f : {ρ : pitB.Assignment A // ¬@Accepts A _ (pitB.structure ρ) _ _} →
      {p : (A → Num A) × ((Fin 8 → A) → Num A) //
        eval (fun g => ((p.1 g : ℕ) : ℤ)) P = 0 ∨
          ∀ i, (((p.2 i : ℕ) + 1 : ℕ) : ℤ) ∣ eval (fun g => ((p.1 g : ℕ) : ℤ)) P} :=
    fun ρ => ⟨enc ρ.val, Or.inr fun w => by
      let := pitB.structure ρ.val
      exact dvd_of_not_accepts hwf hn hout hP ρ.property w⟩
  have hf : Function.Injective f := fun ρ ρ' h =>
    Subtype.ext (enc_injective (congrArg Subtype.val h))
  have hle := Nat.card_le_card_of_injective f hf
  conv_rhs at hle => rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_pitB_assignment]
  calc 2 * Nat.card {ρ : pitB.Assignment A // ¬@Accepts A _ (pitB.structure ρ) _ _}
      ≤ 2 * Finset.card _ := Nat.mul_le_mul_left 2 hle
    _ ≤ _ := core
    _ = 2 ^ (n ^ 6) * 2 ^ (n ^ 13) := by
      rw [hc5, hcA, hc8, ← pow_mul, ← pow_mul]
      ring

end Reject

end Pit

end DescriptiveComplexity
