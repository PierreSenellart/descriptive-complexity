/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Pit.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The values of an arithmetic circuit modulo a number

The randomized test for ACIT evaluates the circuit at a point `x` with natural
coordinates, modulo a number `m ≥ 1`. The residue of a gate at a stage
(`DescriptiveComplexity.Pit.resAt`) is computed from the residues of its
arguments at the previous stage, a difference `a - b` being computed as
`a + (m - b)` so that it stays a natural number. On a well-formed circuit, it is
the value of the gate at the point, modulo `m`
(`DescriptiveComplexity.Pit.resAt_eq`).

The rows of the sweep computing it go one step further
(`DescriptiveComplexity.Pit.hornerRes`): a product, and the residue of an
input, are computed one binary digit at a time, from the most significant one,
by Horner's scheme. A row is indexed by a stage, a gate and the rank `r` of a
digit, and holds what the residue is once the digits of rank `r` and above
have been read; at `r = 0`, this is the residue
(`DescriptiveComplexity.Pit.hornerRes_zero`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure MvPolynomial

namespace Pit

variable {A : Type} [Language.arithCircuit.Structure A] (x : A → ℕ) (m : ℕ)

open Classical in
/-- The left argument of a gate, if any. -/
noncomputable def larg (g : A) : A :=
  if h : ∃ l, RelMap acLeft ![g, l] then h.choose else g

open Classical in
/-- The right argument of a gate, if any. -/
noncomputable def rarg (g : A) : A :=
  if h : ∃ r, RelMap acRight ![g, r] then h.choose else g

/-- An input gate. -/
def IsLeaf (g : A) : Prop :=
  RelMap acIsVar ![g] ∨ RelMap acIsOne ![g]

/-- A gate with both arguments. -/
def HasArgs (g : A) : Prop :=
  (∃ l, RelMap acLeft ![g, l]) ∧ ∃ r, RelMap acRight ![g, r]

open Classical in
/-- The number an input stands for: its coordinate of the point for a
variable, `1` for the constant. -/
noncomputable def leafNum (g : A) : ℕ :=
  if RelMap acIsVar ![g] then x g else if RelMap acIsOne ![g] then 1 else 0

open Classical in
/-- **The residue of a gate at a stage.** -/
noncomputable def resAt : ℕ → A → ℕ
  | 0, g => if IsLeaf g then leafNum x g % m else 0
  | k + 1, g =>
    if IsLeaf g then leafNum x g % m
    else if ¬HasArgs g then 0
    else if RelMap acIsAdd ![g] then (resAt k (larg g) + resAt k (rarg g)) % m
    else if RelMap acIsSub ![g] then (resAt k (larg g) + (m - resAt k (rarg g))) % m
    else if RelMap acIsMul ![g] then (resAt k (larg g) * resAt k (rarg g)) % m
    else 0

variable {x m}

theorem resAt_lt (hm : 0 < m) : ∀ (k : ℕ) (g : A), resAt x m k g < m := by
  intro k g
  cases k with
  | zero =>
    simp only [resAt]
    split_ifs
    · exact Nat.mod_lt _ hm
    · exact hm
  | succ k =>
    simp only [resAt]
    split_ifs <;> first | exact Nat.mod_lt _ hm | exact hm

private theorem larg_eq {g l : A} (hwf : WellFormed A) (h : RelMap acLeft ![g, l]) :
    larg g = l := by
  classical
  have hex : ∃ l, RelMap acLeft ![g, l] := ⟨l, h⟩
  simp only [larg, hex, ↓reduceDIte]
  exact hwf.2.2.2.2.2.1 g _ _ hex.choose_spec h

private theorem rarg_eq {g r : A} (hwf : WellFormed A) (h : RelMap acRight ![g, r]) :
    rarg g = r := by
  classical
  have hex : ∃ r, RelMap acRight ![g, r] := ⟨r, h⟩
  simp only [rarg, hex, ↓reduceDIte]
  exact hwf.2.2.2.2.2.2 g _ _ hex.choose_spec h

/-- The residue of an input. -/
private theorem leaf_eq (hwf : WellFormed A) {g : A} {P : MvPolynomial A ℤ}
    (h : ValAt 0 g P) :
    IsLeaf g ∧ ((leafNum x g % m : ℕ) : ℤ) = eval (fun g => (x g : ℤ)) P % m := by
  classical
  rw [valAt_zero_iff] at h
  rcases h with ⟨hv, rfl⟩ | ⟨ho, rfl⟩
  · refine ⟨Or.inl hv, ?_⟩
    simp only [leafNum, hv, ↓reduceIte, eval_X]
    push_cast
    rfl
  · refine ⟨Or.inr ho, ?_⟩
    have hnv : ¬RelMap acIsVar ![g] := fun hv => hwf.1 g ⟨hv, ho⟩
    simp only [leafNum, hnv, ho, ↓reduceIte, map_one]
    push_cast
    rfl

/-- **On a well-formed circuit, the residue is that of the value.** -/
theorem resAt_eq (hwf : WellFormed A) (hm : 0 < m) :
    ∀ (k : ℕ) (g : A) (P : MvPolynomial A ℤ), ValAt k g P →
      (resAt x m k g : ℤ) = eval (fun g => (x g : ℤ)) P % m := by
  classical
  intro k
  induction k with
  | zero =>
    intro g P h
    obtain ⟨hl, he⟩ := leaf_eq hwf h
    simp only [resAt, hl, ↓reduceIte]
    exact he
  | succ k ih =>
    intro g P h
    rw [valAt_succ_iff] at h
    rcases h with h | ⟨l, r, Pl, Pr, hl, hr, hPl, hPr, hop⟩
    · obtain ⟨hlf, he⟩ := leaf_eq hwf h
      simp only [resAt, hlf, ↓reduceIte]
      exact he
    · have hnl : ¬IsLeaf g := fun hlf => hwf.2.1 g hlf (by
        rcases hop with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
      have el := ih l Pl hPl
      have er := ih r Pr hPr
      have hlt := resAt_lt (x := x) hm k r
      have hargs : HasArgs g := ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
      simp only [resAt, hnl, hargs, not_true_eq_false, ↓reduceIte, larg_eq hwf hl,
        rarg_eq hwf hr]
      rcases hop with ⟨ha, rfl⟩ | ⟨hs, rfl⟩ | ⟨hmul, rfl⟩
      · simp only [ha, ↓reduceIte, map_add]
        push_cast
        rw [el, er, ← Int.add_emod]
      · have hna : ¬RelMap acIsAdd ![g] := fun ha => hwf.2.2.1 g ⟨ha, hs⟩
        simp only [hna, hs, ↓reduceIte, map_sub]
        push_cast
        rw [Nat.cast_sub hlt.le, el, er]
        have : eval (fun g => (x g : ℤ)) Pl % m + (m - eval (fun g => (x g : ℤ)) Pr % m) =
            (eval (fun g => (x g : ℤ)) Pl - eval (fun g => (x g : ℤ)) Pr) +
              m * (1 + eval (fun g => (x g : ℤ)) Pr / m - eval (fun g => (x g : ℤ)) Pl / m) := by
          have h1 := Int.emod_add_mul_ediv (eval (fun g => (x g : ℤ)) Pl) m
          have h2 := Int.emod_add_mul_ediv (eval (fun g => (x g : ℤ)) Pr) m
          linear_combination h1 - h2
        rw [this, Int.add_mul_emod_self_left]
      · have hna : ¬RelMap acIsAdd ![g] := fun ha => hwf.2.2.2.1 g ⟨ha, hmul⟩
        have hns : ¬RelMap acIsSub ![g] := fun hs => hwf.2.2.2.2.1 g ⟨hs, hmul⟩
        simp only [hna, hns, hmul, ↓reduceIte, map_mul]
        push_cast
        rw [el, er, ← Int.mul_emod]

/-- **A residue is zero exactly when the modulus divides the value.** -/
theorem resAt_eq_zero_iff (hwf : WellFormed A) (hm : 0 < m) {k : ℕ} {g : A}
    {P : MvPolynomial A ℤ} (h : ValAt k g P) :
    resAt x m k g = 0 ↔ (m : ℤ) ∣ eval (fun g => (x g : ℤ)) P := by
  rw [Int.dvd_iff_emod_eq_zero, ← resAt_eq hwf hm k g P h]
  exact_mod_cast Iff.rfl

variable (x m)

open Classical in
/-- **The rows of the sweep**: at stage `k`, gate `g` and digit rank `r`, what
the residue is once the digits of rank `r` and above have been read. -/
noncomputable def hornerRes (k : ℕ) (g : A) (r : ℕ) : ℕ :=
  if IsLeaf g then leafNum x g / 2 ^ r % m
  else
    match k with
    | 0 => 0
    | k + 1 =>
      if HasArgs g ∧ RelMap acIsMul ![g] ∧ ¬RelMap acIsAdd ![g] ∧ ¬RelMap acIsSub ![g] then
        resAt x m k (larg g) / 2 ^ r * resAt x m k (rarg g) % m
      else resAt x m (k + 1) g

/-- At the least digit, a row holds the residue. -/
theorem hornerRes_zero (k : ℕ) (g : A) : hornerRes x m k g 0 = resAt x m k g := by
  classical
  unfold hornerRes
  by_cases hl : IsLeaf g
  · simp only [hl, ↓reduceIte, pow_zero, Nat.div_one]
    cases k <;> simp only [resAt, hl, ↓reduceIte]
  · simp only [hl, ↓reduceIte]
    cases k with
    | zero => simp only [resAt, hl, ↓reduceIte]
    | succ k =>
      dsimp only
      split_ifs with hmul
      · obtain ⟨hargs, hmul, hna, hns⟩ := hmul
        simp only [pow_zero, Nat.div_one, resAt, hl, hargs, not_true_eq_false, hna, hns, hmul,
          ↓reduceIte]
      · rfl

end Pit

end DescriptiveComplexity
