/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Randomized.PIT.Residue
public import DescriptiveComplexity.Counting.Digits.Div
public import DescriptiveComplexity.Counting.Digits.ProdSem
import all DescriptiveComplexity.Counting.Digits.Formulas
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.ProdSem
import all DescriptiveComplexity.OrderWalk

/-!
# The rows of the evaluation sweep, on sets of positions

The sweep evaluating an arithmetic circuit modulo `m` has a row for each
stage `d`, gate `g` and digit position `j`, in the order of
`DescriptiveComplexity.Digits.prodIx`: the pairs `(d, g)` increasing, and for
each pair the positions decreasing. The row holds the digits of
`DescriptiveComplexity.Pit.hornerRes` at the rank of `d`, `g` and the rank of
`j` (`DescriptiveComplexity.Pit.rowVal`).

`DescriptiveComplexity.Pit.rowPhi` is the condition defining a row from the
rows before it, written with the operations on sets of positions the formulas
realize: the residue of an input by a step of the long division, a sum or a
difference by an addition modulo `m` (`DescriptiveComplexity.Pit.AddModSet`),
a product by Horner's scheme. On a well-formed circuit, the row it defines from
correct rows is the correct one (`DescriptiveComplexity.Pit.rowPhi_eq`).
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

namespace Pit

/-! ### Addition modulo a number -/

section AddMod

variable {A : Type} [LinearOrder A] {ℓ : ℕ}

/-- The sum of two sets of positions, minus the third if it can be
subtracted. -/
def AddModSet (X Y M : (Fin ℓ → A) → Prop) (p : Fin ℓ → A) : Prop :=
  SubSet (AddSet X Y) M p ∨ (LtSet (AddSet X Y) M ∧ AddSet X Y p)

variable [Finite A]

/-- **Addition modulo `m`**, for numbers below `m`, the second possibly equal
to it. -/
theorem addModSet_tupBits {a b m : ℕ} (ha : a < m) (hb : b ≤ m)
    (hm : 2 * m ≤ 2 ^ Nat.card (Lex (Fin ℓ → A))) :
    AddModSet (tupBits a : (Fin ℓ → A) → Prop) (tupBits b) (tupBits m) =
      tupBits ((a + b) % m) := by
  funext p
  refine propext ?_
  rw [AddModSet, addSet_tupBits, ltSet_tupBits (by omega) (by omega),
    subSet_tupBits (by omega) (by omega)]
  by_cases hlt : a + b < m
  · rw [Nat.mod_eq_of_lt hlt, Nat.sub_eq_zero_of_le hlt.le]
    exact ⟨fun h => h.elim (fun h' => absurd h' (bitsOf_zero _)) fun h' => h'.2,
      fun h => Or.inr ⟨hlt, h⟩⟩
  · rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun h => h.elim id fun h' => absurd h'.1 hlt, Or.inl⟩

end AddMod

/-! ### The rows -/

section Rows

variable {A : Type} [Language.arithCircuit.Structure A] [LinearOrder A]

/-- The stage and gate of an index. -/
abbrev stg (i : Fin (2 + 6) → A) : A := ut i 0

/-- The gate of an index. -/
abbrev gat (i : Fin (2 + 6) → A) : A := ut i 1

variable (x : A → ℕ) (m : ℕ)

/-- **The value of a row.** -/
noncomputable def rowVal (i : Fin (2 + 6) → A) : ℕ :=
  hornerRes x m (orank (stg i)) (gat i) (orank (toLex (jt i)))

/-- The row above the index: that of the position just above, for the same
stage and gate. -/
def aboveR (i : Fin (2 + 6) → A) (R : (Fin (2 + 6) → A) → (Fin 6 → A) → Prop) :
    (Fin 6 → A) → Prop :=
  fun p' => ∃ j' : Fin 6 → A, toLex (jt i) ⋖ toLex j' ∧ R (Fin.append (ut i) j') p'

/-- The last row of a stage and gate: that of the least position. -/
def finR (R : (Fin (2 + 6) → A) → (Fin 6 → A) → Prop) (d₀ g₀ : A) : (Fin 6 → A) → Prop :=
  fun p' => ∃ j₀ : Fin 6 → A, (∀ c : Lex (Fin 6 → A), toLex j₀ ≤ c) ∧
    R (Fin.append ![d₀, g₀] j₀) p'

/-- The digit of the number an input stands for, at a position. -/
def leafBit (g : A) (j : Fin 6 → A) : Prop :=
  (RelMap acIsVar ![g] ∧ tupBits (x g) j) ∨
    (RelMap acIsOne ![g] ∧ ∀ c : Lex (Fin 6 → A), toLex j ≤ c)

/-- The row of an operation gate, from the last rows `Rl`, `Rr` of its
arguments at the previous stage, and the row above. -/
def opSet (g : A) (j : Fin 6 → A) (Rl Rr above M : (Fin 6 → A) → Prop) :
    (Fin 6 → A) → Prop :=
  fun p => (RelMap acIsAdd ![g] ∧ AddModSet Rl Rr M p) ∨
    (¬RelMap acIsAdd ![g] ∧ RelMap acIsSub ![g] ∧ AddModSet Rl (SubSet M Rr) M p) ∨
    (¬RelMap acIsAdd ![g] ∧ ¬RelMap acIsSub ![g] ∧ RelMap acIsMul ![g] ∧
      AddModSet (StepSet above False M) (fun p' => Rl j ∧ Rr p') M p)

/-- **The condition defining a row** from the rows before it. -/
def rowPhi (i : Fin (2 + 6) → A) (R : (Fin (2 + 6) → A) → (Fin 6 → A) → Prop)
    (p : Fin 6 → A) : Prop :=
  (IsLeaf (gat i) ∧ StepSet (aboveR i R) (leafBit x (gat i) (jt i)) (tupBits m) p) ∨
    (¬IsLeaf (gat i) ∧ ∃ d₀ l r : A, d₀ ⋖ stg i ∧ RelMap acLeft ![gat i, l] ∧
      RelMap acRight ![gat i, r] ∧
      opSet (gat i) (jt i) (finR R d₀ l) (finR R d₀ r) (aboveR i R) (tupBits m) p)

variable [Finite A] [Nonempty A]

variable {x m}

omit [Language.arithCircuit.Structure A] in
/-- The row above, when the rows above are those of a sequence of values that
vanishes beyond the greatest position. -/
private theorem aboveR_eq (i : Fin (2 + 6) → A) (R : (Fin (2 + 6) → A) → (Fin 6 → A) → Prop)
    (V : ℕ → ℕ) (hV : V (Nat.card (Lex (Fin 6 → A))) = 0)
    (hR : ∀ j' : Fin 6 → A, toLex (jt i) ⋖ toLex j' →
      R (Fin.append (ut i) j') = tupBits (V (orank (toLex j')))) :
    aboveR i R = tupBits (V (orank (toLex (jt i)) + 1)) := by
  funext p'
  refine propext ?_
  by_cases ht : ∀ a : Lex (Fin 6 → A), a ≤ toLex (jt i)
  · have hr1 : orank (toLex (jt i)) + 1 = Nat.card (Lex (Fin 6 → A)) := by
      have := orank_isTop ht
      have : 0 < Nat.card (Lex (Fin 6 → A)) := Nat.card_pos
      omega
    rw [hr1, hV]
    exact iff_of_false (fun ⟨j', hj', _⟩ => absurd hj'.lt (not_lt.mpr (ht _))) (bitsOf_zero _)
  · obtain ⟨j', hlt, hnb⟩ := exists_gt_of_not_max ht
    have hj' : toLex (jt i) ⋖ toLex (ofLex j') := ⟨hlt, fun a h1 h2 => hnb a ⟨h1, h2⟩⟩
    constructor
    · rintro ⟨j'', hj'', hp⟩
      rwa [hR j'' hj'', orank_covBy hj''] at hp
    · intro h
      refine ⟨ofLex j', hj', ?_⟩
      rw [hR _ hj', orank_covBy hj']
      exact h

/-- The last row of an argument at the previous stage. -/
private theorem finR_eq (i : Fin (2 + 6) → A) (R : (Fin (2 + 6) → A) → (Fin 6 → A) → Prop)
    (hR : ∀ i₀, prodIx i₀ < prodIx i → R i₀ = tupBits (rowVal x m i₀)) {d₀ : A}
    (hd : d₀ ⋖ stg i) (g₀ : A) :
    finR R d₀ g₀ = tupBits (resAt x m (orank d₀) g₀) := by
  have hrow : ∀ j₀ : Fin 6 → A, (∀ c : Lex (Fin 6 → A), toLex j₀ ≤ c) →
      R (Fin.append ![d₀, g₀] j₀) = tupBits (resAt x m (orank d₀) g₀) := by
    intro j₀ hj₀
    have hlt : prodIx (Fin.append ![d₀, g₀] j₀) < prodIx i := by
      refine (prodIx_lt _ i).mpr (Or.inl ?_)
      rw [ut_append]
      exact ⟨0, fun k hk => absurd hk (Fin.not_lt_zero k), by simpa using hd.lt⟩
    rw [hR _ hlt, rowVal]
    simp only [stg, gat, ut_append, jt_append]
    rw [orank_eq_zero hj₀]
    exact congrArg tupBits (hornerRes_zero x m _ _)
  funext p'
  refine propext ⟨fun ⟨j₀, hj₀, hp⟩ => by rwa [hrow j₀ hj₀] at hp, fun h => ?_⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min (id : Lex (Fin 6 → A) → Lex (Fin 6 → A))
  exact ⟨ofLex j₀, hj₀, by rw [hrow (ofLex j₀) hj₀]; exact h⟩


omit [LinearOrder A] [Finite A] [Nonempty A] in
private theorem larg_eq' {g l : A} (hwf : WellFormed A) (h : RelMap acLeft ![g, l]) :
    larg g = l := by
  classical
  have hex : ∃ l, RelMap acLeft ![g, l] := ⟨l, h⟩
  simp only [larg, hex, ↓reduceDIte]
  exact hwf.2.2.2.2.2.1 g _ _ hex.choose_spec h

omit [LinearOrder A] [Finite A] [Nonempty A] in
private theorem rarg_eq' {g r : A} (hwf : WellFormed A) (h : RelMap acRight ![g, r]) :
    rarg g = r := by
  classical
  have hex : ∃ r, RelMap acRight ![g, r] := ⟨r, h⟩
  simp only [rarg, hex, ↓reduceDIte]
  exact hwf.2.2.2.2.2.2 g _ _ hex.choose_spec h

/-- A doubling reduced once modulo `m`, then a number added. -/
private theorem reduce_double_add {v y : ℕ} :
    ((if m ≤ 2 * v + (false).toNat then 2 * v + (false).toNat - m else 2 * v + (false).toNat)
      + y) % m = (2 * v + y) % m := by
  simp only [Bool.toNat_false, Nat.add_zero]
  split_ifs with h
  · have : 2 * v + y = (2 * v - m + y) + m := by omega
    rw [this, Nat.add_mod_right]
  · rfl

/-- **A row is determined by the rows before it**, on a well-formed circuit,
for a modulus with room for a sum of three residues and a point with as many
digits as there are positions. -/
theorem rowPhi_eq (hwf : WellFormed A) (hm : 0 < m)
    (h3 : 3 * m ≤ 2 ^ Nat.card (Lex (Fin 6 → A)))
    (hx : ∀ g, x g < 2 ^ Nat.card (Lex (Fin 6 → A))) (i : Fin (2 + 6) → A)
    (R : (Fin (2 + 6) → A) → (Fin 6 → A) → Prop)
    (hR : ∀ i₀, prodIx i₀ < prodIx i → R i₀ = tupBits (rowVal x m i₀)) :
    rowPhi x m i R = tupBits (rowVal x m i) := by
  classical
  set c := Nat.card (Lex (Fin 6 → A)) with hc
  set g := gat i with hg
  set r := orank (toLex (jt i)) with hr
  have hcpos : 0 < c := Nat.card_pos
  have hmc : m < 2 ^ c := by omega
  have hres : ∀ k g', resAt x m k g' < m := fun k g' => resAt_lt hm k g'
  -- the rows above, for the same stage and gate
  have hsame : ∀ j' : Fin 6 → A, toLex (jt i) ⋖ toLex j' →
      R (Fin.append (ut i) j') = tupBits (hornerRes x m (orank (stg i)) g (orank (toLex j'))) := by
    intro j' hj'
    have hlt : prodIx (Fin.append (ut i) j') < prodIx i :=
      (prodIx_lt _ i).mpr (Or.inr ⟨by rw [ut_append], by rw [jt_append]; exact hj'.lt⟩)
    rw [hR _ hlt, rowVal]
    simp only [stg, gat, ut_append, jt_append, hg]
  by_cases hl : IsLeaf g
  · -- an input: a step of the long division
    have hL : leafNum x g < 2 ^ c := by
      unfold leafNum
      split_ifs
      · exact hx g
      · exact Nat.one_lt_two_pow hcpos.ne'
      · exact Nat.two_pow_pos c
    have hV : ∀ r', hornerRes x m (orank (stg i)) g r' = leafNum x g / 2 ^ r' % m := by
      intro r'
      simp only [hornerRes, hl, ↓reduceIte]
    have habove := aboveR_eq i R (fun r' => hornerRes x m (orank (stg i)) g r')
      (by rw [hV, Nat.div_eq_of_lt hL, Nat.zero_mod]) hsame
    have hbit : leafBit x g (jt i) = ((leafNum x g).testBit r = true) := by
      refine propext ?_
      unfold leafBit leafNum
      by_cases hv : RelMap acIsVar ![g]
      · have hno : ¬RelMap acIsOne ![g] := fun ho => hwf.1 g ⟨hv, ho⟩
        simp only [hv, hno, ↓reduceIte, true_and, false_and, or_false]
        rfl
      · simp only [hv, ↓reduceIte, false_and, false_or]
        by_cases ho : RelMap acIsOne ![g]
        · simp only [ho, ↓reduceIte, true_and]
          exact (tupBits_one (jt i)).symm
        · simp only [ho, ↓reduceIte, false_and, Nat.zero_testBit]
          exact iff_of_false id Bool.false_ne_true
    have hphi : rowPhi x m i R = StepSet (aboveR i R) (leafBit x g (jt i)) (tupBits m) := by
      funext p
      exact propext ⟨fun h => h.elim (fun h' => h'.2) fun h' => absurd hl h'.1,
        fun h => Or.inl ⟨hl, h⟩⟩
    rw [hphi, habove, hbit, hV, stepSet_tupBits _ ((Nat.mod_lt _ hm).trans hmc) hmc, rowVal, hV,
      ← div_two_pow_mod]
  · -- an operation gate
    have hnl : ∀ p, rowPhi x m i R p ↔ ∃ d₀ l r : A, d₀ ⋖ stg i ∧ RelMap acLeft ![g, l] ∧
        RelMap acRight ![g, r] ∧
        opSet g (jt i) (finR R d₀ l) (finR R d₀ r) (aboveR i R) (tupBits m) p := fun p =>
      ⟨fun h => h.elim (fun h' => absurd h'.1 hl) fun h' => h'.2, fun h => Or.inr ⟨hl, h⟩⟩
    by_cases hk : ∃ d₀, d₀ ⋖ stg i
    · obtain ⟨d₀, hd₀⟩ := hk
      have hkd : orank (stg i) = orank d₀ + 1 := orank_covBy hd₀
      by_cases ha : HasArgs g
      · obtain ⟨⟨l, hlg⟩, ⟨r', hrg⟩⟩ := ha
        have hargs : HasArgs g := ⟨⟨l, hlg⟩, ⟨r', hrg⟩⟩
        set a := resAt x m (orank d₀) l with ha'
        set b := resAt x m (orank d₀) r' with hb'
        have hfl := finR_eq i R hR hd₀ l
        have hfr := finR_eq i R hR hd₀ r'
        have hone : ∀ p, rowPhi x m i R p ↔
            opSet g (jt i) (tupBits a) (tupBits b) (aboveR i R) (tupBits m) p := by
          intro p
          rw [hnl p]
          constructor
          · rintro ⟨d₁, l₁, r₁, hd₁, hl₁, hr₁, h⟩
            obtain rfl : d₁ = d₀ := hd₁.unique_left hd₀
            obtain rfl : l₁ = l := hwf.2.2.2.2.2.1 g _ _ hl₁ hlg
            obtain rfl : r₁ = r' := hwf.2.2.2.2.2.2 g _ _ hr₁ hrg
            rwa [hfl, hfr] at h
          · intro h
            exact ⟨d₀, l, r', hd₀, hlg, hrg, by rwa [hfl, hfr]⟩
        have hT : rowVal x m i = hornerRes x m (orank d₀ + 1) g r := by
          rw [rowVal, hkd]
        funext p
        refine propext ?_
        rw [hone p, hT]
        unfold opSet
        by_cases hadd : RelMap acIsAdd ![g]
        · have hval : hornerRes x m (orank d₀ + 1) g r = (a + b) % m := by
            simp only [hornerRes, hl, hargs, hadd, not_true_eq_false, and_false, false_and,
              ↓reduceIte, resAt, larg_eq' hwf hlg, rarg_eq' hwf hrg, ha', hb']
          rw [hval, addModSet_tupBits (hres _ _) (hres _ _).le (by rw [← hc]; omega)]
          exact ⟨fun h => h.elim (fun h' => h'.2) fun h' => (h'.elim (fun h'' => absurd hadd h''.1)
            fun h'' => absurd hadd h''.1), fun h => Or.inl ⟨hadd, h⟩⟩
        · by_cases hsub : RelMap acIsSub ![g]
          · have hval : hornerRes x m (orank d₀ + 1) g r = (a + (m - b)) % m := by
              simp only [hornerRes, hl, hargs, hadd, hsub, not_true_eq_false, and_false,
                ↓reduceIte, resAt, not_false_eq_true, larg_eq' hwf hlg,
                rarg_eq' hwf hrg, ha', hb']
            rw [subSet_tupBits hmc ((hres _ _).trans hmc),
              addModSet_tupBits (hres _ _) (Nat.sub_le _ _) (by rw [← hc]; omega), hval]
            exact ⟨fun h => h.elim (fun h' => absurd h'.1 hadd) fun h' =>
                h'.elim (fun h'' => h''.2.2) fun h'' => absurd hsub h''.2.1,
              fun h => Or.inr (Or.inl ⟨hadd, hsub, h⟩)⟩
          · by_cases hmul : RelMap acIsMul ![g]
            · have hV : ∀ r', hornerRes x m (orank d₀ + 1) g r' = a / 2 ^ r' * b % m := by
                intro r'
                simp only [hornerRes, hl, hargs, hadd, hsub, hmul, not_false_eq_true, and_self,
                  ↓reduceIte, larg_eq' hwf hlg, rarg_eq' hwf hrg, ha', hb']
              have habove := aboveR_eq i R (fun r' => hornerRes x m (orank (stg i)) g r')
                (by rw [hkd, hV, Nat.div_eq_of_lt ((hres _ _).trans hmc), zero_mul,
                  Nat.zero_mod]) hsame
              rw [hkd] at habove
              have hscal : (fun p' : Fin 6 → A => tupBits a (jt i) ∧ tupBits b p') =
                  tupBits (if a.testBit r = true then b else 0) := by
                funext p'
                refine propext ?_
                change (a.testBit r = true ∧ tupBits b p') ↔
                  tupBits (if a.testBit r = true then b else 0) p'
                by_cases hb : a.testBit r = true
                · simp only [hb, ↓reduceIte, true_and]
                · simp only [hb, Bool.false_eq_true, ↓reduceIte, false_and, false_iff]
                  exact bitsOf_zero _
              have hfalse : (False : Prop) = (false = true) := by simp
              set v := a / 2 ^ (r + 1) * b % m with hv
              have hvm : v < m := Nat.mod_lt _ hm
              have hstep := stepSet_tupBits (ℓ := 6) (A := A) (r := v) (N := m) false
                (hvm.trans hmc) hmc
              rw [habove, hV, hscal, hfalse, ← hv, hstep]
              have hs₀m : (if m ≤ 2 * v + (false).toNat then 2 * v + (false).toNat - m
                  else 2 * v + (false).toNat) < m := by
                simp only [Bool.toNat_false, Nat.add_zero]
                split_ifs <;> omega
              have hy : (if a.testBit r = true then b else 0) ≤ m := by
                split_ifs
                · exact (hres _ _).le
                · exact Nat.zero_le _
              rw [addModSet_tupBits hs₀m hy (by rw [← hc]; omega), reduce_double_add, hV]
              have key : (2 * v + if a.testBit r = true then b else 0) % m = a / 2 ^ r * b % m := by
                rw [div_two_pow_step a r, hv]
                have h1 : (2 * (a / 2 ^ (r + 1) * b % m) + if a.testBit r = true then b else 0)
                    % m =
                    (2 * (a / 2 ^ (r + 1) * b) + if a.testBit r = true then b else 0) % m := by
                  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
                rw [h1]
                congr 1
                split_ifs <;> ring
              rw [key]
              exact ⟨fun h => h.elim (fun h' => absurd h'.1 hadd) fun h' =>
                  h'.elim (fun h'' => absurd h''.2.1 hsub) fun h'' => h''.2.2.2,
                fun h => Or.inr (Or.inr ⟨hadd, hsub, hmul, h⟩)⟩
            · have hval : hornerRes x m (orank d₀ + 1) g r = 0 := by
                simp only [hornerRes, hl, hargs, hadd, hsub, hmul, not_true_eq_false,
                  not_false_eq_true, and_false, false_and, ↓reduceIte, resAt]
              rw [hval]
              exact iff_of_false (fun h => h.elim (fun h' => hadd h'.1) fun h' =>
                h'.elim (fun h'' => hsub h''.2.1) fun h'' => hmul h''.2.2.1) (bitsOf_zero _)
      · have hval : rowVal x m i = 0 := by
          rw [rowVal, hkd]
          simp only [hornerRes, ← hg, hl, ha, false_and, ↓reduceIte, resAt, not_false_eq_true]
        rw [hval]
        funext p
        refine propext (iff_of_false ?_ (bitsOf_zero _))
        rw [hnl p]
        exact fun ⟨_, l, r', _, hl', hr', _⟩ => ha ⟨⟨l, hl'⟩, ⟨r', hr'⟩⟩
    · have hmin : ∀ a : A, stg i ≤ a := by
        by_contra hn
        exact hk (exists_covBy_of_not_min hn)
      have hval : rowVal x m i = 0 := by
        rw [rowVal, orank_eq_zero hmin]
        simp only [hornerRes, ← hg, hl, ↓reduceIte]
      rw [hval]
      funext p
      refine propext (iff_of_false ?_ (bitsOf_zero _))
      rw [hnl p]
      exact fun ⟨d₀, _, _, hd₀, _⟩ => hk ⟨d₀, hd₀⟩

end Rows

end Pit

end DescriptiveComplexity
