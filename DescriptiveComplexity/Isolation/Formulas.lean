/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Definable
public import DescriptiveComplexity.Isolation.Seed
import all DescriptiveComplexity.OrderWalk

/-!
# The graph that draws the weighted unrolling is definable

The edges of the graph of `DescriptiveComplexity.Isolation.Gadget` are stated
on ranks. This file shows that they are definable
(`DescriptiveComplexity.Isolation.Dfn`), the least element and the element
whose rank is the number of bits of a block being named by variables:
`DescriptiveComplexity.Isolation.Gadget.dfn_ge`.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

open FirstOrder Language Structure MinUnique

namespace Dfn

variable {α : Type}

/-! ### The order and the ranks -/

theorem covBy (x y : α) : Dfn fun e (v : α → e.A) => v x ⋖ v y := by
  refine Dfn.congr (Q := fun e v => v x < v y ∧ ∀ c : e.A, v x < c → ¬c < v y) ?_
    fun e v => Iff.rfl
  refine Dfn.and (Dfn.lt x y) (Dfn.all ?_)
  exact Dfn.imp (Dfn.lt (Sum.inl x) (Sum.inr ())) (Dfn.not (Dfn.lt (Sum.inr ()) (Sum.inl y)))

theorem isBot (x : α) : Dfn fun e (v : α → e.A) => ∀ a : e.A, v x ≤ a :=
  Dfn.all (Dfn.le (Sum.inl x) (Sum.inr ()))

theorem isTop (x : α) : Dfn fun e (v : α → e.A) => ∀ a : e.A, a ≤ v x :=
  Dfn.all (Dfn.le (Sum.inr ()) (Sum.inl x))

/-- `rank y = rank x + 1`. -/
theorem rankSucc (y x : α) : Dfn fun e (v : α → e.A) => orank (v y) = orank (v x) + 1 :=
  (covBy x y).congr fun _ _ => covBy_iff_orank_succ.symm

/-- `rank x + 1 = rank y`. -/
theorem succRank (x y : α) : Dfn fun e (v : α → e.A) => orank (v x) + 1 = orank (v y) :=
  (covBy x y).congr fun _ _ => eq_comm.trans covBy_iff_orank_succ.symm

theorem rankLt (x y : α) : Dfn fun e (v : α → e.A) => orank (v x) < orank (v y) :=
  (Dfn.lt x y).congr fun _ _ =>
    ⟨fun h => lt_of_not_ge fun hle => absurd (orank_le_orank hle) (by omega), orank_lt_orank⟩

/-- `rank x < rank y + 1`. -/
theorem rankLtSucc (x y : α) : Dfn fun e (v : α → e.A) => orank (v x) < orank (v y) + 1 :=
  (Dfn.le x y).congr fun _ _ => Nat.lt_succ_iff.trans orank_le_iff

/-- `rank x + 1 < rank y`. -/
theorem succRankLt (x y : α) : Dfn fun e (v : α → e.A) => orank (v x) + 1 < orank (v y) := by
  refine Dfn.congr (Q := fun e v => ∃ c : e.A, v x ⋖ c ∧ c < v y)
    (Dfn.ex (Dfn.and (covBy (Sum.inl x) (Sum.inr ())) (Dfn.lt (Sum.inr ()) (Sum.inl y))))
    fun e v => ⟨fun h => ?_, fun ⟨c, hc, hlt⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := exists_orank_eq (A := e.A)
      (show orank (v x) + 1 < Nat.card e.A from lt_trans h (orank_lt_card _))
    refine ⟨c, covBy_iff_orank_succ.mpr hc, lt_of_not_ge fun hle => ?_⟩
    have := orank_le_orank hle
    omega
  · rw [← orank_covBy hc]
    exact orank_lt_orank hlt

/-- `rank x = 0`. -/
theorem rankZero (x : α) : Dfn fun e (v : α → e.A) => orank (v x) = 0 :=
  (isBot x).congr fun _ _ =>
    ⟨fun h a => orank_le_iff.mp (by omega), fun h => orank_eq_zero h⟩

/-! ### Bits -/

/-- **The 2-adic valuation is the position of the lowest set bit.** -/
theorem _root_.DescriptiveComplexity.Isolation.multiplicity_le_iff {n : ℕ} (hn : 0 < n) (i : ℕ) :
    multiplicity 2 n ≤ i ↔ ∃ i', i' ≤ i ∧ n.testBit i' = true := by
  have hf : FiniteMultiplicity 2 n := Nat.finiteMultiplicity_iff.mpr ⟨by decide, hn⟩
  obtain ⟨q, hq⟩ := pow_multiplicity_dvd 2 n
  have hodd : q % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨q', rfl⟩ := h2
    exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
      ⟨q', hq.trans (by rw [pow_succ]; ring)⟩
  have hbit : ∀ i', n.testBit i' =
      (decide (multiplicity 2 n ≤ i') && q.testBit (i' - multiplicity 2 n)) := by
    intro i'
    conv_lhs => rw [hq]
    exact Nat.testBit_two_pow_mul ..
  constructor
  · intro h
    refine ⟨multiplicity 2 n, h, ?_⟩
    rw [hbit]
    simp [Nat.testBit, hodd]
  · rintro ⟨i', hi', hb⟩
    rw [hbit] at hb
    exact le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1) hi'

/-- A rank is below a power of two when its bits from the exponent on are not
set; the positions past the universe do not matter. -/
theorem _root_.DescriptiveComplexity.Isolation.orank_lt_two_pow_iff {A : Type} [LinearOrder A]
    [Finite A] (x : A) (ν : ℕ) :
    orank x < 2 ^ ν ↔ ∀ j : A, ν ≤ orank j → ¬(orank x).testBit (orank j) = true := by
  constructor
  · intro h j hj hb
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj))
    rw [this] at hb
    exact Bool.false_ne_true hb
  · intro h
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rcases Nat.lt_or_ge i (Nat.card A) with hlt | hge
    · obtain ⟨j, rfl⟩ := exists_orank_eq hlt
      exact Bool.eq_false_iff.mpr (h j hi)
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (orank_lt_card x)
        (le_trans hge (le_of_lt Nat.lt_two_pow_self)))

/-- `rank x < 2 ^ rank y`. -/
theorem ltPow (x y : α) : Dfn fun e (v : α → e.A) => orank (v x) < 2 ^ orank (v y) := by
  refine Dfn.congr (Q := fun e v => ∀ j : e.A, v y ≤ j →
    ¬(orank (v x)).testBit (orank j) = true) ?_ fun e v => ?_
  · exact Dfn.all (Dfn.imp (Dfn.le (Sum.inl y) (Sum.inr ()))
      (Dfn.not (Dfn.bit (Sum.inr ()) (Sum.inl x))))
  · rw [orank_lt_two_pow_iff]
    exact forall_congr' fun j => imp_congr_left orank_le_iff

/-- `rank x < 2 ^ ν` for `ν` the 2-adic valuation of `rank k`. -/
theorem ltPowMult (x k : α) :
    Dfn fun e (v : α → e.A) => orank (v x) < 2 ^ multiplicity 2 (orank (v k)) := by
  refine Dfn.congr (Q := fun e v => ((∀ a : e.A, v k ≤ a) ∧ ∀ a : e.A, v x ≤ a) ∨
    (¬(∀ a : e.A, v k ≤ a) ∧ ∀ j : e.A,
      (∃ j' : e.A, j' ≤ j ∧ (orank (v k)).testBit (orank j') = true) →
        ¬(orank (v x)).testBit (orank j) = true)) ?_ fun e v => ?_
  · refine Dfn.or (Dfn.and (isBot k) (isBot x)) (Dfn.and (Dfn.not (isBot k)) (Dfn.all ?_))
    refine Dfn.imp (Dfn.ex ?_) (Dfn.not (Dfn.bit (Sum.inr ()) (Sum.inl x)))
    exact Dfn.and (Dfn.le (Sum.inr ()) (Sum.inl (Sum.inr ())))
      (Dfn.bit (Sum.inr ()) (Sum.inl (Sum.inl k)))
  · have hbot : ∀ y : e.A, (∀ a : e.A, y ≤ a) ↔ orank y = 0 := fun y =>
      ⟨fun h => orank_eq_zero h, fun h a => orank_le_iff.mp (by omega)⟩
    rcases Nat.eq_zero_or_pos (orank (v k)) with h0 | hpos
    · rw [h0, multiplicity_zero_right, pow_zero, Nat.lt_one_iff, hbot, hbot]
      simp [h0]
    · rw [orank_lt_two_pow_iff, hbot]
      have hne : orank (v k) ≠ 0 := by omega
      simp only [hne, false_and, not_false_eq_true, true_and, false_or]
      refine forall_congr' fun j => imp_congr_left ?_
      rw [multiplicity_le_iff hpos]
      constructor
      · rintro ⟨i', hi', hb⟩
        obtain ⟨j', rfl⟩ := exists_orank_eq (A := e.A)
          (lt_of_le_of_lt hi' (orank_lt_card j))
        exact ⟨j', orank_le_iff.mp hi', hb⟩
      · rintro ⟨j', hj', hb⟩
        exact ⟨orank j', orank_le_orank hj', hb⟩

/-- **`BIT`**, as the graph reads it. -/
theorem gbit (i x : α) : Dfn fun e (v : α → e.A) => Gadget.bit (v i) (v x) = true :=
  Dfn.bit i x

variable {β γ : ∀ e : Env, (α → e.A) → Bool}

theorem band (hβ : Dfn fun e v => β e v = true) (hγ : Dfn fun e v => γ e v = true) :
    Dfn fun e v => (β e v && γ e v) = true :=
  (hβ.and hγ).congr fun _ _ => Bool.and_eq_true_iff

theorem bconst (b : Bool) (hβ : Dfn fun e v => β e v = true) :
    Dfn fun e v => (b && β e v) = true := by
  cases b
  · exact (Dfn.const False).congr fun _ _ => by simp
  · exact hβ.congr fun _ _ => by simp

theorem bxor (b : Bool) (hβ : Dfn fun e v => β e v = true) :
    Dfn fun e v => (b ^^ β e v) = true := by
  cases b
  · exact hβ.congr fun _ _ => by simp
  · exact hβ.not.congr fun _ _ => by simp

theorem bfalse (hβ : Dfn fun e v => β e v = true) : Dfn fun e v => β e v = false :=
  hβ.not.congr fun _ _ => by simp

theorem beq (b : Bool) (hβ : Dfn fun e v => β e v = true) : Dfn fun e v => b = β e v := by
  cases b
  · exact hβ.not.congr fun e v => by cases β e v <;> simp
  · exact hβ.congr fun _ _ => eq_comm

/-! ### Vertices -/

open Gadget

variable {K : ℕ}

/-- A place is a place of the parity loop with a given parity. -/
theorem tagPar (t : Tag K) (J : Fin K) (c : Fin 3) (hβ : Dfn fun e v => β e v = true) :
    Dfn fun e v => t = Tag.par J c (β e v) := by
  cases t with
  | par J' c' b' =>
    exact ((Dfn.const (J' = J ∧ c' = c)).and (beq b' hβ)).congr fun e v => by
      rw [Tag.par.injEq, and_assoc]
  | cnt J' => exact (Dfn.const False).congr fun _ _ => by simp
  | exit => exact (Dfn.const False).congr fun _ _ => by simp

/-- Two vertices are equal: their places and their tuples. -/
theorem pairEq {T : Type} {U : Env → Type} {t : T} {τ : ∀ e : Env, (α → e.A) → T}
    {y y' : ∀ e : Env, (α → e.A) → U e}
    (ht : Dfn fun e v => t = τ e v) (hy : Dfn fun e v => y e v = y' e v) :
    Dfn fun e v => (t, y e v) = (τ e v, y' e v) :=
  (ht.and hy).congr fun _ _ => Prod.mk_inj

/-- The lexicographic order of tuples. -/
theorem lexLt {D : ℕ} (c c' : Fin D → α) :
    Dfn fun e (v : α → e.A) => toLex (fun p => v (c p)) < toLex fun p => v (c' p) := by
  refine Dfn.congr (Q := fun e v => ∃ p, (∀ q, q < p → v (c q) = v (c' q)) ∧
    v (c p) < v (c' p)) ?_ fun e v => Iff.rfl
  exact Dfn.fex fun p => Dfn.and (Dfn.fall fun q => Dfn.imp (Dfn.const _) (Dfn.eq _ _))
    (Dfn.lt _ _)

theorem lexLe {D : ℕ} (c c' : Fin D → α) :
    Dfn fun e (v : α → e.A) => toLex (fun p => v (c p)) ≤ toLex fun p => v (c' p) :=
  (lexLt c' c).not.congr fun _ _ => not_lt.symm

/-- A tuple is another one with some coordinates replaced. -/
theorem putEq (h g : Ix K → α) (a b c d f : α) (cs : Fin (3 * K + 3 + 3) → α) :
    Dfn fun e (v : α → e.A) => (fun ix => v (h ix)) =
      put (fun ix => v (g ix)) (v a) (v b) (v c) (v d) (v f) fun p => v (cs p) := by
  refine (Dfn.fall fun ix => Dfn.eq (h ix) (put g a b c d f cs ix)).congr fun e v => ?_
  rw [funext_iff]
  exact forall_congr' fun ix => by cases ix <;> exact Iff.rfl

end Dfn

namespace Gadget

variable {α : Type} {K : ℕ}

/-- **Leaving a segment is definable.** -/
theorem dfn_next (m z : α) (g h : Ix K → α) (J : Fin K) (t : Tag K) :
    Dfn fun e (v : α → e.A) =>
      Next (orank (v m)) (v z) (fun ix => v (g ix)) J (t, fun ix => v (h ix)) := by
  refine Dfn.or ?_ (Dfn.or ?_ ?_)
  · refine Dfn.ex (Dfn.and ?_ (Dfn.and ?_ ?_))
    · exact Dfn.rankSucc (Sum.inr ()) (Sum.inl (g .i))
    · exact Dfn.rankLt (Sum.inr ()) (Sum.inl m)
    · refine Dfn.pairEq (Dfn.const _) ?_
      exact Dfn.putEq (Sum.inl ∘ h) (Sum.inl ∘ g) (Sum.inl (g .v)) (Sum.inl (g .k)) (Sum.inr ())
        (Sum.inl z) (Sum.inr ()) fun _ => Sum.inl z
  · refine Dfn.and (Dfn.succRank (g .i) m) (Dfn.fex fun J₂ => Dfn.and (Dfn.const _) ?_)
    refine Dfn.pairEq (Dfn.const _) ?_
    exact Dfn.putEq h g (g .v) (g .k) z z z fun _ => z
  · refine Dfn.and (Dfn.succRank (g .i) m) (Dfn.and (Dfn.const _) ?_)
    refine Dfn.pairEq (Dfn.const _) ?_
    exact Dfn.putEq h g (g .v) (g .k) z z z fun _ => z

/-! ### The counter -/

section Counter

variable {A : Type} [LinearOrder A] {μ : ℕ} {a₀ : A} {Ed : A → A → Prop}

omit [LinearOrder A] in
theorem bd_ll (J : Fin K) (ri ν : ℕ) (q : Fin (3 * K)) :
    bd μ J ri ν (Fin.castAdd 3 (Fin.castAdd 3 q)) = if q.val < 3 * J.val then 2 ^ μ else 1 := by
  unfold bd
  rw [Fin.addCases_left, Fin.addCases_left]

omit [LinearOrder A] in
theorem bd_lr (J : Fin K) (ri ν : ℕ) (q : Fin 3) :
    bd μ J ri ν (Fin.castAdd 3 (Fin.natAdd (3 * K) q)) = 2 ^ ri := by
  unfold bd
  rw [Fin.addCases_left, Fin.addCases_right]

omit [LinearOrder A] in
theorem bd_r (J : Fin K) (ri ν : ℕ) (q : Fin 3) :
    bd μ J ri ν (Fin.natAdd (3 * K + 3) q) = 2 ^ ν := by
  unfold bd
  rw [Fin.addCases_right]

/-- **The edges out of the counter**, with its tuples as plain tuples. -/
theorem ge_cnt_iff [Finite A] [NeZero K] (J : Fin K) (y : Ix K → A) (w : GV A K) :
    GE μ a₀ Ed (.cnt J, y) w ↔
      (∀ p, orank (y (.ct p)) < bd μ J (orank (y .i)) (multiplicity 2 (orank (y .k))) p) ∧
      ((∃ c' : Fin (3 * K + 3 + 3) → A,
          (∀ p, orank (c' p) < bd μ J (orank (y .i)) (multiplicity 2 (orank (y .k))) p) ∧
          toLex (fun p => y (.ct p)) < toLex c' ∧
          (∀ c'' : Fin (3 * K + 3 + 3) → A,
            (∀ p, orank (c'' p) < bd μ J (orank (y .i)) (multiplicity 2 (orank (y .k))) p) →
            toLex (fun p => y (.ct p)) < toLex c'' → ¬toLex c'' < toLex c') ∧
          w = (.cnt J, put y (y .v) (y .k) (y .i) a₀ a₀ c')) ∨
        ((∀ c : Fin (3 * K + 3 + 3) → A,
            (∀ p, orank (c p) < bd μ J (orank (y .i)) (multiplicity 2 (orank (y .k))) p) →
            toLex c ≤ toLex fun p => y (.ct p)) ∧ Next μ a₀ y J w)) := by
  rw [ge_cnt]
  constructor
  · rintro ⟨⟨tl, htl⟩, ht, hrest⟩
    obtain rfl : tl = toLex fun p => y (.ct p) := (congrArg toLex ht).symm
    refine ⟨htl, ?_⟩
    rcases hrest with ⟨t', hcov, hw⟩ | ⟨htop, hnext⟩
    · exact Or.inl ⟨ofLex t'.val, t'.property, hcov.1,
        fun c'' hc'' h1 h2 => hcov.2 (c := ⟨toLex c'', hc''⟩) h1 h2, hw⟩
    · exact Or.inr ⟨fun c hc => htop ⟨toLex c, hc⟩, hnext⟩
  · rintro ⟨hin, hrest⟩
    refine ⟨⟨toLex fun p => y (.ct p), hin⟩, rfl, ?_⟩
    rcases hrest with ⟨c', hc', hlt, hno, hw⟩ | ⟨htop, hnext⟩
    · exact Or.inl
        ⟨⟨toLex c', hc'⟩, ⟨hlt, fun c'' h1 h2 => hno (ofLex c''.val) c''.property h1 h2⟩, hw⟩
    · exact Or.inr ⟨fun c => htop (ofLex c.val) c.property, hnext⟩

end Counter

/-- A tuple is within the bounds of the counter. -/
theorem dfn_inb (m : α) (g : Ix K → α) (J : Fin K) (c : Fin (3 * K + 3 + 3) → α) :
    Dfn fun e (v : α → e.A) => ∀ p, orank (v (c p)) <
      bd (orank (v m)) J (orank (v (g .i))) (multiplicity 2 (orank (v (g .k)))) p := by
  refine Dfn.fall fun p => ?_
  refine Fin.addCases (fun q => ?_) (fun q => ?_) p
  · refine Fin.addCases (fun q' => ?_) (fun q' => ?_) q
    · by_cases hq : q'.val < 3 * J.val
      · exact (Dfn.ltPow (c (Fin.castAdd 3 (Fin.castAdd 3 q'))) m).congr fun e v => by
          simp only [bd_ll, hq, ↓reduceIte]
      · exact (Dfn.rankZero (c (Fin.castAdd 3 (Fin.castAdd 3 q')))).congr fun e v => by
          simp only [bd_ll, hq, ↓reduceIte, Nat.lt_one_iff]
    · exact (Dfn.ltPow (c (Fin.castAdd 3 (Fin.natAdd (3 * K) q'))) (g .i)).congr fun e v => by
        rw [bd_lr]
  · exact (Dfn.ltPowMult (c (Fin.natAdd (3 * K + 3) q)) (g .k)).congr fun e v => by
      rw [bd_r]

/-! ### The edges -/

variable [NeZero K]

/-- A variable under two quantifiers. -/
private abbrev ii {α β γ : Type} (x : α) : (α ⊕ β) ⊕ γ := Sum.inl (Sum.inl x)

theorem dfn_ge_par (m z : α) (g h : Ix K → α) (J : Fin K) (c : Fin 3) (b : Bool) (t : Tag K) :
    Dfn fun e (v : α → e.A) => GE (orank (v m)) (v z) SGEdge
      (.par J c b, fun ix => v (g ix)) (t, fun ix => v (h ix)) := by
  refine Dfn.congr ?_ fun e v => ge_par (μ := orank (v m)) (a₀ := v z) (Ed := SGEdge) J c b
    (fun ix => v (g ix)) (t, fun ix => v (h ix))
  refine Dfn.or ?_ (Dfn.or ?_ ?_)
  · refine Dfn.and (Dfn.rankLtSucc (g .i') m) ?_
    refine Dfn.ex ?_
    refine Dfn.ex ?_
    refine Dfn.fex fun c₂ => ?_
    refine Dfn.and ?_ (Dfn.and (Dfn.or ?_ ?_) ?_)
    · exact Dfn.rankSucc (Sum.inl (Sum.inr ())) (ii (g .i'))
    · exact Dfn.and (Dfn.succRankLt (ii (g .r)) (ii m))
        (Dfn.and (Dfn.const _) (Dfn.rankSucc (Sum.inr ()) (ii (g .r))))
    · exact Dfn.and (Dfn.succRank (ii (g .r)) (ii m))
        (Dfn.and (Dfn.const _) (Dfn.rankZero (Sum.inr ())))
    · refine Dfn.pairEq ?_ ?_
      · refine Dfn.tagPar t J c₂ ?_
        exact Dfn.bxor b (Dfn.band (Dfn.gbit (ii (g .r)) (ii (g (.ts J c))))
          (Dfn.gbit (ii (g .i')) (ii (g .v))))
      · exact Dfn.putEq (ii ∘ h) (ii ∘ g) (ii (g .v)) (ii (g .k)) (ii (g .i))
          (Sum.inl (Sum.inr ())) (Sum.inr ()) fun _ => ii z
  · refine Dfn.and (Dfn.rankSucc (g .i') m)
      (Dfn.and (Dfn.bconst b (Dfn.gbit (g .i) (g (.xs J)))) ?_)
    refine Dfn.pairEq (Dfn.const _) ?_
    exact Dfn.putEq h g (g .v) (g .k) (g .i) z z fun _ => z
  · exact Dfn.and (Dfn.rankSucc (g .i') m)
      (Dfn.and (Dfn.bfalse (Dfn.bconst b (Dfn.gbit (g .i) (g (.xs J))))) (dfn_next m z g h J t))

theorem dfn_ge_cnt (m z : α) (g h : Ix K → α) (J : Fin K) (t : Tag K) :
    Dfn fun e (v : α → e.A) => GE (orank (v m)) (v z) SGEdge
      (.cnt J, fun ix => v (g ix)) (t, fun ix => v (h ix)) := by
  refine Dfn.congr ?_ fun e v => ge_cnt_iff (μ := orank (v m)) (a₀ := v z) (Ed := SGEdge) J
    (fun ix => v (g ix)) (t, fun ix => v (h ix))
  refine Dfn.and (dfn_inb m g J fun p => g (.ct p)) (Dfn.or ?_ (Dfn.and ?_ (dfn_next m z g h J t)))
  · refine Dfn.exT ?_
    refine Dfn.and ?_ (Dfn.and ?_ (Dfn.and ?_ ?_))
    · exact dfn_inb (Sum.inl m) (Sum.inl ∘ g) J Sum.inr
    · exact Dfn.lexLt (fun p => Sum.inl (g (.ct p))) Sum.inr
    · refine Dfn.allT ?_
      exact Dfn.imp (dfn_inb (ii m) (ii ∘ g) J Sum.inr)
        (Dfn.imp (Dfn.lexLt (fun p => ii (g (.ct p))) Sum.inr)
          (Dfn.not (Dfn.lexLt Sum.inr fun p => Sum.inl (Sum.inr p))))
    · refine Dfn.pairEq (Dfn.const _) ?_
      exact Dfn.putEq (Sum.inl ∘ h) (Sum.inl ∘ g) (Sum.inl (g .v)) (Sum.inl (g .k))
        (Sum.inl (g .i)) (Sum.inl z) (Sum.inl z) Sum.inr
  · refine Dfn.allT ?_
    exact Dfn.imp (dfn_inb (Sum.inl m) (Sum.inl ∘ g) J Sum.inr)
      (Dfn.lexLe Sum.inr fun p => Sum.inl (g (.ct p)))

theorem dfn_ge_exit (m z : α) (g h : Ix K → α) (t : Tag K) :
    Dfn fun e (v : α → e.A) => GE (orank (v m)) (v z) SGEdge
      (.exit, fun ix => v (g ix)) (t, fun ix => v (h ix)) := by
  refine Dfn.congr ?_ fun e v => ge_exit (μ := orank (v m)) (a₀ := v z) (Ed := SGEdge)
    (fun ix => v (g ix)) (t, fun ix => v (h ix))
  refine Dfn.ex ?_
  refine Dfn.ex ?_
  refine Dfn.and (Dfn.rankSucc (Sum.inl (Sum.inr ())) (ii (g .k)))
    (Dfn.and (Dfn.or (Dfn.edge (ii (g .v)) (Sum.inr ())) (Dfn.eq (Sum.inr ()) (ii (g .v)))) ?_)
  refine Dfn.pairEq (Dfn.const _) ?_
  exact Dfn.putEq (ii ∘ h) (ii ∘ g) (Sum.inr ()) (Sum.inl (Sum.inr ())) (ii z) (ii z) (ii z)
    fun _ => ii z

/-- **The edges of the graph are definable**, the least element and the
number of bits of a block being named by variables. -/
theorem dfn_ge (m z : α) (g h : Ix K → α) (t₁ t₂ : Tag K) :
    Dfn fun e (v : α → e.A) => GE (orank (v m)) (v z) SGEdge
      (t₁, fun ix => v (g ix)) (t₂, fun ix => v (h ix)) := by
  cases t₁ with
  | par J c b => exact dfn_ge_par m z g h J c b t₂
  | cnt J => exact dfn_ge_cnt m z g h J t₂
  | exit => exact dfn_ge_exit m z g h t₂

end Gadget

end Isolation

end DescriptiveComplexity
