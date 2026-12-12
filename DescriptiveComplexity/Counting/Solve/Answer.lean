/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Solve.Read
public import DescriptiveComplexity.Counting.Solve.Residues
public import DescriptiveComplexity.Counting.Solve.Modular

/-!
# The answer of a linear system, by Chinese remaindering

The solver of a linear system ends with one closed arithmetic term
(`DescriptiveComplexity.Solve.solveT`): Chinese remaindering
(`DescriptiveComplexity.ATerm.crtT`) over the primes `p` of an interval
`(a, a²]` at which every pivot is found, the residue at `p` being the
weighted sum of the entries of the last right-hand side of the elimination
modulo `p`. Those primes are exactly the ones that do not divide the
determinant, and they leave a product large enough as soon as the
determinant and the answer are small next to `a`
(`DescriptiveComplexity.Solve.eval_solveT`).

`DescriptiveComplexity.Solve.exists_solveT` assembles the whole solver: for
a system and a weight given by arithmetic terms, a tower and a closed term
over it whose value is the weighted sum of the solution, at every structure
with at least two elements where the system is nonsingular and the bounds
hold.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Solve

open FirstOrder Language Structure Digits GaussJordan Matrix

variable {K : Language.{0, 0}} {s ℓ : ℕ}

/-- The matrix of a system, over the naturals. -/
noncomputable def natMat (S : Sys K s) (A : Type) [K.Structure A] [LinearOrder A] [Finite A] :
    Matrix (Fin (size (s := s) A)) (Fin (size (s := s) A)) ℕ :=
  fun i j => S.a A (ofLex ((ixOf A s).symm i)) (ofLex ((ixOf A s).symm j))

variable {S : Sys K s} {e : StepDef (K.sum Language.order)} (Rl : Rels S e ℓ)
  (jM : e.B.lang.Relations (ℓ + s + (s + s + ℓ))) (jR : e.B.lang.Relations (ℓ + s + (s + ℓ)))

/-- “Every pivot is found at the prime the free tuple codes.” -/
noncomputable def goodF : ((K.sum Language.order).sum e.B.lang).Formula (Empty ⊕ Fin ℓ) :=
  (defines_goodP Rl jM (Sum.inr : Fin ℓ → Empty ⊕ Fin ℓ)).choose

/-- “The last tuple is the entry of the solution at the middle one, modulo the
prime the first one codes.” -/
noncomputable def solF :
    ((K.sum Language.order).sum e.B.lang).Formula (((Empty ⊕ Fin ℓ) ⊕ Fin s) ⊕ Fin ℓ) :=
  (defines_solP jR (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr) Sum.inr).choose

/-- The moduli: the primes of the interval at which every pivot is found. -/
noncomputable def usedT (loT hiT : ATerm (K.sum Language.order) Empty) :
    ATerm ((K.sum Language.order).sum e.B.lang) (Empty ⊕ Fin ℓ) :=
  .mul (ATerm.primeInT (ιT e) 1 (loT.onLHom (ιT e)) (hiT.onLHom (ιT e)) 0) (.ind (goodF Rl jM))

/-- The residue at a prime: the weighted sum of the entries of the solution
modulo it. -/
noncomputable def resT (wT : ATerm (K.sum Language.order) (Fin s)) :
    ATerm ((K.sum Language.order).sum e.B.lang) (Empty ⊕ Fin ℓ) :=
  .sum s (.mul ((wT.onLHom (ιT e)).relabel Sum.inr)
    (.sum ℓ (.mul (.ind (solF jR)) (ATerm.rankT (ιT e) ℓ Sum.inr))))

/-- **The answer of the system**, by Chinese remaindering. -/
noncomputable def solveT (loT hiT : ATerm (K.sum Language.order) Empty)
    (wT : ATerm (K.sum Language.order) (Fin s)) :
    ATerm ((K.sum Language.order).sum e.B.lang) Empty :=
  ATerm.crtT (ιT e) (c₀ := 1) (fun _ => usedT Rl jM loT hiT) (fun _ => resT jR wT)

section Eval

variable {Rl jM jR} (A : Type) [K.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

open Classical in
private theorem eval_solF (P : Fin ℓ → A) (J : Fin s → A) (V : Fin ℓ → A) :
    @ATerm.eval _ A (ctxStr e A) _ (.ind (solF jR)) (Sum.elim (Sum.elim (Sum.elim default P) J) V) =
      if solP jR A P J V then 1 else 0 :=
  if_congr ((defines_solP jR (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)
    (Sum.inr : Fin ℓ → ((Empty ⊕ Fin ℓ) ⊕ Fin s) ⊕ Fin ℓ)).choose_spec
      ⟨A⟩ (Sum.elim (Sum.elim (Sum.elim default P) J) V)) rfl rfl

open Classical in
private theorem eval_resT (wT : ATerm (K.sum Language.order) (Fin s)) (P : Fin ℓ → A) :
    @ATerm.eval _ A (ctxStr e A) _ (resT jR wT) (Sum.elim default P) =
      ∑ᶠ J : Fin s → A, wT.eval J *
        ∑ᶠ V : Fin ℓ → A, (if solP jR A P J V then 1 else 0) * rk V := by
  let := e.B.structure (e.inflLimit A)
  simp only [resT, ATerm.eval, ATerm.eval_relabel, ATerm.eval_onLHom]
  refine finsum_congr fun J => ?_
  congr 1
  refine finsum_congr fun V => ?_
  rw [← eval_solF A P J V, ATerm.eval_rankT]
  rfl

open Classical in
private theorem eval_usedT (loT hiT : ATerm (K.sum Language.order) Empty) {a : ℕ}
    (hlo : loT.eval (default : Empty → A) = a) (hhi : hiT.eval (default : Empty → A) = a ^ 2)
    (P : Fin ℓ → A) :
    @ATerm.eval _ A (ctxStr e A) _ (usedT Rl jM loT hiT) (Sum.elim default P) =
      if ((rk P).Prime ∧ a < rk P ∧ rk P ≤ a ^ 2) ∧ goodP Rl jM A P then 1 else 0 := by
  let := e.B.structure (e.inflLimit A)
  have hcv : ATerm.codeVal 1 ((0 : Fin 1), Sum.elim (default : Empty → A) P ∘ Sum.inr) = rk P := by
    simp [ATerm.codeVal, rk]
  have h₁ : (ATerm.codeT (ιT e) ℓ ((0 : Fin 1) : ℕ) Sum.inr :
      ATerm ((K.sum Language.order).sum e.B.lang) (Empty ⊕ Fin ℓ)).eval
      (Sum.elim (default : Empty → A) P) = rk P :=
    (ATerm.eval_codeT (ιT e) (c₀ := 1) 0 Sum.inr _).trans hcv
  have h₂ : (ATerm.primeT (ιT e) 1 ((0 : Fin 1) : ℕ) Sum.inr :
      ATerm ((K.sum Language.order).sum e.B.lang) (Empty ⊕ Fin ℓ)).eval
      (Sum.elim (default : Empty → A) P) = if (rk P).Prime then 1 else 0 := by
    rw [ATerm.eval_primeT (ιT e) (c₀ := 1) 0 Sum.inr _, hcv]
  have h₃ : ∀ t : ATerm (K.sum Language.order) Empty,
      ((t.onLHom (ιT e)).relabel Sum.inl :
        ATerm ((K.sum Language.order).sum e.B.lang) (Empty ⊕ Fin ℓ)).eval
        (Sum.elim (default : Empty → A) P) = t.eval (default : Empty → A) := fun t => by
    rw [ATerm.eval_relabel, ATerm.eval_onLHom]
    exact congrArg t.eval (funext fun e => e.elim)
  have h₄ : (goodF Rl jM).Realize (Sum.elim (default : Empty → A) P) ↔ goodP Rl jM A P :=
    (defines_goodP Rl jM (Sum.inr : Fin ℓ → Empty ⊕ Fin ℓ)).choose_spec ⟨A⟩ (Sum.elim default P)
  simp only [Fin.val_zero] at h₁ h₂
  simp only [usedT, ATerm.primeInT, ATerm.eval, ATerm.eval_ltT, h₁, h₂, h₃, hlo, hhi, h₄,
    Nat.lt_succ_iff]
  by_cases h1 : (rk P).Prime <;> by_cases h2 : a < rk P <;>
    by_cases h3 : rk P ≤ a ^ 2 <;> by_cases h5 : goodP Rl jM A P <;> simp [h1, h2, h3, h5]

omit [Nonempty A] in
/-- The right-hand side of a system that a vector solves, modulo a prime. -/
private theorem yVec_eq {X : Fin (size (s := s) A) → ℕ}
    (hy : ∀ I, S.y A I = (natMat S A *ᵥ X) (ixOf A s (toLex I))) (p : ℕ) :
    yVec S A p = fun i => (((natMat S A *ᵥ X) i : ℕ) : ZMod p) := by
  funext i
  simp only [yVec, hy]
  rw [show toLex (ofLex ((ixOf A s).symm i)) = (ixOf A s).symm i from rfl,
    OrderIso.apply_symm_apply]

/-- At a prime, every pivot is found exactly when the prime does not divide
the determinant. -/
private theorem goodP_iff_not_dvd (hjM : e.Computes jM (rowM S)) {P : Fin ℓ → A}
    (hP : PrS A P) : goodP Rl jM A P ↔ ¬ (rk P : ℤ) ∣ detZ (natMat S A) := by
  let : Fact (rk P).Prime := ⟨hP.2⟩
  rw [goodP_iff hjM hP, run_isSome_iff]
  exact isUnit_det_map_zmod_iff (rk P) (natMat S A)

omit [Nonempty A] in
/-- A sum over the tuples picking the one of a given rank. -/
private theorem finsum_rk_eq {m : ℕ} (hm : m < Nat.card A ^ ℓ) :
    ∑ᶠ V : Fin ℓ → A, (if rk V = m then 1 else 0) * rk V = m := by
  obtain ⟨V₀, hV₀⟩ := exists_rk_eq (A := A) (n := ℓ) hm
  rw [finsum_eq_single _ V₀ fun V hV => by
    rw [ite_eq_right fun h => hV (rk_injective (h.trans hV₀.symm)), zero_mul] ]
  simp [hV₀]

/-- A weighted sum, read modulo a number, depends only on the residues. -/
private theorem finsum_mul_mod_modEq {ι : Type} [Finite ι] (w X : ι → ℕ) (p : ℕ) :
    ∑ᶠ i, w i * (X i % p) ≡ ∑ᶠ i, w i * X i [MOD p] := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.ModEq, Finset.sum_nat_mod,
    Finset.sum_nat_mod _ p (fun i => w i * X i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

open Classical in
/-- **The answer term computes the weighted sum of the solution**, at a
structure with at least two elements where the system has a solution, its
determinant is nonzero with at most `d` binary digits, the answer has at most
`t`, the interval `(a, a²]` of the primes fits in the codes, and
`2a + 2(t + d) < a²`. -/
theorem eval_solveT (hjM : e.Computes jM (rowM S)) (hjR : e.Computes jR (rowR S))
    (loT hiT : ATerm (K.sum Language.order) Empty) (wT : ATerm (K.sum Language.order) (Fin s))
    (hA : ¬Subsingleton A) {a t d x : ℕ} (X : Fin (size (s := s) A) → ℕ)
    (hlo : loT.eval (default : Empty → A) = a) (hhi : hiT.eval (default : Empty → A) = a ^ 2)
    (ha : 16 ≤ a) (hcodes : a ^ 2 < Nat.card A ^ ℓ) (ht : 2 * a + 2 * (t + d) < a ^ 2)
    (hD : detZ (natMat S A) ≠ 0) (hd : (detZ (natMat S A)).natAbs ≤ 2 ^ d)
    (hy : ∀ I, S.y A I = (natMat S A *ᵥ X) (ixOf A s (toLex I)))
    (hxw : x = ∑ᶠ I : Fin s → A, wT.eval I * X (ixOf A s (toLex I))) (hx : x < 2 ^ t) :
    @ATerm.eval _ A (ctxStr e A) _ (solveT Rl jM jR loT hiT wT) default = x := by
  let := e.B.structure (e.inflLimit A)
  have hcv : ∀ c : Fin 1 × (Fin ℓ → A), ATerm.codeVal 1 c = rk c.2 := fun c => by
    simp [ATerm.codeVal, rk, Fin.fin_one_eq_zero c.1]
  let U : Fin 1 × (Fin ℓ → A) → Prop := fun c =>
    ((rk c.2).Prime ∧ a < rk c.2 ∧ rk c.2 ≤ a ^ 2) ∧ goodP Rl jM A c.2
  have hev : ∀ c : Fin 1 × (Fin ℓ → A),
      @ATerm.eval _ A (ctxStr e A) _ (usedT Rl jM loT hiT) (Sum.elim default c.2) =
        if U c then 1 else 0 := fun c => eval_usedT A loT hiT hlo hhi c.2
  refine ATerm.eval_crtT (ιT e) (c₀ := 1) (fun _ => usedT Rl jM loT hiT) (fun _ => resT jR wT)
    U x (fun c => ?_) (fun c => ?_) (fun c hc => (hcv c).symm ▸ hc.1.1) (fun c hc => ?_) ?_
  · rw [hev c]
    split_ifs <;> simp
  · rw [hev c]
    split_ifs with h <;> simp [h]
  · -- the residue at a good prime
    obtain ⟨_, P⟩ := c
    have hP : PrS A P := ⟨hA, hc.1.1⟩
    have hnd : ¬ (rk P : ℤ) ∣ detZ (natMat S A) := (goodP_iff_not_dvd A hjM hP).mp hc.2
    let : Fact (rk P).Prime := ⟨hP.2⟩
    obtain ⟨-, hr⟩ := run_mod_eq (rk P) (A := natMat S A) (X := X) hnd
    have hstage : (stage S A (rk P) (size (s := s) A)).r = fun j => (X j : ZMod (rk P)) := by
      unfold stage
      rw [yVec_eq A hy]
      exact hr
    have hsol : ∀ J V, solP jR A P J V ↔ rk V = X (ixOf A s (toLex J)) % rk P := by
      intro J V
      rw [solP_iff hjR hP, valid_z_iff hP]
      change rk V = ((stage S A (rk P) (size (s := s) A)).r (ixOf A s (toLex J))).val ↔ _
      rw [hstage, ZMod.val_natCast]
    change @ATerm.eval _ A (ctxStr e A) _ (resT jR wT) (Sum.elim default P) ≡ x
      [MOD ATerm.codeVal 1 (_, P)]
    rw [eval_resT, hcv, hxw]
    have hinner : ∀ J : Fin s → A, ∑ᶠ V : Fin ℓ → A, (if solP jR A P J V then 1 else 0) * rk V =
        X (ixOf A s (toLex J)) % rk P := by
      intro J
      have hlt : X (ixOf A s (toLex J)) % rk P < Nat.card A ^ ℓ :=
        lt_of_lt_of_le (Nat.mod_lt _ hP.2.pos) (le_of_lt (lt_of_le_of_lt hc.1.2.2 hcodes))
      rw [← finsum_rk_eq A hlt]
      exact finsum_congr fun V => by simp only [hsol]
    simp only [hinner]
    exact finsum_mul_mod_modEq _ _ _
  · -- the product of the good primes is large enough
    refine lt_of_lt_of_le (lt_trans hx (two_pow_lt_prod_good hD hd ha ht)) (le_of_eq ?_)
    have himg : (ATerm.codeVal 1 : Fin 1 × (Fin ℓ → A) → ℕ) '' {c | U c} =
        ↑((Finset.Ioc a (a ^ 2)).filter
          (fun p : ℕ => p.Prime ∧ ¬ (p : ℤ) ∣ detZ (natMat S A))) := by
      ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨c, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
        rw [hcv]
        exact ⟨⟨h2, h3⟩, h1, (goodP_iff_not_dvd A hjM ⟨hA, h1⟩).mp h4⟩
      · rintro ⟨⟨h2, h3⟩, h1, h4⟩
        obtain ⟨c, hc⟩ := ATerm.exists_codeVal_eq (c₀ := 1) (ℓ := ℓ) (A := A)
          (by rw [one_mul]; exact lt_of_le_of_lt h3 hcodes)
        rw [hcv] at hc
        subst hc
        exact ⟨c, ⟨⟨h1, h2, h3⟩, (goodP_iff_not_dvd A hjM ⟨hA, h1⟩).mpr h4⟩, hcv c⟩
    rw [← finprod_mem_coe_finset, ← himg,
      finprod_mem_image fun _ _ _ _ h => ATerm.codeVal_injective h]
    rfl

end Eval

/-- **The solver, assembled**: for a system given by arithmetic terms, an
extension of any tower holds the relations of the arithmetic modulo the
primes coded by `ℓ`-tuples and the two sweeps of the elimination, which is
what `DescriptiveComplexity.Solve.eval_solveT` reads. -/
theorem exists_solver (e₀ : StepDef (K.sum Language.order))
    (aT : ATerm (K.sum Language.order) (Fin s ⊕ Fin s))
    (yT : ATerm (K.sum Language.order) (Fin s)) :
    ∃ (e : StepDef (K.sum Language.order)) (_ : e₀.Ext e) (_ : Rels (sysOf aT yT) e ℓ)
      (jM : e.B.lang.Relations (ℓ + s + (s + s + ℓ)))
      (jR : e.B.lang.Relations (ℓ + s + (s + ℓ))),
      e.Computes jM (rowM (sysOf aT yT)) ∧ e.Computes jR (rowR (sysOf aT yT)) := by
  obtain ⟨e₁, x₁, ⟨Rl₁⟩⟩ := exists_rels (ℓ := ℓ) e₀ aT yT
  obtain ⟨e₂, x₂, jM, hjM⟩ := exists_ext_matrix Rl₁
  obtain ⟨e₃, x₃, jR, hjR⟩ := exists_ext_rhs (Rl₁.ext x₂) hjM
  exact ⟨e₃, (x₁.trans x₂).trans x₃, (Rl₁.ext x₂).ext x₃, x₃.sym jM, jR, hjM.ext x₃, hjR⟩

end Solve

end DescriptiveComplexity
