/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Diophantine.BoundedForall
public import Mathlib.Computability.RE
public import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Every recursively enumerable set is Diophantine

The theorem of Davis, Putnam, Robinson and Matiyasevich
([Matiyasevich 1970][matiyasevich1970enumerable],
[Davis 1973][davis1973hilbert]), in the direction that makes Hilbert's tenth
problem undecidable:

* `DescriptiveComplexity.diophGraph_of_partrec` – the graph of a partial
  recursive function is a Diophantine set;
* `DescriptiveComplexity.rePred_dioph` – a recursively enumerable set of
  natural numbers is Diophantine.

The proof is an induction on `Nat.Partrec`. The initial functions and the
closure under pairing and composition need only that Diophantine sets are
closed under conjunction, disjunction and existential quantification, which is
Mathlib's. Primitive recursion and minimization are where a *sequence* of
intermediate values has to be asserted, one for each stage below a bound: the
sequence is coded by Gödel's β function (`Nat.beta`, a remainder, hence
Diophantine) and the assertion is a bounded universal quantifier, which
`DescriptiveComplexity.forall_lt_dioph` eliminates.
-/

@[expose] public section

namespace DescriptiveComplexity

open Nat Dioph Fin2 Vector3

open scoped Dioph

/-! ### Pairing and the β function -/

/-- **The pairing function is Diophantine.** -/
theorem pair_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) := by
  refine diophFn_comp2 df dg (h := Nat.pair) ((diophFn_vec _).2 ?_)
  have : Dioph {v : Vector3 ℕ 3 | (v &1 < v &2 ∧ v &0 = v &2 * v &2 + v &1) ∨
      (v &2 ≤ v &1 ∧ v &0 = v &1 * v &1 + v &1 + v &2)} :=
    (D&1 D< D&2 D∧ D&0 D= D&2 D* D&2 D+ D&1) D∨
      (D&2 D≤ D&1 D∧ D&0 D= D&1 D* D&1 D+ D&1 D+ D&2)
  refine Dioph.ext this ((vectorAll_iff_forall _).1 fun z x y => ?_)
  change (x < y ∧ z = y * y + x) ∨ (y ≤ x ∧ z = x * x + x + y) ↔ Nat.pair x y = z
  unfold Nat.pair
  split_ifs with h <;> omega

/-- **Gödel's β function is Diophantine.** -/
theorem beta_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.beta (f v) (g v) := by
  refine diophFn_comp2 df dg (h := Nat.beta) ((diophFn_vec _).2 ?_)
  have : Dioph {v : Vector3 ℕ 3 | ∃ a b : ℕ, Nat.pair a b = v &1 ∧
      a % ((v &2 + 1) * b + 1) = v &0} :=
    (D∃) 3 <| (D∃) 4 <| pair_dioph (D&1) (D&0) D= D&3 D∧
      (D&1 D% ((D&4 D+ D.1) D* D&0 D+ D.1)) D= D&2
  refine Dioph.ext this ((vectorAll_iff_forall _).1 fun z s i => ?_)
  change (∃ a b : ℕ, Nat.pair a b = s ∧ a % ((i + 1) * b + 1) = z) ↔ Nat.beta s i = z
  constructor
  · rintro ⟨a, b, rfl, rfl⟩
    simp [Nat.beta]
  · intro h
    exact ⟨s.unpair.1, s.unpair.2, Nat.pair_unpair s, h⟩

/-! ### Diophantine graphs -/

/-- A partial function on the natural numbers whose graph is a Diophantine
set, the argument being the first coordinate and the value the second. -/
def DiophGraph (f : ℕ →. ℕ) : Prop := Dioph {v : Vector3 ℕ 2 | v &1 ∈ f (v &0)}

/-- A Diophantine graph, read at Diophantine functions of any parameters. -/
theorem DiophGraph.comp {f : ℕ →. ℕ} (hf : DiophGraph f) {α : Type} {g h : (α → ℕ) → ℕ}
    (dg : DiophFn g) (dh : DiophFn h) : Dioph {v | h v ∈ f (g v)} :=
  dioph_comp2 dg dh (S := fun x y => y ∈ f x) hf

/-! ### Primitive recursion, as a coded sequence -/

/-- The values of a primitive recursion, as a `Part`. -/
private def precPart (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | m + 1 => (precPart f g a m).bind fun i => g (Nat.pair a (Nat.pair m i))

private theorem precPart_eq (f g : ℕ →. ℕ) (a m : ℕ) :
    (Nat.rec (f a) (fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) m : Part ℕ) =
      precPart f g a m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [precPart, ← ih]; rfl

/-- A value of a primitive recursion is the last term of a sequence of
values, each justified by the previous one. -/
private theorem mem_precPart_iff_fun (f g : ℕ →. ℕ) (a : ℕ) : ∀ (m y : ℕ),
    y ∈ precPart f g a m ↔ ∃ h : ℕ → ℕ, h 0 ∈ f a ∧
      (∀ j < m, h (j + 1) ∈ g (Nat.pair a (Nat.pair j (h j)))) ∧ h m = y
  | 0, y => by
    constructor
    · intro hy
      exact ⟨fun _ => y, hy, fun j hj => absurd hj (Nat.not_lt_zero j), rfl⟩
    · rintro ⟨h, h0, -, rfl⟩
      exact h0
  | m + 1, y => by
    rw [precPart, Part.mem_bind_iff]
    constructor
    · rintro ⟨i, hi, hy⟩
      obtain ⟨h, h0, hall, rfl⟩ := (mem_precPart_iff_fun f g a m i).mp hi
      refine ⟨Function.update h (m + 1) y, ?_, fun j hj => ?_, by simp⟩
      · rwa [Function.update_of_ne (by omega)]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hall j hlt
        · rwa [Function.update_self, Function.update_of_ne (by omega)]
    · rintro ⟨h, h0, hall, rfl⟩
      exact ⟨h m, (mem_precPart_iff_fun f g a m (h m)).mpr
        ⟨h, h0, fun j hj => hall j (Nat.lt_succ_of_lt hj), rfl⟩, hall m (Nat.lt_succ_self m)⟩

/-- The same, the sequence being coded by the β function. -/
private theorem mem_precPart_iff (f g : ℕ →. ℕ) (a m y : ℕ) :
    y ∈ precPart f g a m ↔ ∃ s : ℕ, Nat.beta s 0 ∈ f a ∧
      (∀ j < m, Nat.beta s (j + 1) ∈ g (Nat.pair a (Nat.pair j (Nat.beta s j)))) ∧
      Nat.beta s m = y := by
  rw [mem_precPart_iff_fun]
  constructor
  · rintro ⟨h, h0, hall, rfl⟩
    have hb : ∀ j, j ≤ m →
        Nat.beta (Nat.unbeta (List.ofFn fun j : Fin (m + 1) => h j)) j = h j := by
      intro j hj
      have hlen : j < (List.ofFn fun j : Fin (m + 1) => h j).length := by
        rw [List.length_ofFn]; omega
      exact (Nat.beta_unbeta_coe (List.ofFn fun j : Fin (m + 1) => h j) ⟨j, hlen⟩).trans
        (by simp only [Fin.getElem_fin, List.getElem_ofFn])
    refine ⟨Nat.unbeta (List.ofFn fun j : Fin (m + 1) => h j), ?_, fun j hj => ?_, hb m le_rfl⟩
    · rwa [hb 0 (Nat.zero_le m)]
    · rw [hb (j + 1) hj, hb j (Nat.le_of_lt hj)]
      exact hall j hj
  · rintro ⟨s, h0, hall, rfl⟩
    exact ⟨Nat.beta s, h0, hall, rfl⟩

/-! ### The induction -/

/-- **The graph of a partial recursive function is Diophantine.** -/
theorem diophGraph_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) : DiophGraph f := by
  induction hf with
  | zero =>
    have : Dioph {v : Vector3 ℕ 2 | v &1 = 0} := D&1 D= D.0
    refine Dioph.ext this fun v => ?_
    change v &1 = 0 ↔ v &1 ∈ (pure 0 : ℕ →. ℕ) (v &0)
    simp [pure, PFun.pure]
  | succ =>
    have : Dioph {v : Vector3 ℕ 2 | v &1 = v &0 + 1} := D&1 D= D&0 D+ D.1
    refine Dioph.ext this fun v => ?_
    change v &1 = v &0 + 1 ↔ v &1 ∈ ((Nat.succ : ℕ → ℕ) : ℕ →. ℕ) (v &0)
    simp
  | left =>
    have : Dioph {v : Vector3 ℕ 2 | ∃ b : ℕ, Nat.pair (v &1) b = v &0} :=
      (D∃) 2 <| pair_dioph (D&2) (D&0) D= D&1
    refine Dioph.ext this fun v => ?_
    change (∃ b : ℕ, Nat.pair (v &1) b = v &0) ↔
      v &1 ∈ ((fun n : ℕ => n.unpair.1 : ℕ → ℕ) : ℕ →. ℕ) (v &0)
    simp only [PFun.coe_val, Part.mem_some_iff]
    constructor
    · rintro ⟨b, hb⟩
      rw [← hb, Nat.unpair_pair]
    · intro h
      exact ⟨(v &0).unpair.2, by rw [h, Nat.pair_unpair]⟩
  | right =>
    have : Dioph {v : Vector3 ℕ 2 | ∃ a : ℕ, Nat.pair a (v &1) = v &0} :=
      (D∃) 2 <| pair_dioph (D&0) (D&2) D= D&1
    refine Dioph.ext this fun v => ?_
    change (∃ a : ℕ, Nat.pair a (v &1) = v &0) ↔
      v &1 ∈ ((fun n : ℕ => n.unpair.2 : ℕ → ℕ) : ℕ →. ℕ) (v &0)
    simp only [PFun.coe_val, Part.mem_some_iff]
    constructor
    · rintro ⟨a, ha⟩
      rw [← ha, Nat.unpair_pair]
    · intro h
      exact ⟨(v &0).unpair.1, by rw [h, Nat.pair_unpair]⟩
  | @pair f g _ _ ihf ihg =>
    have : Dioph {v : Vector3 ℕ 2 | ∃ a b : ℕ, a ∈ f (v &0) ∧ b ∈ g (v &0) ∧
        Nat.pair a b = v &1} :=
      (D∃) 2 <| (D∃) 3 <| ihf.comp (D&2) (D&1) D∧ ihg.comp (D&2) (D&0) D∧
        pair_dioph (D&1) (D&0) D= D&3
    refine Dioph.ext this fun v => ?_
    change (∃ a b : ℕ, a ∈ f (v &0) ∧ b ∈ g (v &0) ∧ Nat.pair a b = v &1) ↔
      v &1 ∈ Nat.pair <$> f (v &0) <*> g (v &0)
    simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      exact ⟨Nat.pair a, ⟨a, ha, rfl⟩, b, hb, hab⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩
      exact ⟨a, b, ha, hb, hab⟩
  | @comp f g _ _ ihf ihg =>
    have : Dioph {v : Vector3 ℕ 2 | ∃ z : ℕ, z ∈ g (v &0) ∧ v &1 ∈ f z} :=
      (D∃) 2 <| ihg.comp (D&1) (D&0) D∧ ihf.comp (D&0) (D&2)
    refine Dioph.ext this fun v => ?_
    change (∃ z : ℕ, z ∈ g (v &0) ∧ v &1 ∈ f z) ↔ v &1 ∈ (g (v &0)).bind f
    exact Part.mem_bind_iff.symm
  | @prec f g _ _ ihf ihg =>
    have hall : Dioph {v : Vector3 ℕ 5 | ∀ j < v &1,
        Nat.beta (v &0) (j + 1) ∈ g (Nat.pair (v &2) (Nat.pair j (Nat.beta (v &0) j)))} :=
      forall_lt_dioph
        (S := {w : Vector3 ℕ 6 | Nat.beta (w &1) (w &0 + 1) ∈
          g (Nat.pair (w &3) (Nat.pair (w &0) (Nat.beta (w &1) (w &0))))})
        (ihg.comp (pair_dioph (D&3) (pair_dioph (D&0) (beta_dioph (D&1) (D&0))))
          (beta_dioph (D&1) (D&0 D+ D.1))) (D&1)
    have : Dioph {v : Vector3 ℕ 2 | ∃ a m s : ℕ, Nat.pair a m = v &0 ∧ Nat.beta s 0 ∈ f a ∧
        (∀ j < m, Nat.beta s (j + 1) ∈ g (Nat.pair a (Nat.pair j (Nat.beta s j)))) ∧
        Nat.beta s m = v &1} :=
      (D∃) 2 <| (D∃) 3 <| (D∃) 4 <| pair_dioph (D&2) (D&1) D= D&3 D∧
        ihf.comp (D&2) (beta_dioph (D&0) (D.0)) D∧ hall D∧ beta_dioph (D&0) (D&1) D= D&4
    refine Dioph.ext this fun v => ?_
    change _ ↔ v &1 ∈ Nat.unpaired (fun a n => (Nat.rec (f a)
      (fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) n : Part ℕ)) (v &0)
    rw [Nat.unpaired, precPart_eq, mem_precPart_iff]
    constructor
    · rintro ⟨a, m, s, hn, h⟩
      rw [← hn, Nat.unpair_pair]
      exact ⟨s, h⟩
    · rintro ⟨s, h⟩
      exact ⟨_, _, s, Nat.pair_unpair _, h⟩
  | @rfind f _ ihf =>
    have hall : Dioph {v : Vector3 ℕ 2 | ∀ m < v &1, ∃ z : ℕ, z + 1 ∈ f (Nat.pair (v &0) m)} :=
      forall_lt_dioph (S := {w : Vector3 ℕ 3 | ∃ z : ℕ, z + 1 ∈ f (Nat.pair (w &1) (w &0))})
        ((D∃) 3 <| ihf.comp (pair_dioph (D&2) (D&1)) (D&0 D+ D.1)) (D&1)
    have : Dioph {v : Vector3 ℕ 2 | 0 ∈ f (Nat.pair (v &0) (v &1)) ∧
        ∀ m < v &1, ∃ z : ℕ, z + 1 ∈ f (Nat.pair (v &0) m)} :=
      ihf.comp (pair_dioph (D&0) (D&1)) (D.0) D∧ hall
    refine Dioph.ext this fun v => ?_
    change _ ↔ v &1 ∈ Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) n)
    refine Iff.trans ?_ Nat.mem_rfind.symm
    change (0 ∈ f (Nat.pair (v &0) (v &1)) ∧
        ∀ m < v &1, ∃ z : ℕ, z + 1 ∈ f (Nat.pair (v &0) m)) ↔
      (true ∈ (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) (v &1))) ∧
        ∀ {m : ℕ}, m < v &1 → false ∈ (fun m => decide (m = 0)) <$> f (Nat.pair (v &0) m)
    simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h0, hall⟩
      refine ⟨⟨0, h0, rfl⟩, fun {m} hm => ?_⟩
      obtain ⟨z, hz⟩ := hall m hm
      exact ⟨z + 1, hz, Nat.succ_ne_zero z⟩
    · rintro ⟨⟨z, hz, rfl⟩, hall⟩
      refine ⟨hz, fun m hm => ?_⟩
      obtain ⟨z, hz, hne⟩ := hall hm
      obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact ⟨z', hz⟩

/-- The same, for Mathlib's `Partrec` on the natural numbers. -/
theorem diophGraph_of_partrec' {f : ℕ →. ℕ} (hf : Partrec f) : DiophGraph f :=
  diophGraph_of_partrec (Partrec.nat_iff.mp hf)

/-- **Every recursively enumerable set of natural numbers is Diophantine**:
the theorem of Davis, Putnam, Robinson and Matiyasevich. -/
theorem rePred_dioph {p : ℕ → Prop} (hp : REPred p) : Dioph {v : Vector3 ℕ 1 | p (v &0)} := by
  have hpart : Partrec fun n : ℕ =>
      (Part.assert (p n) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    hp.map (Computable.const (0 : ℕ)).to₂
  have hg := diophGraph_of_partrec' hpart
  have : Dioph {v : Vector3 ℕ 1 | ∃ y : ℕ,
      y ∈ (Part.assert (p (v &0)) fun _ => Part.some ()).map fun _ => (0 : ℕ)} :=
    (D∃) 1 <| hg.comp (D&1) (D&0)
  refine Dioph.ext this fun v => ?_
  change (∃ y : ℕ, y ∈ (Part.assert (p (v &0)) fun _ => Part.some ()).map fun _ => (0 : ℕ)) ↔
    p (v &0)
  simp [Part.mem_map_iff, Part.mem_assert_iff]

end DescriptiveComplexity
