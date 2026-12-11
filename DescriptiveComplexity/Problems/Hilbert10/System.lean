/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Diophantine.BoundedForall
public import Mathlib.Basic.Finite.Sum

/-!
# A Diophantine set, as a system of elementary equations

The syntactic half of the reduction to
`DescriptiveComplexity.HILBERT10`: a Diophantine set in Mathlib's sense – the
projection of the zero set of a polynomial *function* – is the projection of
the solution set of a finite system of equations of the three shapes
`x = 1`, `x + y = z`, `x * y = z`
(`DescriptiveComplexity.Hilbert10.dioph_system`).

The system is a straight-line program evaluating the polynomial. An integer
value is carried as a difference of two natural numbers, so that subtraction
and multiplication are additions and multiplications of unknowns; every
intermediate value gets an unknown of its own, determined by the ones before
it (`DescriptiveComplexity.Hilbert10.Ext`, a system whose auxiliary unknowns are
functions of the others), and the equation `p = 0` is the last line: the two
halves of the value are equal.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Hilbert10

/-! ### Elementary equations -/

/-- An elementary Diophantine equation over unknowns in `V`. -/
inductive DCon (V : Type) : Type
  /-- The equation `a = 1`. -/
  | one (a : V)
  /-- The equation `a + b = c`. -/
  | add (a b c : V)
  /-- The equation `a * b = c`. -/
  | mul (a b c : V)

namespace DCon

variable {V W : Type}

/-- An assignment satisfies an equation. -/
def Sat (ν : V → ℕ) : DCon V → Prop
  | one a => ν a = 1
  | add a b c => ν a + ν b = ν c
  | mul a b c => ν a * ν b = ν c

/-- Renaming the unknowns of an equation. -/
def map (f : V → W) : DCon V → DCon W
  | one a => one (f a)
  | add a b c => add (f a) (f b) (f c)
  | mul a b c => mul (f a) (f b) (f c)

theorem sat_map (f : V → W) (ν : W → ℕ) (c : DCon V) : (c.map f).Sat ν ↔ c.Sat (ν ∘ f) := by
  cases c <;> rfl

end DCon

section Systems

variable {V W : Type}

/-- An assignment satisfies every equation of a system. -/
def SysSat (cs : Set (DCon V)) (ν : V → ℕ) : Prop := ∀ c ∈ cs, c.Sat ν

theorem sysSat_image (f : V → W) (cs : Set (DCon V)) (ν : W → ℕ) :
    SysSat (DCon.map f '' cs) ν ↔ SysSat cs (ν ∘ f) := by
  simp [SysSat, DCon.sat_map]

theorem sysSat_union (cs cs' : Set (DCon V)) (ν : V → ℕ) :
    SysSat (cs ∪ cs') ν ↔ SysSat cs ν ∧ SysSat cs' ν := by
  simp [SysSat, or_imp, forall_and]

theorem sysSat_singleton (c : DCon V) (ν : V → ℕ) : SysSat {c} ν ↔ c.Sat ν := by
  simp [SysSat]

end Systems

/-! ### Systems whose auxiliary unknowns are determined -/

/-- **A straight-line system** over the unknowns `γ`: finitely many auxiliary
unknowns `W` and equations that have, for every value of the unknowns `γ`,
exactly one solution in the auxiliary ones. -/
structure Ext (γ : Type) : Type 1 where
  /-- The auxiliary unknowns. -/
  W : Type
  /-- There are finitely many of them. -/
  fin : Finite W
  /-- The equations. -/
  cs : Set (DCon (γ ⊕ W))
  /-- The values of the auxiliary unknowns. -/
  val : (γ → ℕ) → W → ℕ
  /-- The values solve the system. -/
  total : ∀ x, SysSat cs (Sum.elim x (val x))
  /-- Nothing else does. -/
  uniq : ∀ x w, SysSat cs (Sum.elim x w) → w = val x

namespace Ext

variable {γ : Type}

/-- The value of every unknown, given the main ones. -/
def ν (E : Ext γ) (x : γ → ℕ) : γ ⊕ E.W → ℕ := Sum.elim x (E.val x)

/-- The system with no equation. -/
def empty : Ext γ where
  W := Empty
  fin := inferInstance
  cs := ∅
  val _ := Empty.elim
  total _ := fun _ h => absurd h (Set.notMem_empty _)
  uniq _ _ _ := funext fun e => e.elim

/-- Where the new equation of `DescriptiveComplexity.Hilbert10.Ext.snoc` reads its
unknowns. -/
def assoc (W : Type) : (γ ⊕ W) ⊕ Unit → γ ⊕ (W ⊕ Unit) :=
  Sum.elim (Sum.map id Sum.inl) fun u => Sum.inr (Sum.inr u)

/-- **One more line**: a new auxiliary unknown, and an equation determining it
from the unknowns already there. -/
def snoc (E : Ext γ) (c : DCon ((γ ⊕ E.W) ⊕ Unit)) (f : (γ ⊕ E.W → ℕ) → ℕ)
    (h : ∀ (ν : γ ⊕ E.W → ℕ) (n : ℕ), c.Sat (Sum.elim ν fun _ => n) ↔ n = f ν) : Ext γ where
  W := E.W ⊕ Unit
  fin := by have := E.fin; infer_instance
  cs := DCon.map (Sum.map id Sum.inl) '' E.cs ∪ {c.map (assoc E.W)}
  val x := Sum.elim (E.val x) fun _ => f (E.ν x)
  total x := by
    rw [sysSat_union, sysSat_image, sysSat_singleton, DCon.sat_map]
    have e1 : Sum.elim x (Sum.elim (E.val x) fun _ : Unit => f (E.ν x)) ∘ Sum.map id Sum.inl =
        Sum.elim x (E.val x) := by
      funext s; rcases s with a | b <;> rfl
    have e2 : Sum.elim x (Sum.elim (E.val x) fun _ : Unit => f (E.ν x)) ∘ assoc E.W =
        Sum.elim (E.ν x) fun _ => f (E.ν x) := by
      funext s; rcases s with (a | b) | u <;> rfl
    rw [e1, e2]
    exact ⟨E.total x, (h _ _).mpr rfl⟩
  uniq x w hw := by
    rw [sysSat_union, sysSat_image, sysSat_singleton, DCon.sat_map] at hw
    have e1 : Sum.elim x w ∘ Sum.map id (Sum.inl : E.W → E.W ⊕ Unit) =
        Sum.elim x (w ∘ Sum.inl) := by
      funext s; rcases s with a | b <;> rfl
    have e2 : Sum.elim x w ∘ assoc E.W =
        Sum.elim (Sum.elim x (w ∘ Sum.inl)) fun _ => w (Sum.inr ()) := by
      funext s; rcases s with (a | b) | u <;> rfl
    rw [e1, e2] at hw
    have h1 := E.uniq x _ hw.1
    have h2 := (h _ _).mp hw.2
    funext s
    rcases s with b | u
    · exact congrFun h1 b
    · cases u
      rw [h2, h1]
      rfl

/-- One more line, in the form the constructions use it: the old unknowns keep
their values, and the new one has the value the line computes. -/
theorem exists_gate (E : Ext γ) (c : DCon ((γ ⊕ E.W) ⊕ Unit)) (f : (γ ⊕ E.W → ℕ) → ℕ)
    (h : ∀ (ν : γ ⊕ E.W → ℕ) (n : ℕ), c.Sat (Sum.elim ν fun _ => n) ↔ n = f ν) :
    ∃ (E' : Ext γ) (ι : γ ⊕ E.W → γ ⊕ E'.W) (n : γ ⊕ E'.W),
      (∀ x v, E'.ν x (ι v) = E.ν x v) ∧ ∀ x, E'.ν x n = f (E.ν x) :=
  ⟨E.snoc c f h, Sum.map id Sum.inl, Sum.inr (Sum.inr ()),
    fun x v => by rcases v with a | b <;> rfl, fun _ => rfl⟩

/-- A line computing `0`. -/
theorem exists_zero (E : Ext γ) :
    ∃ (E' : Ext γ) (ι : γ ⊕ E.W → γ ⊕ E'.W) (n : γ ⊕ E'.W),
      (∀ x v, E'.ν x (ι v) = E.ν x v) ∧ ∀ x, E'.ν x n = 0 :=
  E.exists_gate (.add (Sum.inr ()) (Sum.inr ()) (Sum.inr ())) (fun _ => 0) fun ν n => by
    change n + n = n ↔ n = 0
    omega

/-- A line computing `1`. -/
theorem exists_one (E : Ext γ) :
    ∃ (E' : Ext γ) (ι : γ ⊕ E.W → γ ⊕ E'.W) (n : γ ⊕ E'.W),
      (∀ x v, E'.ν x (ι v) = E.ν x v) ∧ ∀ x, E'.ν x n = 1 :=
  E.exists_gate (.one (Sum.inr ())) (fun _ => 1) fun _ _ => Iff.rfl

/-- A line computing a sum. -/
theorem exists_add (E : Ext γ) (a b : γ ⊕ E.W) :
    ∃ (E' : Ext γ) (ι : γ ⊕ E.W → γ ⊕ E'.W) (n : γ ⊕ E'.W),
      (∀ x v, E'.ν x (ι v) = E.ν x v) ∧ ∀ x, E'.ν x n = E.ν x a + E.ν x b :=
  E.exists_gate (.add (Sum.inl a) (Sum.inl b) (Sum.inr ())) (fun ν => ν a + ν b) fun ν n => by
    change ν a + ν b = n ↔ n = ν a + ν b
    exact eq_comm

/-- A line computing a product. -/
theorem exists_mul (E : Ext γ) (a b : γ ⊕ E.W) :
    ∃ (E' : Ext γ) (ι : γ ⊕ E.W → γ ⊕ E'.W) (n : γ ⊕ E'.W),
      (∀ x v, E'.ν x (ι v) = E.ν x v) ∧ ∀ x, E'.ν x n = E.ν x a * E.ν x b :=
  E.exists_gate (.mul (Sum.inl a) (Sum.inl b) (Sum.inr ())) (fun ν => ν a * ν b) fun ν n => by
    change ν a * ν b = n ↔ n = ν a * ν b
    exact eq_comm

/-- Two systems side by side. -/
def merge (E₁ E₂ : Ext γ) : Ext γ where
  W := E₁.W ⊕ E₂.W
  fin := by have := E₁.fin; have := E₂.fin; infer_instance
  cs := DCon.map (Sum.map id Sum.inl) '' E₁.cs ∪ DCon.map (Sum.map id Sum.inr) '' E₂.cs
  val x := Sum.elim (E₁.val x) (E₂.val x)
  total x := by
    rw [sysSat_union, sysSat_image, sysSat_image]
    have e1 : Sum.elim x (Sum.elim (E₁.val x) (E₂.val x)) ∘ Sum.map id Sum.inl =
        Sum.elim x (E₁.val x) := by
      funext s; rcases s with a | b <;> rfl
    have e2 : Sum.elim x (Sum.elim (E₁.val x) (E₂.val x)) ∘ Sum.map id Sum.inr =
        Sum.elim x (E₂.val x) := by
      funext s; rcases s with a | b <;> rfl
    rw [e1, e2]
    exact ⟨E₁.total x, E₂.total x⟩
  uniq x w hw := by
    rw [sysSat_union, sysSat_image, sysSat_image] at hw
    have e1 : Sum.elim x w ∘ Sum.map id Sum.inl = Sum.elim x (w ∘ Sum.inl) := by
      funext s; rcases s with a | b <;> rfl
    have e2 : Sum.elim x w ∘ Sum.map id Sum.inr = Sum.elim x (w ∘ Sum.inr) := by
      funext s; rcases s with a | b <;> rfl
    rw [e1, e2] at hw
    have h1 := E₁.uniq x _ hw.1
    have h2 := E₂.uniq x _ hw.2
    funext s
    rcases s with b | b
    · exact congrFun h1 b
    · exact congrFun h2 b

theorem exists_merge (E₁ E₂ : Ext γ) :
    ∃ (E' : Ext γ) (ι₁ : γ ⊕ E₁.W → γ ⊕ E'.W) (ι₂ : γ ⊕ E₂.W → γ ⊕ E'.W),
      (∀ x v, E'.ν x (ι₁ v) = E₁.ν x v) ∧ ∀ x v, E'.ν x (ι₂ v) = E₂.ν x v :=
  ⟨E₁.merge E₂, Sum.map id Sum.inl, Sum.map id Sum.inr,
    fun x v => by rcases v with a | b <;> rfl, fun x v => by rcases v with a | b <;> rfl⟩

end Ext

/-! ### Evaluating a polynomial -/

/-- A straight-line system computes the integer-valued function `p`, as the
difference of two of its unknowns. -/
def PolySys {γ : Type} (p : (γ → ℕ) → ℤ) : Prop :=
  ∃ (E : Ext γ) (pos neg : γ ⊕ E.W), ∀ x, ((E.ν x pos : ℕ) : ℤ) - (E.ν x neg : ℕ) = p x

section PolySys

variable {γ : Type}

private theorem polySys_proj (i : γ) : PolySys fun x : γ → ℕ => (x i : ℤ) := by
  obtain ⟨E, ι, z, hι, hz⟩ := (Ext.empty (γ := γ)).exists_zero
  refine ⟨E, ι (Sum.inl i), z, fun x => ?_⟩
  rw [hι, hz]
  simp [Ext.ν]

private theorem polySys_zero : PolySys fun _ : γ → ℕ => (0 : ℤ) := by
  obtain ⟨E, ι, z, hι, hz⟩ := (Ext.empty (γ := γ)).exists_zero
  exact ⟨E, z, z, fun x => by simp⟩

private theorem polySys_succ {p : (γ → ℕ) → ℤ} (hp : PolySys p) :
    PolySys fun x => p x + 1 := by
  obtain ⟨E, pos, neg, h⟩ := hp
  obtain ⟨E1, ι1, o, h1, ho⟩ := E.exists_one
  obtain ⟨E2, ι2, s, h2, hs⟩ := E1.exists_add (ι1 pos) o
  refine ⟨E2, s, ι2 (ι1 neg), fun x => ?_⟩
  change _ = p x + 1
  rw [hs, h2, h1, h1, ho, ← h x]
  push_cast
  ring

private theorem polySys_sub {p q : (γ → ℕ) → ℤ} (hp : PolySys p) (hq : PolySys q) :
    PolySys fun x => p x - q x := by
  obtain ⟨Ef, pf, nf, hf⟩ := hp
  obtain ⟨Eg, pg, ng, hg⟩ := hq
  obtain ⟨E0, ιl, ιr, hl, hr⟩ := Ef.exists_merge Eg
  obtain ⟨E1, ι1, n1, h1, hn1⟩ := E0.exists_add (ιl pf) (ιr ng)
  obtain ⟨E2, ι2, n2, h2, hn2⟩ := E1.exists_add (ι1 (ιl nf)) (ι1 (ιr pg))
  refine ⟨E2, ι2 n1, n2, fun x => ?_⟩
  change _ = p x - q x
  rw [h2, hn1, hn2, h1, h1, hl, hl, hr, hr, ← hf x, ← hg x]
  push_cast
  ring

private theorem polySys_mul {p q : (γ → ℕ) → ℤ} (hp : PolySys p) (hq : PolySys q) :
    PolySys fun x => p x * q x := by
  obtain ⟨Ef, pf, nf, hf⟩ := hp
  obtain ⟨Eg, pg, ng, hg⟩ := hq
  obtain ⟨E0, ιl, ιr, hl, hr⟩ := Ef.exists_merge Eg
  obtain ⟨E1, ι1, m1, h1, hm1⟩ := E0.exists_mul (ιl pf) (ιr pg)
  obtain ⟨E2, ι2, m2, h2, hm2⟩ := E1.exists_mul (ι1 (ιl nf)) (ι1 (ιr ng))
  obtain ⟨E3, ι3, m3, h3, hm3⟩ := E2.exists_mul (ι2 (ι1 (ιl pf))) (ι2 (ι1 (ιr ng)))
  obtain ⟨E4, ι4, m4, h4, hm4⟩ := E3.exists_mul (ι3 (ι2 (ι1 (ιl nf)))) (ι3 (ι2 (ι1 (ιr pg))))
  obtain ⟨E5, ι5, s1, h5, hs1⟩ := E4.exists_add (ι4 (ι3 (ι2 m1))) (ι4 (ι3 m2))
  obtain ⟨E6, ι6, s2, h6, hs2⟩ := E5.exists_add (ι5 (ι4 m3)) (ι5 m4)
  refine ⟨E6, ι6 s1, s2, fun x => ?_⟩
  change _ = p x * q x
  simp only [h6, hs1, hs2, h5, h4, h3, h2, h1, hm1, hm2, hm3, hm4, hl, hr, ← hf x, ← hg x]
  push_cast
  ring

/-- **A polynomial is computed by a straight-line system.** -/
theorem polySys_poly (p : Poly γ) : PolySys p := by
  induction p using Poly.induction with
  | H1 i => exact polySys_proj i
  | H2 n =>
    have hnat : ∀ k : ℕ, PolySys fun _ : γ → ℕ => (k : ℤ) := by
      intro k
      induction k with
      | zero => exact polySys_zero
      | succ k ih => simpa using polySys_succ ih
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k
    · have h0 : PolySys fun _ : γ → ℕ => (0 : ℤ) - (k : ℤ) := polySys_sub polySys_zero (hnat k)
      have e : (fun _ : γ → ℕ => (0 : ℤ) - (k : ℤ)) = ⇑(Poly.const (-(k : ℤ)) : Poly γ) :=
        funext fun x => by simp
      exact e ▸ h0
  | H3 f g hf hg => exact polySys_sub hf hg
  | H4 f g hf hg => exact polySys_mul hf hg

end PolySys

/-! ### A Diophantine set, as a system -/

/-- **A Diophantine set is the projection of the solutions of a finite system
of elementary equations**: `v ∈ S` exactly when the equations `cs`, over the
unknowns `α` and finitely many auxiliary ones, have a solution extending `v`. -/
theorem dioph_system {α : Type} {S : Set (α → ℕ)} (h : Dioph S) :
    ∃ (W : Type) (_ : Finite W) (cs : Set (DCon (α ⊕ W))),
      ∀ v, v ∈ S ↔ ∃ w : W → ℕ, SysSat cs (Sum.elim v w) := by
  obtain ⟨β, hβ, p, hp⟩ := dioph_finite_dummies h
  obtain ⟨E0, pos, neg, hE⟩ := polySys_poly p
  obtain ⟨E, ι, z, hι, hz⟩ := E0.exists_zero
  let ρ : (α ⊕ β) ⊕ E.W → α ⊕ (β ⊕ E.W) :=
    Sum.elim (Sum.map id Sum.inl) fun w => Sum.inr (Sum.inr w)
  have hρ : ∀ (v : α → ℕ) (w : β ⊕ E.W → ℕ),
      Sum.elim v w ∘ ρ = Sum.elim (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    intro v w
    funext s
    rcases s with (a | b) | u <;> rfl
  have := E.fin
  refine ⟨β ⊕ E.W, inferInstance,
    DCon.map ρ '' (E.cs ∪ {DCon.add (ι neg) z (ι pos)}), fun v => ?_⟩
  rw [hp v]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Sum.elim t (E.val (Sum.elim v t)), ?_⟩
    rw [sysSat_image, hρ, sysSat_union, sysSat_singleton]
    refine ⟨E.total _, ?_⟩
    change E.ν (Sum.elim v t) (ι neg) + E.ν (Sum.elim v t) z = E.ν (Sum.elim v t) (ι pos)
    have := hE (Sum.elim v t)
    rw [hι, hι, hz]
    omega
  · rintro ⟨w, hw⟩
    rw [sysSat_image, hρ, sysSat_union, sysSat_singleton] at hw
    refine ⟨w ∘ Sum.inl, ?_⟩
    have hval := E.uniq _ _ hw.1
    have h2 := hw.2
    rw [hval] at h2
    change E.ν (Sum.elim v (w ∘ Sum.inl)) (ι neg) + E.ν (Sum.elim v (w ∘ Sum.inl)) z =
      E.ν (Sum.elim v (w ∘ Sum.inl)) (ι pos) at h2
    have := hE (Sum.elim v (w ∘ Sum.inl))
    rw [hι, hι, hz] at h2
    omega

end Hilbert10

end DescriptiveComplexity
