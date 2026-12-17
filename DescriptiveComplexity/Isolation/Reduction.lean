/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Formulas
public import DescriptiveComplexity.Problems.MinUniqueReach
public import Mathlib.Data.Nat.Log
import all DescriptiveComplexity.OrderWalk

/-!
# REACH reduces to MIN-UNIQUE REACH

The reduction of [Hoza 2026][hoza2026nl], as a logarithmic-space reduction in
logical form: the graph of `DescriptiveComplexity.Isolation.Gadget`, one copy
for each tuple of seeds, drawn by formulas that read `BIT`.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

open FirstOrder Language Structure MinUnique Gadget

/-! ### The predicates the formulas say -/

/-- The dimension: one coordinate for each coordinate of a vertex. -/
noncomputable def D : ℕ := Nat.card (Ix 26)

/-- The coordinates of a vertex, numbered. -/
noncomputable def ixE : Ix 26 ≃ Fin D := Finite.equivFin (Ix 26)

/-- The variable of a coordinate of the vertex on one side of a relation. -/
noncomputable def nm {n : ℕ} (s : Fin n) (ix : Ix 26) : Fin n × Fin D := (s, ixE ix)

/-- **The universe is large**: the size from which the counting of the
isolation theorem goes through. -/
def Big (e : Env) : Prop := 9 ≤ Nat.card e.A

/-- The rank of `m` is the number of bits of a block: the universe has more
than `2 ^ rank m` elements, and at most twice as many. -/
def IsMu (e : Env) (m : e.A) : Prop :=
  2 ^ orank m < Nat.card e.A ∧ Nat.card e.A ≤ 2 ^ (orank m + 1)

/-- Some marked source reaches a marked target in at most seven steps: what
reachability is in a universe that is not large. -/
def Reach7 (e : Env) : Prop :=
  ∃ p : Fin 8 → e.A, SGSource (p 0) ∧ SGTarget (p 7) ∧
    ∀ i : Fin 7, SGEdge (p i.castSucc) (p i.succ) ∨ p i.succ = p i.castSucc

/-- **The edges**: those of the graph, in a large universe, and none
otherwise. -/
def EdgeP (t₁ t₂ : Tag 26) (e : Env) (v : Fin 2 × Fin D → e.A) : Prop :=
  Big e ∧ ∃ z m : e.A, (∀ a : e.A, z ≤ a) ∧ IsMu e m ∧
    GE (orank m) z SGEdge (t₁, fun ix => v (nm 0 ix)) (t₂, fun ix => v (nm 1 ix))

/-- **The marked sources**: in a large universe, the entries of the marked
sources in the first layer; otherwise every vertex, if a marked source reaches
a marked target. -/
def SrcP (t : Tag 26) (e : Env) (v : Fin 1 × Fin D → e.A) : Prop :=
  (Big e ∧ ∃ z : e.A, (∀ a : e.A, z ≤ a) ∧ SGSource (v (nm 0 .v)) ∧
      (t, fun ix => v (nm 0 ix)) =
        (Tag.par 0 0 false, put (fun ix => v (nm 0 ix)) (v (nm 0 .v)) z z z z fun _ => z)) ∨
    (¬Big e ∧ Reach7 e)

/-- **The marked targets**: in a large universe, the vertices of the chain of
a marked target; otherwise every vertex. -/
def TgtP (_ : Tag 26) (e : Env) (v : Fin 1 × Fin D → e.A) : Prop :=
  Big e → SGTarget (v (nm 0 .v))

/-! ### They are definable -/

section Definable

variable {α : Type}

theorem dfn_big : Dfn (α := α) fun e _ => Big e := by
  refine Dfn.congr (Q := fun e _ => ∃ c : Fin 9 → e.A, ∀ i j, i ≠ j → ¬c i = c j) ?_
    fun e v => ?_
  · refine Dfn.exT ?_
    exact Dfn.fall fun i => Dfn.fall fun j =>
      Dfn.imp (Dfn.const _) (Dfn.not (Dfn.eq (Sum.inr i) (Sum.inr j)))
  · constructor
    · intro h
      obtain ⟨a⟩ := e.ne
      refine ⟨fun i => el a i.val, fun i j hij heq => hij (Fin.ext ?_)⟩
      have h9 : ∀ i : Fin 9, i.val < Nat.card e.A := fun i => lt_of_lt_of_le i.isLt h
      have := congrArg orank heq
      rwa [orank_el (h9 i), orank_el (h9 j)] at this
    · rintro ⟨c, hc⟩
      have hinj : Function.Injective c := fun i j h => by_contra fun hij => hc i j hij h
      have := Nat.card_le_card_of_injective c hinj
      rwa [Nat.card_fin] at this

/-- The universe has at most `2 ^ rank y` elements. -/
theorem dfn_cardLePow (y : α) :
    Dfn fun e (v : α → e.A) => Nat.card e.A ≤ 2 ^ orank (v y) := by
  refine Dfn.congr (Q := fun e v => ∀ t : e.A, (∀ a : e.A, a ≤ t) → orank t < 2 ^ orank (v y))
    ?_ fun e v => ?_
  · exact Dfn.all (Dfn.imp (Dfn.isTop (Sum.inr ())) (Dfn.ltPow (Sum.inr ()) (Sum.inl y)))
  · constructor
    · intro h t ht
      rw [orank_isTop ht]
      exact Nat.sub_one_lt_of_le Nat.card_pos h
    · intro h
      obtain ⟨t, ht⟩ := Finite.exists_max (id : e.A → e.A)
      have ht' : ∀ a : e.A, a ≤ t := ht
      have := h t ht'
      rw [orank_isTop ht'] at this
      exact Nat.le_of_pred_lt this

theorem dfn_isMu (m : α) : Dfn fun e (v : α → e.A) => IsMu e (v m) := by
  refine Dfn.congr (Q := fun e v => ¬Nat.card e.A ≤ 2 ^ orank (v m) ∧
    ∀ m' : e.A, v m ⋖ m' → Nat.card e.A ≤ 2 ^ orank m') ?_ fun e v => ?_
  · exact Dfn.and (Dfn.not (dfn_cardLePow m))
      (Dfn.all (Dfn.imp (Dfn.covBy (Sum.inl m) (Sum.inr ())) (dfn_cardLePow (Sum.inr ()))))
  · refine and_congr not_le.symm ⟨fun h m' hm' => ?_, fun h => ?_⟩
    · rw [orank_covBy hm']
      exact h
    · by_cases htop : ∀ z : e.A, z ≤ v m
      · rw [orank_isTop htop, Nat.sub_add_cancel Nat.card_pos]
        exact le_of_lt Nat.lt_two_pow_self
      · obtain ⟨m', hm'⟩ := exists_covBy_of_not_top htop
        rw [← orank_covBy hm']
        exact h m' hm'

theorem dfn_reach7 : Dfn (α := α) fun e _ => Reach7 e := by
  refine Dfn.exT (Q := fun e _ p => SGSource (p 0) ∧ SGTarget (p 7) ∧
    ∀ i : Fin 7, SGEdge (p i.castSucc) (p i.succ) ∨ p i.succ = p i.castSucc) ?_
  exact Dfn.and (Dfn.source (Sum.inr 0)) (Dfn.and (Dfn.target (Sum.inr 7))
    (Dfn.fall fun i => Dfn.or (Dfn.edge (Sum.inr i.castSucc) (Sum.inr i.succ))
      (Dfn.eq (Sum.inr i.succ) (Sum.inr i.castSucc))))

theorem dfn_edgeP (t₁ t₂ : Tag 26) : Dfn (EdgeP t₁ t₂) := by
  unfold EdgeP
  refine Dfn.and dfn_big ?_
  refine Dfn.ex ?_
  refine Dfn.ex ?_
  exact Dfn.and (Dfn.isBot (Sum.inl (Sum.inr ()))) (Dfn.and (dfn_isMu (Sum.inr ()))
    (dfn_ge (Sum.inr ()) (Sum.inl (Sum.inr ())) (fun ix => Sum.inl (Sum.inl (nm 0 ix)))
      (fun ix => Sum.inl (Sum.inl (nm 1 ix))) t₁ t₂))

theorem dfn_srcP (t : Tag 26) : Dfn (SrcP t) := by
  unfold SrcP
  refine Dfn.or (Dfn.and dfn_big ?_) (Dfn.and (Dfn.not dfn_big) dfn_reach7)
  refine Dfn.ex ?_
  refine Dfn.and (Dfn.isBot (Sum.inr ())) (Dfn.and (Dfn.source (Sum.inl (nm 0 .v))) ?_)
  refine Dfn.pairEq (Dfn.const _) ?_
  exact Dfn.putEq (fun ix => Sum.inl (nm 0 ix)) (fun ix => Sum.inl (nm 0 ix))
    (Sum.inl (nm 0 .v)) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) (Sum.inr ()) fun _ => Sum.inr ()

theorem dfn_tgtP (t : Tag 26) : Dfn (TgtP t) :=
  Dfn.imp dfn_big (Dfn.target _)

end Definable

/-! ### The interpretation -/

/-- **The interpretation**: a vertex is a place and a tuple, and the formulas
are those the definability of the edges and of the marks gives. -/
noncomputable def muInterp : RelFOInterpretation LX Language.stGraph (Tag 26) D where
  relFormula {n} R :=
    match n, R with
    | _, .edge => fun t => (dfn_edgeP (t 0) (t 1)).choose
    | _, .source => fun t => (dfn_srcP (t 0)).choose
    | _, .target => fun t => (dfn_tgtP (t 0)).choose
  domFormula _ := ⊤

/-- The interpretation, with the walk it reads. -/
noncomputable abbrev muTC :
    TCInterpretation (Language.stGraph.sum Language.order) Language.stGraph (Tag 26) D :=
  ⟨bfam.det, muInterp⟩

/-! ### Correctness -/

section Correct

/-- Marked reachability travels along a bijection that respects the graph and
the marks. -/
theorem good_map {V W : Type} (e : V ≃ W) {E : V → V → Prop} {E' : W → W → Prop}
    {S T : V → Prop} {S' T' : W → Prop} (hE : ∀ a b, E a b ↔ E' (e a) (e b))
    (hS : ∀ a, S a ↔ S' (e a)) (hT : ∀ a, T a ↔ T' (e a)) (s : V) :
    Good E S T s ↔ Good E' S' T' (e s) := by
  refine and_congr (hS s) (and_congr (minUniqueFrom_map e hE).symm ⟨?_, ?_⟩)
  · rintro ⟨t, ht, hr⟩
    exact ⟨e t, (hT t).mp ht, (reach_map e hE).mpr hr⟩
  · rintro ⟨t, ht, hr⟩
    refine ⟨e.symm t, (hT _).mpr ?_, (reach_map e hE).mp ?_⟩
    · rwa [e.apply_symm_apply]
    · rwa [e.apply_symm_apply]

variable (A : Type) [Language.stGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The vertex of the graph an element of the interpreted structure is. -/
noncomputable def toGV (u : muTC.Map A) : GV A 26 := (u.val.1, fun ix => u.val.2 (ixE ix))

/-- The interpreted structure is the set of vertices of the graph. -/
noncomputable def eqv : muTC.Map A ≃ GV A 26 where
  toFun := toGV A
  invFun w := ⟨(w.1, fun d => w.2 (ixE.symm d)), by
    let := muTC.expStructure A
    exact Formula.realize_top.mpr trivial⟩
  left_inv u := Subtype.ext (Prod.ext rfl (funext fun d => by
    change u.val.2 (ixE (ixE.symm d)) = u.val.2 d
    rw [Equiv.apply_symm_apply]))
  right_inv w := Prod.ext rfl (funext fun ix => by
    change w.2 (ixE.symm (ixE ix)) = w.2 ix
    rw [Equiv.symm_apply_apply])

variable {A}

theorem sgEdge_iff (u w : muTC.Map A) :
    SGEdge u w ↔ EdgeP u.val.1 w.val.1 ⟨A⟩ (fun p => (![u, w] p.1).val.2 p.2) :=
  (dfn_edgeP u.val.1 w.val.1).choose_spec ⟨A⟩ _

theorem sgSource_iff (u : muTC.Map A) :
    SGSource u ↔ SrcP u.val.1 ⟨A⟩ (fun p => (![u] p.1).val.2 p.2) :=
  (dfn_srcP u.val.1).choose_spec ⟨A⟩ _

theorem sgTarget_iff (u : muTC.Map A) :
    SGTarget u ↔ TgtP u.val.1 ⟨A⟩ (fun p => (![u] p.1).val.2 p.2) :=
  (dfn_tgtP u.val.1).choose_spec ⟨A⟩ _

/-! #### A large universe -/

variable (A) in
/-- The number of bits of a block: the position of the highest set bit of the
greatest rank. -/
noncomputable def muOf : ℕ := Nat.log 2 (Nat.card A - 1)

omit [Language.stGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem card_le_two_pow_muOf : Nat.card A ≤ 2 ^ (muOf A + 1) :=
  Nat.le_of_pred_lt (Nat.lt_pow_succ_log_self (by decide) _)

omit [Language.stGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem three_le_muOf (hbig : 9 ≤ Nat.card A) : 3 ≤ muOf A := by
  have h8 : 2 ^ 3 ≤ Nat.card A - 1 := by
    norm_num
    omega
  have hlt : Nat.card A - 1 < 2 ^ (muOf A + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h8 hlt)
  omega

omit [Language.stGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem two_pow_muOf_lt (hbig : 9 ≤ Nat.card A) : 2 ^ muOf A < Nat.card A :=
  lt_of_le_of_lt (Nat.pow_log_le_self 2 (by omega)) (Nat.sub_lt (by omega) Nat.one_pos)

omit [Language.stGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A] in
theorem muOf_lt_card (hbig : 9 ≤ Nat.card A) : muOf A < Nat.card A :=
  lt_trans Nat.lt_two_pow_self (two_pow_muOf_lt hbig)

theorem isMu_iff (hbig : 9 ≤ Nat.card A) (m : A) : IsMu ⟨A⟩ m ↔ orank m = muOf A := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le h1 (card_le_two_pow_muOf (A := A)))
    have h4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le (two_pow_muOf_lt hbig) h2)
    omega
  · intro h
    rw [IsMu, h]
    exact ⟨two_pow_muOf_lt hbig, card_le_two_pow_muOf⟩

variable {a₀ : A}

theorem edge_big (hbig : 9 ≤ Nat.card A) (hbot : ∀ a : A, a₀ ≤ a) (u w : muTC.Map A) :
    SGEdge u w ↔ GE (muOf A) a₀ SGEdge (eqv A u) (eqv A w) := by
  rw [sgEdge_iff]
  constructor
  · rintro ⟨-, z, m, hz, hm, hge⟩
    have hz' : z = a₀ := le_antisymm (hz a₀) (hbot z)
    rw [(isMu_iff hbig m).mp hm, hz'] at hge
    exact hge
  · intro h
    refine ⟨hbig, a₀, el a₀ (muOf A), hbot,
      (isMu_iff hbig _).mpr (orank_el (muOf_lt_card hbig)), ?_⟩
    rw [orank_el (muOf_lt_card hbig)]
    exact h

theorem source_big (hbig : 9 ≤ Nat.card A) (hbot : ∀ a : A, a₀ ≤ a) (u : muTC.Map A) :
    SGSource u ↔ ∃ x a, SGSource a ∧ eqv A u = ent a₀ x a 0 := by
  rw [sgSource_iff]
  constructor
  · rintro (⟨-, z, hz, hs, heq⟩ | ⟨hsmall, -⟩)
    · have hz' : z = a₀ := le_antisymm (hz a₀) (hbot z)
      rw [hz'] at heq
      refine ⟨(eqv A u).2, (eqv A u).2 .v, hs, ?_⟩
      rw [ent, segSt, el_zero hbot]
      exact heq
    · exact absurd hbig hsmall
  · rintro ⟨x, a, ha, hu⟩
    have hy : eqv A u = (Tag.par 0 0 false, put x a a₀ a₀ a₀ a₀ fun _ => a₀) := by
      rw [hu, ent, segSt, el_zero hbot]
    have hv : (eqv A u).2 .v = a := by rw [hy]; rfl
    refine Or.inl ⟨hbig, a₀, hbot, ?_, ?_⟩
    · rw [← hv] at ha
      exact ha
    · change eqv A u = (Tag.par 0 0 false,
        put (eqv A u).2 ((eqv A u).2 .v) a₀ a₀ a₀ a₀ fun _ => a₀)
      rw [hy]
      exact Prod.ext rfl
        (put_put x a a₀ a₀ a₀ a₀ (fun _ => a₀) a a₀ a₀ a₀ a₀ fun _ => a₀).symm

theorem target_big (hbig : 9 ≤ Nat.card A) (u : muTC.Map A) :
    SGTarget u ↔ SGTarget ((eqv A u).2 .v) := by
  rw [sgTarget_iff]
  exact ⟨fun h => h hbig, fun h _ => h⟩

/-- **Correctness in a large universe**: the isolation theorem. -/
theorem correct_big (hbig : 9 ≤ Nat.card A) :
    Reachable A ↔ MinUniqueReachable (muTC.Map A) := by
  obtain ⟨a₀, hbot⟩ := Finite.exists_min (id : A → A)
  have hbot' : ∀ a : A, a₀ ≤ a := hbot
  refine (exists_good_iff (Ed := SGEdge) hbot' (three_le_muOf hbig) (two_pow_muOf_lt hbig)
    card_le_two_pow_muOf SGSource SGTarget).symm.trans ?_
  have hmap := good_map (eqv A) (E := SGEdge) (S := SGSource) (T := SGTarget)
    (E' := GE (muOf A) a₀ SGEdge) (S' := fun u => ∃ x a, SGSource a ∧ u = ent a₀ x a 0)
    (T' := fun u => SGTarget (u.2 .v)) (edge_big hbig hbot') (source_big hbig hbot')
    (target_big hbig)
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(eqv A).symm u, (hmap _).mpr (by rwa [Equiv.apply_symm_apply])⟩
  · rintro ⟨s, hs⟩
    exact ⟨eqv A s, (hmap s).mp hs⟩

/-! #### A universe that is not large -/

omit [LinearOrder A] [Nonempty A] in
/-- In a universe of at most eight elements, reachability takes at most seven
steps. -/
theorem reach7_iff (hsmall : Nat.card A ≤ 8) :
    (∃ p : Fin 8 → A, SGSource (p 0) ∧ SGTarget (p 7) ∧
      ∀ i : Fin 7, SGEdge (p i.castSucc) (p i.succ) ∨ p i.succ = p i.castSucc) ↔
      Reachable A := by
  constructor
  · rintro ⟨p, hs, ht, hp⟩
    have hall : ∀ (i : ℕ) (hi : i < 8), Relation.ReflTransGen SGEdge (p 0) (p ⟨i, hi⟩) := by
      intro i
      induction i with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ i ih =>
        intro hi
        rcases hp ⟨i, by omega⟩ with h | h
        · exact (ih (by omega)).tail h
        · have h' : p ⟨i + 1, hi⟩ = p ⟨i, by omega⟩ := h
          rw [h']
          exact ih (by omega)
    exact ⟨p 0, p 7, hs, ht, hall 7 (by omega)⟩
  · rintro ⟨a, c, ha, hc, hac⟩
    have hreach : Reach SGEdge a c := reach_iff_reflTransGen.mpr hac
    have hdist : dist SGEdge a c + 1 ≤ Nat.card A :=
      le_trans (succ_le_ncard_ball (hreach.sphere_nonempty (le_refl _))) (Set.ncard_le_card _)
    obtain ⟨p, hp0, hpn, hp⟩ := exists_padded hreach.steps (show dist SGEdge a c ≤ 7 by omega)
    rw [← hp0] at ha
    rw [← hpn] at hc
    exact ⟨fun i => p i.val, ha, hc, fun i => hp i.val i.isLt⟩

/-- **Correctness in a universe that is not large**: no edge, and every
vertex marked when a marked source reaches a marked target. -/
theorem correct_small (hsmall : ¬9 ≤ Nat.card A) :
    Reachable A ↔ MinUniqueReachable (muTC.Map A) := by
  refine (reach7_iff (by omega)).symm.trans ?_
  have hedge : ∀ u w : muTC.Map A, ¬SGEdge u w := fun u w h =>
    hsmall ((sgEdge_iff u w).mp h).1
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨(eqv A).symm (Tag.exit, fun _ => a), ?_, ?_, _, ?_, reach_self⟩
    · exact (sgSource_iff _).mpr (Or.inr ⟨hsmall, h⟩)
    · exact fun y u u' hu _ => absurd hu.1 (hedge u y)
    · exact (sgTarget_iff _).mpr fun hbig => absurd hbig hsmall
  · rintro ⟨s, hs, -, -⟩
    rcases (sgSource_iff s).mp hs with ⟨hbig, -⟩ | ⟨-, h⟩
    · exact absurd hbig hsmall
    · exact h

end Correct

/-! ### The reduction -/

/-- **REACH reduces to MIN-UNIQUE REACH** by a deterministic
logarithmic-space reduction: the reduction of [Hoza 2026][hoza2026nl], on top
of the weights of [Reinhardt and Allender 2000][reinhardt2000making]. -/
noncomputable def reach_dtc_reduction_muReach : REACH ≤ᵈᵗᶜ MUREACH where
  Tag := Tag 26
  dim := D
  fam := bfam
  toRel := muInterp
  map_nonempty := fun A _ _ _ _ =>
    ⟨(eqv A).symm (Tag.exit, fun _ => Classical.arbitrary A)⟩
  correct := fun A _ _ _ _ => by
    by_cases hbig : 9 ≤ Nat.card A
    · exact correct_big hbig
    · exact correct_small hbig

end Isolation

end DescriptiveComplexity
