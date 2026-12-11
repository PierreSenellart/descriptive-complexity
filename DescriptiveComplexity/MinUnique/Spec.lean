/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.MinUnique.Table
public import DescriptiveComplexity.MinUnique.Unambiguous
public import DescriptiveComplexity.MinUnique.Complete
public import DescriptiveComplexity.TransitiveClosureCompl
public import DescriptiveComplexity.TransitiveClosureUnamb
import all DescriptiveComplexity.TransitiveClosureCompl
import all DescriptiveComplexity.InductiveCounting.Order
import all DescriptiveComplexity.OrderWalk
import all DescriptiveComplexity.Padding
import Mathlib.Tactic.FinCases

/-!
# The min-uniqueness machine as one unambiguous transitive closure

Given a single-`TC` specification, `DescriptiveComplexity.MinUnique.muSpec` is
another one, whose walk is the run of the machine of
`DescriptiveComplexity.MinUnique.MStep` on the graph of the given walk. It
accepts exactly when some starting node of the given walk reaches an accepting
one and the graph is min-unique from it
(`DescriptiveComplexity.MinUnique.muSpec_accepts_iff`), and it is unambiguous on
every structure (`DescriptiveComplexity.MinUnique.muSpec_unambiguous`).

## The construction

The modes are the control states of the table together with the mode of each
of fifteen registers, and the tuples hold the fifteen registers side by side:
a register is a node of the given walk, or nothing. The four vertex registers
always hold a node; a number register holds the number that is the rank of
what it holds, nothing standing for zero, so that the numbers range from zero
to the number of nodes. This is the encoding of the counting machine of
`DescriptiveComplexity.TCCompl.complSpec`, and the constraints of the table
compile to formulas by the same `DescriptiveComplexity.TCCompl.compileAtom`.

## What unambiguity adds

A register holding nothing still has a tuple of elements, which nothing
reads: left free, it would give every run as many copies as there are tuples.
So every transition formula, and the formula of the starting nodes, *pins*
the tuple of such a register to the least one
(`DescriptiveComplexity.MinUnique.pinF`), and rejects control states in which
a vertex register holds nothing. On the nodes that satisfy both conditions,
reading off the state of the machine is injective
(`DescriptiveComplexity.MinUnique.dec_inj`), and unambiguity of the machine
transfers along it.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace MinUnique

open FirstOrder Language InductiveCounting TCCompl

/-! ### Numbers as ranks -/

section Ranks

variable {V : Type} [LinearOrder V] [Finite V]

omit [LinearOrder V] in
theorem card_withBot : Nat.card (WithBot V) = Nat.card V + 1 := by
  rw [show Nat.card (WithBot V) = Nat.card (Option V) from rfl, Finite.card_option]

theorem orank_le_card (w : WithBot V) : orank w ≤ Nat.card V := by
  have := orank_lt_card w
  rw [card_withBot] at this
  omega

theorem orank_eq_zero_iff {w : WithBot V} : w = ⊥ ↔ orank w = 0 :=
  ⟨fun h => h ▸ orank_bot, fun h => orank_inj (h.trans orank_bot.symm)⟩

theorem covBy_iff_orank {w w' : WithBot V} : w ⋖ w' ↔ orank w' = orank w + 1 := by
  refine ⟨orank_covBy, fun h => ⟨?_, fun c hc hc' => ?_⟩⟩
  · refine lt_of_not_ge fun hle => ?_
    have := orank_le_orank hle
    omega
  · have h1 := orank_lt_orank hc
    have h2 := orank_lt_orank hc'
    omega

theorem pW_top_iff [Nonempty V] {w : WithBot V} :
    PW (fun p : V => ∀ z, z ≤ p) w ↔ orank w = Nat.card V := by
  have key : ∀ p : V, (∀ z, z ≤ p) → orank (p : WithBot V) = Nat.card V := by
    intro p hp
    have hmax : ∀ a : WithBot V, a ≤ (p : WithBot V) := fun a => by
      cases a with
      | bot => exact bot_le
      | coe z => exact WithBot.coe_le_coe.mpr (hp z)
    rw [orank_isTop hmax, card_withBot, Nat.add_sub_cancel]
  constructor
  · rintro ⟨p, rfl, hp⟩
    exact key p hp
  · intro h
    obtain ⟨p, hp⟩ := Finite.exists_max (id : V → V)
    exact ⟨p, orank_inj (h.trans (key p hp).symm), hp⟩

theorem exists_orank_eq_of_le {i : ℕ} (h : i ≤ Nat.card V) : ∃ w : WithBot V, orank w = i :=
  exists_orank_eq (by
    rw [card_withBot]
    omega)

open Classical in
/-- The register value holding a number. -/
noncomputable def ofNum (i : ℕ) : WithBot V :=
  if h : i ≤ Nat.card V then Classical.choose (exists_orank_eq_of_le h) else ⊥

theorem orank_ofNum {i : ℕ} (h : i ≤ Nat.card V) : orank (ofNum (V := V) i) = i := by
  rw [ofNum]
  split_ifs
  exact Classical.choose_spec (exists_orank_eq_of_le h)

end Ranks

/-! ### From typed constraints to constraints on register values -/

section Translate

/-- The register holding a vertex register. -/
abbrev vi (i : Fin 4) : Fin 15 := Fin.castAdd 11 i

/-- The register holding a number register. -/
abbrev ni (i : Fin 11) : Fin 15 := Fin.natAdd 4 i

/-- The constraint on register values a typed constraint stands for. -/
def tr : TAtom → VAtom (Fin 15)
  | .veq a b => .eqR (a.1, vi a.2) (b.1, vi b.2)
  | .vne a b => .neqR (a.1, vi a.2) (b.1, vi b.2)
  | .vsucc a b => .succR (a.1, vi a.2) (b.1, vi b.2)
  | .edge a b => .edge (a.1, vi a.2) (b.1, vi b.2)
  | .nedge a b => .nedge (a.1, vi a.2) (b.1, vi b.2)
  | .src a => .srcR (a.1, vi a.2)
  | .nsrc a => .nsrcR (a.1, vi a.2)
  | .tgt a => .tgtR (a.1, vi a.2)
  | .ntgt a => .ntgtR (a.1, vi a.2)
  | .vbot a => .botNode (a.1, vi a.2)
  | .vtop a => .topNode (a.1, vi a.2)
  | .neq a b => .eqR (a.1, ni a.2) (b.1, ni b.2)
  | .nne a b => .neqR (a.1, ni a.2) (b.1, ni b.2)
  | .nsucc a b => .succR (a.1, ni a.2) (b.1, ni b.2)
  | .nzero a => .isZero (a.1, ni a.2)
  | .nnz a => .nonZero (a.1, ni a.2)
  | .ntop a => .topNode (a.1, ni a.2)

variable {V : Type} [LinearOrder V] [Finite V] [Nonempty V]

/-- The typed registers a vector of register values holds. -/
noncomputable def rd (ρ : Fin 15 → WithBot V) : TR V :=
  (fun i => (ρ (vi i)).unbotD (Classical.arbitrary V), fun i => orank (ρ (ni i)))

/-- Every vertex register holds a vertex. -/
def WFR (ρ : Fin 15 → WithBot V) : Prop := ∀ i : Fin 4, ρ (vi i) ≠ ⊥

omit [Finite V] in
theorem coe_rd {ρ : Fin 15 → WithBot V} (h : WFR ρ) (i : Fin 4) :
    (↑((rd ρ).1 i) : WithBot V) = ρ (vi i) := by
  have hi := h i
  change (↑((ρ (vi i)).unbotD (Classical.arbitrary V)) : WithBot V) = ρ (vi i)
  cases hw : ρ (vi i) with
  | bot => exact absurd hw hi
  | coe z => rfl

omit [Finite V] in
theorem slotVal_vi {ρ ρ' : Fin 15 → WithBot V} (h : WFR ρ) (h' : WFR ρ') (a : Bool × Fin 4) :
    slotVal ρ ρ' (a.1, vi a.2) = ↑(vslot (rd ρ) (rd ρ') a) := by
  obtain ⟨b, i⟩ := a
  cases b
  · exact (coe_rd h i).symm
  · exact (coe_rd h' i).symm

omit [Finite V] in
theorem nslot_rd (ρ ρ' : Fin 15 → WithBot V) (a : Bool × Fin 11) :
    nslot (rd ρ) (rd ρ') a = orank (slotVal ρ ρ' (a.1, ni a.2)) := by
  obtain ⟨b, i⟩ := a
  cases b <;> rfl

omit [LinearOrder V] [Finite V] [Nonempty V] in
theorem eW_coe {E : V → V → Prop} {p q : V} : EW E (p : WithBot V) (q : WithBot V) ↔ E p q := by
  constructor
  · rintro ⟨p', q', hp, hq, h⟩
    rwa [WithBot.coe_inj.mp hp, WithBot.coe_inj.mp hq]
  · exact fun h => ⟨p, q, rfl, rfl, h⟩

omit [LinearOrder V] [Finite V] [Nonempty V] in
theorem pW_coe {P : V → Prop} {p : V} : PW P (p : WithBot V) ↔ P p := by
  constructor
  · rintro ⟨p', hp, h⟩
    rwa [WithBot.coe_inj.mp hp]
  · exact fun h => ⟨p, rfl, h⟩

variable {E : V → V → Prop} {S T : V → Prop}

/-- **A typed constraint and its translation say the same**, of register
values whose vertex registers hold vertices. -/
theorem tr_holds {ρ ρ' : Fin 15 → WithBot V} (h : WFR ρ) (h' : WFR ρ') (a : TAtom) :
    (tr a).Holds E S T ρ ρ' ↔ a.Holds E S T (rd ρ) (rd ρ') := by
  cases a with
  | veq a b => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', WithBot.coe_inj]
  | vne a b => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', ne_eq, WithBot.coe_inj]
  | vsucc a b =>
    simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', WithBot.coe_covBy_coe]
  | edge a b => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', eW_coe]
  | nedge a b => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', eW_coe]
  | src a => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', pW_coe]
  | nsrc a => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', pW_coe]
  | tgt a => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', pW_coe]
  | ntgt a => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', pW_coe]
  | vbot a => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', pW_coe]
  | vtop a => simp only [tr, VAtom.Holds, TAtom.Holds, slotVal_vi h h', pW_coe]
  | neq a b => simp only [tr, VAtom.Holds, TAtom.Holds, nslot_rd, orank_inj_iff]
  | nne a b => simp only [tr, VAtom.Holds, TAtom.Holds, nslot_rd, ne_eq, orank_inj_iff]
  | nsucc a b => simp only [tr, VAtom.Holds, TAtom.Holds, nslot_rd, covBy_iff_orank]
  | nzero a => simp only [tr, VAtom.Holds, TAtom.Holds, nslot_rd, orank_eq_zero_iff]
  | nnz a => simp only [tr, VAtom.Holds, TAtom.Holds, nslot_rd, ne_eq, orank_eq_zero_iff]
  | ntop a => simp only [tr, VAtom.Holds, TAtom.Holds, nslot_rd, pW_top_iff]

theorem sat_map_tr {ρ ρ' : Fin 15 → WithBot V} (h : WFR ρ) (h' : WFR ρ') (l : List TAtom) :
    Sat E S T ρ ρ' (l.map tr) ↔ TSat E S T (rd ρ) (rd ρ') l :=
  ⟨fun hs a ha => (tr_holds h h' a).mp (hs _ (List.mem_map_of_mem ha)), fun hs a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (tr_holds h h' b).mpr (hs b hb)⟩

/-- The numbers read off register values are within bounds. -/
theorem bounded_rd (c : Ctl) (ρ : Fin 15 → WithBot V) : (ofTS (c, rd ρ)).Bounded :=
  ⟨orank_le_card _, orank_le_card _, orank_le_card _, orank_le_card _, orank_le_card _,
    orank_le_card _, orank_le_card _, orank_le_card _, orank_le_card _, orank_le_card _,
    orank_le_card _⟩

/-- Register values whose vertex registers hold vertices are determined by
what they hold. -/
theorem rd_inj {ρ ρ' : Fin 15 → WithBot V} (h : WFR ρ) (h' : WFR ρ') (he : rd ρ = rd ρ') :
    ρ = ρ' := by
  funext r
  refine Fin.addCases (m := 4) (n := 11) (motive := fun r => ρ r = ρ' r) (fun i => ?_)
    (fun i => ?_) r
  · rw [← coe_rd h i, ← coe_rd h' i, he]
  · exact orank_inj (congrFun (congrArg Prod.snd he) i)

/-- The register values holding typed registers. -/
noncomputable def enc (r : TR V) : Fin 15 → WithBot V :=
  Fin.addCases (m := 4) (n := 11) (fun i => (r.1 i : WithBot V)) (fun i => ofNum (r.2 i))

omit [Nonempty V] in
theorem wfr_enc (r : TR V) : WFR (enc r) := by
  intro i
  rw [enc, Fin.addCases_left]
  exact WithBot.coe_ne_bot

theorem rd_enc {r : TR V} (h : ∀ i, r.2 i ≤ Nat.card V) : rd (enc r) = r := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change ((enc r) (vi i)).unbotD (Classical.arbitrary V) = r.1 i
    rw [enc, Fin.addCases_left]
    rfl
  · change orank ((enc r) (ni i)) = r.2 i
    rw [enc, Fin.addCases_right, orank_ofNum (h i)]

omit [LinearOrder V] [Finite V] [Nonempty V] in
theorem nreg_le {m : MS V} (hb : m.Bounded) (i : Fin 11) : m.nreg i ≤ Nat.card V := by
  fin_cases i
  exacts [hb.k, hb.c, hb.sh, hb.sl, hb.c2, hb.th, hb.tl, hb.cnt, hb.rh, hb.rl, hb.j]

end Translate

/-! ### The specification -/

section Spec

variable {L : Language.{0, 0}} (spec : TCSpec L) [LinearOrder spec.Mode]

/-- The control states of the specification: a control state of the table and
the mode of each of the fifteen registers. -/
abbrev MCtl : Type := Ctl × (Fin 15 → Option spec.Mode)

variable {spec} in
/-- Every vertex register holds a node. -/
def WfC (pm : Fin 15 → Option spec.Mode) : Prop := ∀ i : Fin 4, pm (vi i) ≠ none

open Classical in
/-- The tuple of every register holding nothing is the least one. -/
noncomputable def pinF (b : Bool) (pm : Fin 15 → Option spec.Mode) :
    (L.sum Language.order).Formula (Var spec 15) :=
  listInf (((List.finRange 15).filter fun r => decide (pm r = none)).map
    fun r => minTupF (slotSel spec (b, r)))

open Classical in
/-- The formula of a list of alternatives of typed constraints, between two
vectors of registers of the given modes: one of the alternatives holds, every
vertex register holds a node, and the registers holding nothing are pinned. -/
noncomputable def guardF (pm qm : Fin 15 → Option spec.Mode) (ls : List (List TAtom)) :
    (L.sum Language.order).Formula (Var spec 15) :=
  if WfC pm ∧ WfC qm then
    compileDisj spec pm qm (ls.map fun l => l.map tr) ⊓ pinF spec false pm ⊓ pinF spec true qm
  else ⊥

/-- The control state of the initial states. -/
abbrev initC : Ctl := (.pick, false, 0, false)

open Classical in
/-- **The specification of the min-uniqueness machine**: its walk is the run of
the machine on the graph of the given walk. -/
noncomputable def muSpec : TCSpec L where
  Mode := MCtl spec
  k := dim spec 15
  step p q :=
    guardF spec p.2 q.2 (((rules p.1).filter fun e => decide (e.1 = q.1)).map fun e => e.2)
  src p := if p.1 = initC then (guardF spec p.2 p.2 [aSrc]).relabel (Sum.elim id id) else ⊥
  tgt p := if p.1.1 = Phase.accept then ⊤ else ⊥

variable {spec}
variable {A : Type} [L.Structure A] [LinearOrder A]

/-- The tuples of the registers holding nothing are the least one. -/
def Pin (pm : Fin 15 → Option spec.Mode) (x : Fin (dim spec 15) → A) : Prop :=
  ∀ r, pm r = none → ∀ (i : Fin spec.k) (z : A), regTup x r i ≤ z

omit [LinearOrder spec.Mode] in
theorem realize_pinF (b : Bool) (pm : Fin 15 → Option spec.Mode) (x y : Fin (dim spec 15) → A) :
    (pinF spec b pm).Realize (Sum.elim x y) ↔
      ∀ r, pm r = none → ∀ (i : Fin spec.k) (z : A), slotTup x y (b, r) i ≤ z := by
  classical
  rw [pinF, realize_listInf]
  constructor
  · intro h r hr
    exact (realize_minTup x y (b, r)).mp (h _ (List.mem_map.mpr
      ⟨r, List.mem_filter.mpr ⟨List.mem_finRange r, by simpa using hr⟩, rfl⟩))
  · rintro h φ hφ
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hφ
    exact (realize_minTup x y (b, r)).mpr (h r (by simpa using (List.mem_filter.mp hr).2))

omit [L.Structure A] [LinearOrder spec.Mode] [LinearOrder A] in
theorem wfr_regsOf {pm : Fin 15 → Option spec.Mode} (h : WfC pm) (x : Fin (dim spec 15) → A) :
    WFR (regsOf pm x) := by
  intro i
  change fuse spec (pm (vi i)) (regTup x (vi i)) ≠ ⊥
  cases hm : pm (vi i) with
  | none => exact absurd hm (h i)
  | some m => exact fuse_ne_bot

variable [Finite A] [Nonempty A] [Nonempty spec.Mode]

theorem realize_guardF (pm qm : Fin 15 → Option spec.Mode) (x y : Fin (dim spec 15) → A)
    (ls : List (List TAtom)) :
    (guardF spec pm qm ls).Realize (Sum.elim x y) ↔
      (WfC pm ∧ Pin pm x) ∧ (WfC qm ∧ Pin qm y) ∧
        ∃ l ∈ ls, TSat (edge (spec := spec)) src tgt (rd (regsOf pm x)) (rd (regsOf qm y)) l := by
  classical
  rw [guardF]
  split_ifs with h
  · have hw := wfr_regsOf h.1 x
    have hw' := wfr_regsOf h.2 y
    rw [Formula.realize_inf, Formula.realize_inf, ← exists_sat_iff_compileDisj, realize_pinF,
      realize_pinF]
    have hex : (∃ l ∈ ls.map (fun l => l.map tr),
        Sat (edge (spec := spec)) src tgt (regsOf pm x) (regsOf qm y) l) ↔
        ∃ l ∈ ls, TSat (edge (spec := spec)) src tgt (rd (regsOf pm x)) (rd (regsOf qm y)) l := by
      constructor
      · rintro ⟨l', hl', hsat⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        exact ⟨l, hl, (sat_map_tr hw hw' l).mp hsat⟩
      · rintro ⟨l, hl, hsat⟩
        exact ⟨_, List.mem_map_of_mem hl, (sat_map_tr hw hw' l).mpr hsat⟩
    rw [hex]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h.1, h2⟩, ⟨h.2, h3⟩, h1⟩,
      fun ⟨⟨_, h2⟩, ⟨_, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · rw [Formula.realize_bot]
    exact ⟨False.elim, fun hh => h ⟨hh.1.1, hh.2.1.1⟩⟩

/-- The nodes the walk of the machine goes through: every vertex register
holds a node, and the registers holding nothing are pinned. -/
def PN (n : (muSpec spec).Node A) : Prop := WfC n.1.2 ∧ Pin n.1.2 n.2

/-- The state of the machine a node describes. -/
noncomputable def dec (n : (muSpec spec).Node A) : MS (NodeOrd spec A) :=
  ofTS (n.1.1, rd (regsOf n.1.2 n.2))

theorem step_iff (n n' : (muSpec spec).Node A) :
    (muSpec spec).Step n n' ↔ PN n ∧ PN n' ∧
      TStep (edge (spec := spec)) src tgt (n.1.1, rd (regsOf n.1.2 n.2))
        (n'.1.1, rd (regsOf n'.1.2 n'.2)) := by
  refine (realize_guardF n.1.2 n'.1.2 n.2 n'.2 _).trans (and_congr_right fun _ =>
    and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨l, hl, hsat⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    have he3 : e.1 = n'.1.1 := of_decide_eq_true he2
    exact ⟨e.2, he3 ▸ he1, hsat⟩
  · rintro ⟨l, hl, hsat⟩
    exact ⟨l, List.mem_map.mpr ⟨(n'.1.1, l), List.mem_filter.mpr ⟨hl, decide_eq_true rfl⟩, rfl⟩,
      hsat⟩

theorem mstep_of_step {n n' : (muSpec spec).Node A} (h : (muSpec spec).Step n n') :
    MStep (edge (spec := spec)) src tgt (dec n) (dec n') :=
  ((step_iff n n').mp h).2.2.mstep (bounded_rd _ _)

theorem realize_srcFormula (p : MCtl spec) (x : Fin (dim spec 15) → A) :
    ((muSpec spec).src p).Realize x ↔ p.1 = initC ∧ (WfC p.2 ∧ Pin p.2 x) ∧
      TSat (edge (spec := spec)) src tgt (rd (regsOf p.2 x)) (rd (regsOf p.2 x)) aSrc := by
  classical
  change (if p.1 = initC then (guardF spec p.2 p.2 [aSrc]).relabel (Sum.elim id id)
    else ⊥).Realize x ↔ _
  split_ifs with h
  · rw [Formula.realize_relabel]
    have hv : x ∘ Sum.elim id id = Sum.elim x x := by
      funext j
      cases j <;> rfl
    rw [hv, realize_guardF]
    exact ⟨fun ⟨h1, _, l, hl, hsat⟩ => ⟨h, h1, List.mem_singleton.mp hl ▸ hsat⟩,
      fun ⟨_, h1, hsat⟩ => ⟨h1, h1, aSrc, List.mem_singleton.mpr rfl, hsat⟩⟩
  · rw [Formula.realize_bot]
    exact ⟨False.elim, fun hh => h hh.1⟩

theorem mreach_of_reach {u v : (muSpec spec).Node A} (h : (muSpec spec).Reach u v) :
    MReach (edge (spec := spec)) src tgt (dec u) (dec v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (mstep_of_step hbc)

theorem isSrc_iff (n : (muSpec spec).Node A) :
    (muSpec spec).IsSrc n ↔ n.1.1 = initC ∧ PN n ∧
      TSat (edge (spec := spec)) src tgt (rd (regsOf n.1.2 n.2)) (rd (regsOf n.1.2 n.2))
        aSrc :=
  realize_srcFormula n.1 n.2

omit [Finite A] [Nonempty A] [Nonempty spec.Mode] in
theorem realize_tgtFormula (p : MCtl spec) (x : Fin (dim spec 15) → A) :
    ((muSpec spec).tgt p).Realize x ↔ p.1.1 = Phase.accept := by
  classical
  change (if p.1.1 = Phase.accept then (⊤ : (L.sum Language.order).Formula (Fin (dim spec 15)))
    else ⊥).Realize x ↔ _
  split_ifs with h
  · simp only [Formula.realize_top]
    exact ⟨fun _ => h, fun _ => trivial⟩
  · simp only [Formula.realize_bot]
    exact ⟨False.elim, fun hh => absurd hh h⟩

omit [Finite A] in
theorem isTgt_iff (n : (muSpec spec).Node A) :
    (muSpec spec).IsTgt n ↔ MTgt (dec n) :=
  realize_tgtFormula n.1 n.2

omit [L.Structure A] in
/-- **Reading off the state is injective** on the nodes the walk goes
through. -/
theorem dec_inj {n n' : (muSpec spec).Node A} (h : PN n) (h' : PN n') (he : dec n = dec n') :
    n = n' := by
  obtain ⟨⟨c, pm⟩, x⟩ := n
  obtain ⟨⟨c', pm'⟩, x'⟩ := n'
  have he' := Prod.mk.inj (ofTS_injective he)
  obtain rfl : c = c' := he'.1
  have hρ : regsOf pm x = regsOf pm' x' := rd_inj (wfr_regsOf h.1 x) (wfr_regsOf h'.1 x') he'.2
  have hr : ∀ r, fuse spec (pm r) (regTup x r) = fuse spec (pm' r) (regTup x' r) :=
    fun r => congrFun hρ r
  have hmode : ∀ r, pm r = pm' r ∧ regTup x r = regTup x' r := by
    intro r
    have hr' := hr r
    cases hm : pm r with
    | none =>
      cases hm' : pm' r with
      | none =>
        exact ⟨rfl, funext fun i => le_antisymm (h.2 r hm i _) (h'.2 r hm' i _)⟩
      | some m' =>
        rw [hm, hm'] at hr'
        exact absurd hr'.symm fuse_ne_bot
    | some m =>
      cases hm' : pm' r with
      | none =>
        rw [hm, hm'] at hr'
        exact absurd hr' fuse_ne_bot
      | some m' =>
        rw [hm, hm'] at hr'
        obtain ⟨h1, h2⟩ := fuse_eq_iff.mp hr'
        exact ⟨congrArg some h1, h2⟩
  have hpm : pm = pm' := funext fun r => (hmode r).1
  have hx : x = x' := by
    funext q
    have hq : finProdFinEquiv (finProdFinEquiv.symm q) = q := Equiv.apply_symm_apply _ _
    have h1 : x (finProdFinEquiv (finProdFinEquiv.symm q)) =
        x' (finProdFinEquiv (finProdFinEquiv.symm q)) :=
      congrFun (hmode (finProdFinEquiv.symm q).1).2 (finProdFinEquiv.symm q).2
    exact (congrArg x hq).symm.trans (h1.trans (congrArg x' hq))
  rw [hpm, hx]

/-! ### Nodes from states -/

variable (A) in
/-- The least element. -/
noncomputable def minEl : A := Classical.choose (Finite.exists_min (id : A → A))

omit [L.Structure A] in
theorem minEl_le (z : A) : minEl A ≤ z := Classical.choose_spec (Finite.exists_min (id : A → A)) z

/-- The tuple a register value records, the least one for nothing. -/
noncomputable def pinTup (w : WithBot (NodeOrd spec A)) : Fin spec.k → A :=
  match w with
  | ⊥ => fun _ => minEl A
  | (z : NodeOrd spec A) => (toNode z).2

omit [L.Structure A] [Nonempty spec.Mode] [LinearOrder spec.Mode] in
theorem fuse_pin (w : WithBot (NodeOrd spec A)) : fuse spec (splitMode w) (pinTup w) = w := by
  cases w with
  | bot => rfl
  | coe z => rfl

/-- The node of a control state and register values. -/
noncomputable def mkNode (c : Ctl) (ρ : Fin 15 → WithBot (NodeOrd spec A)) :
    (muSpec spec).Node A :=
  ((c, fun r => splitMode (ρ r)), mkTup spec (fun r => pinTup (ρ r)))

omit [L.Structure A] [Nonempty spec.Mode] in
theorem regsOf_mkNode (c : Ctl) (ρ : Fin 15 → WithBot (NodeOrd spec A)) :
    regsOf (mkNode c ρ).1.2 (mkNode c ρ).2 = ρ := by
  funext r
  change fuse spec (splitMode (ρ r)) (regTup (mkTup spec fun r => pinTup (ρ r)) r) = ρ r
  rw [regTup_mkTup, fuse_pin]

omit [L.Structure A] [Nonempty spec.Mode] in
theorem pn_mkNode (c : Ctl) {ρ : Fin 15 → WithBot (NodeOrd spec A)} (h : WFR ρ) :
    PN (mkNode c ρ) := by
  refine ⟨fun i hi => ?_, fun r hr i z => ?_⟩
  · change splitMode (ρ (vi i)) = none at hi
    cases hw : ρ (vi i) with
    | bot => exact h i hw
    | coe z =>
      rw [hw] at hi
      exact absurd hi (Option.some_ne_none _)
  · change regTup (mkTup spec fun r => pinTup (ρ r)) r i ≤ z
    change splitMode (ρ r) = none at hr
    rw [regTup_mkTup]
    cases hw : ρ r with
    | bot => exact minEl_le z
    | coe z' =>
      rw [hw] at hr
      exact absurd hr (Option.some_ne_none _)

/-- The node of a state of the machine. -/
noncomputable def encN (m : MS (NodeOrd spec A)) : (muSpec spec).Node A :=
  mkNode (toTS m).1 (enc (toTS m).2)

omit [L.Structure A] [Nonempty spec.Mode] in
theorem pn_encN (m : MS (NodeOrd spec A)) : PN (encN m) := pn_mkNode _ (wfr_enc _)

omit [L.Structure A] in
theorem rd_encN {m : MS (NodeOrd spec A)} (hb : m.Bounded) :
    ((encN m).1.1, rd (regsOf (encN m).1.2 (encN m).2)) = toTS m := by
  change ((toTS m).1, rd (regsOf (mkNode (toTS m).1 (enc (toTS m).2)).1.2
    (mkNode (toTS m).1 (enc (toTS m).2)).2)) = toTS m
  rw [regsOf_mkNode, rd_enc (nreg_le hb)]

theorem step_encN {m m' : MS (NodeOrd spec A)} (h : MStep (edge (spec := spec)) src tgt m m')
    (hb : m.Bounded) (hb' : m'.Bounded) : (muSpec spec).Step (encN m) (encN m') := by
  refine (step_iff _ _).mpr ⟨pn_encN m, pn_encN m', ?_⟩
  rw [rd_encN hb, rd_encN hb']
  exact h.tstep

theorem reach_encN {m m' : MS (NodeOrd spec A)}
    (h : MReach (edge (spec := spec)) src tgt m m') (hb : m.Bounded) :
    (muSpec spec).Reach (encN m) (encN m') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    exact ih.tail (step_encN hbc (MReach.bounded hab hb) (MReach.bounded (hab.tail hbc) hb))

/-! ### Correctness -/

/-- **The specification accepts exactly the min-unique instances**: some
starting node of the given walk reaches an accepting one, and the graph of the
walk is min-unique from it. -/
theorem muSpec_accepts_iff_good :
    (muSpec spec).Accepts A ↔
      ∃ s : NodeOrd spec A, Good (edge (spec := spec)) src tgt s := by
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    have hreach := mreach_of_reach huv
    obtain ⟨h1, -, h3⟩ := (isSrc_iff u).mp hu
    exact sound (mSrc_ofTS.mpr ⟨h1, h3⟩) ((isTgt_iff v).mp hv) hreach
  · intro h
    obtain ⟨m, m', hsrc, htgt, hreach⟩ := complete h
    have hb := hsrc.bounded
    refine ⟨encN m, encN m', ?_, ?_, ?_⟩
    · have h1 : MSrc (ofTS (toTS m)) := hsrc
      rw [← rd_encN hb] at h1
      obtain ⟨h2, h3⟩ := mSrc_ofTS.mp h1
      exact (isSrc_iff _).mpr ⟨h2, pn_encN m, h3⟩
    · exact (isTgt_iff _).mpr (by
        change (ofTS ((encN m').1.1, rd (regsOf (encN m').1.2 (encN m').2))).phase = Phase.accept
        rw [rd_encN (MReach.bounded hreach hb)]
        exact htgt)
    · exact reach_encN hreach hb

/-- The nodes of a specification and their ordered form. -/
def nodeEquiv : NodeOrd spec A ≃ spec.Node A where
  toFun := toNode
  invFun := ofNode
  left_inv := ofNode_toNode
  right_inv := toNode_ofNode

/-- **The specification accepts exactly the min-unique instances**, stated on
the nodes of the given walk: some starting node reaches an accepting one, and
the graph of the walk is min-unique from it. -/
theorem muSpec_accepts_iff :
    (muSpec spec).Accepts A ↔
      ∃ s : spec.Node A, Good (spec.Step (A := A)) spec.IsSrc spec.IsTgt s := by
  have hg : ∀ s : NodeOrd spec A, Good (spec.Step (A := A)) spec.IsSrc spec.IsTgt (nodeEquiv s) ↔
      Good (edge (spec := spec)) src tgt s :=
    good_map nodeEquiv (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  rw [muSpec_accepts_iff_good]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨nodeEquiv s, (hg s).mpr hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨nodeEquiv.symm s, (hg _).mp ?_⟩
    rwa [Equiv.apply_symm_apply]

/-- **The specification is unambiguous**, on every structure. -/
theorem muSpec_unambiguous : (muSpec spec).Unambiguous A :=
  (unambiguous (E := edge (spec := spec) (A := A)) (S := src) (T := tgt)).of_injOn dec PN
    (fun _ _ ha hb he => dec_inj ha hb he)
    (fun a b hab => ⟨((step_iff a b).mp hab).2.1, mstep_of_step hab⟩)
    (fun a ha => ⟨((isSrc_iff a).mp ha).2.1,
      mSrc_ofTS.mpr ⟨((isSrc_iff a).mp ha).1, ((isSrc_iff a).mp ha).2.2⟩⟩)
    (fun a ha => (isTgt_iff a).mp ha)

end Spec

end MinUnique

end DescriptiveComplexity
