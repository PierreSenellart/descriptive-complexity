/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Isolation.Graph
public import DescriptiveComplexity.MinUnique.CoverWalk
import all DescriptiveComplexity.OrderWalk

/-!
# Counters: stretches of a chain of a prescribed length

A chain of `DescriptiveComplexity.Isolation.ChainE` has to be drawn with
exactly as many edges as the weight of its vertex says, by a graph whose
vertices are tuples of elements. The device is a *counter*: the tuples whose
coordinates stay below given bounds, walked in lexicographic order.

* `DescriptiveComplexity.Isolation.Ctr bd` is the type of in-bounds tuples,
  the coordinate `p` having rank below `bd p`, with the lexicographic order;
* `DescriptiveComplexity.Isolation.card_ctr`: there are `∏ p, bd p` of them;
* `DescriptiveComplexity.Isolation.steps_only_of_covBy`: a graph that follows
  the cover relation of a finite linear order, and nothing else, out of the
  vertices that draw it, walks it by steps without a choice;
* `DescriptiveComplexity.Isolation.steps_ctr`: so a counter is a stretch of
  `∏ p, bd p - 1` such steps, from the least in-bounds tuple to the greatest.

The successor of a tuple is never computed: it is the tuple that covers it
among the in-bounds ones.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Isolation

open MinUnique

section Lift

variable {V T : Type} [LinearOrder T] [Finite T] {G : V → V → Prop}

/-- **A graph that follows a finite linear order** walks it by steps without a
choice: the number of steps is the difference of the ranks. -/
theorem steps_only_of_covBy (emb : T → V)
    (h : ∀ t t' : T, t ⋖ t' → ∀ w, G (emb t) w ↔ w = emb t') {n : ℕ} {x y : T}
    (hxy : orank y = orank x + n) : Steps (Only G) n (emb x) (emb y) := by
  induction n generalizing x with
  | zero => exact congrArg emb (orank_inj (by omega) : x = y)
  | succ n ih =>
    obtain ⟨c, hc⟩ := exists_orank_eq (A := T) (m := orank x + 1)
      (by have := orank_lt_card y; omega)
    have hcov : x ⋖ c := covBy_iff_orank_succ.mpr hc
    exact ⟨emb c, ⟨(h x c hcov _).mpr rfl, fun w hw => (h x c hcov w).mp hw⟩, ih (by omega)⟩

end Lift

section Counter

variable {A : Type} [LinearOrder A] [Finite A] {D : ℕ} (bd : Fin D → ℕ)

variable (A) in
/-- **The counter of bounds `bd`**: the tuples whose coordinate `p` has rank
below `bd p`, in lexicographic order. -/
abbrev Ctr : Type := {c : Lex (Fin D → A) // ∀ p, orank (ofLex c p) < bd p}

/-- The elements of rank below a bound are as many as the bound says. -/
theorem card_rank_lt {B : ℕ} (hB : B ≤ Nat.card A) : Nat.card {a : A // orank a < B} = B := by
  have h : Nat.card {a : A // orank a < B} = Nat.card (Fin B) :=
    Nat.card_congr (Equiv.ofBijective (fun a => (⟨orank a.val, a.property⟩ : Fin B))
      ⟨fun a b h => Subtype.ext (orank_inj (Fin.mk.inj h)), fun m => by
        obtain ⟨a, ha⟩ := exists_orank_eq (A := A) (m := m) (by have := m.isLt; omega)
        exact ⟨⟨a, ha ▸ m.isLt⟩, Fin.ext ha⟩⟩)
  rw [h, Nat.card_fin]

/-- **A counter has as many tuples as the product of its bounds.** -/
theorem card_ctr (hbd : ∀ p, bd p ≤ Nat.card A) : Nat.card (Ctr A bd) = ∏ p, bd p := by
  have e : Ctr A bd ≃ ((p : Fin D) → {a : A // orank a < bd p}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin D => A) (p := fun p a => orank a < bd p)
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun p _ => card_rank_lt (hbd p)

variable {bd}

omit [Finite A] in
/-- The tuple of least elements is the least tuple of a counter. -/
theorem ctr_bot_le {a₀ : A} (hbot : ∀ a : A, a₀ ≤ a) (c : Ctr A bd)
    (h0 : ∀ p, orank (a₀ : A) < bd p) :
    (⟨toLex fun _ => a₀, h0⟩ : Ctr A bd) ≤ c :=
  Subtype.mk_le_mk.mpr (Pi.toLex_monotone fun p => hbot (ofLex c.val p))

/-- **A counter is a stretch without a choice**, of one step less than it has
tuples. -/
theorem steps_ctr {V : Type} {G : V → V → Prop} (emb : Ctr A bd → V)
    (h : ∀ t t' : Ctr A bd, t ⋖ t' → ∀ w, G (emb t) w ↔ w = emb t')
    (hbd : ∀ p, bd p ≤ Nat.card A) {lo hi : Ctr A bd} (hlo : ∀ c, lo ≤ c)
    (hhi : ∀ c, c ≤ hi) : Steps (Only G) (∏ p, bd p - 1) (emb lo) (emb hi) := by
  refine steps_only_of_covBy emb h ?_
  rw [orank_eq_zero hlo, orank_isTop hhi, card_ctr bd hbd, zero_add]

end Counter

end Isolation

end DescriptiveComplexity
