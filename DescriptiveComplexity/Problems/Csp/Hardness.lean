/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Csp.BooleanClone
public import DescriptiveComplexity.Problems.Csp.Reduction
public import DescriptiveComplexity.Problems.Csp.Membership
public import DescriptiveComplexity.Problems.ThreeColorability

/-!
# Schaefer's hardness half

`DescriptiveComplexity.csp_NP_complete_of_not_schaeferTractable`: the CSP of a
Boolean template with none of Schaefer's six polymorphisms is NP-complete.

3-colorability is the CSP of the triangle `K₃`
(`DescriptiveComplexity.threeCol_eq_csp`). Such a template pp-interprets `K₃`
in dimension three (`DescriptiveComplexity.SchaeferHard.k3Interp`): the colors
are the not-all-equal triples up to negation, the color of a triple being the
position where it differs from the other two, and two triples are adjacent
when those positions differ. Both relations are closed under negation, so
they are preserved by the projections and negated projections, which are all
the polymorphisms of the template
(`DescriptiveComplexity.eq_proj_or_neg_of_not_schaeferTractable`), hence
pp-definable in it (`DescriptiveComplexity.exists_ppFormula_of_preserves`).
This avoids the reduction from an arbitrary Boolean CSP through a relation
`R(b, x̄)` carrying the polarity in a fresh variable used by
[Chen 2006][chen2006rendezvous], which a first-order reduction cannot
produce: the fresh variable would have to be one element shared by all
constraints.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure

/-! ### 3-colorability is the CSP of the triangle -/

/-- The triangle `K₃`, as a template. -/
abbrev k3 : Language.graph.Structure (Fin 3) := (⊤ : SimpleGraph (Fin 3)).structure

attribute [local instance] k3

instance : Finite (Σ n, Language.graph.Relations n) :=
  Finite.of_surjective (fun _ : Unit => (⟨2, adj⟩ : Σ n, Language.graph.Relations n))
    (by rintro ⟨n, ⟨⟩⟩; exact ⟨(), rfl⟩)

/-- **3-colorability is `CSP(K₃)`.** -/
theorem threeCol_eq_csp : ThreeCol = @CSP Language.graph _ (Fin 3) k3 := by
  refine DecisionProblem.ext fun V _ => ⟨fun ⟨c, hc⟩ => ⟨⟨c, fun f => isEmptyElim f, ?_⟩⟩,
    fun ⟨f⟩ => ⟨f, fun x y hxy => f.map_rel adj ![x, y] hxy⟩⟩
  intro n r x hx
  match n, r with
  | _, .adj =>
    have hx' : x = ![x 0, x 1] := funext fun i => match i with | 0 => rfl | 1 => rfl
    rw [hx'] at hx
    exact hc _ _ hx

namespace SchaeferHard

/-! ### The interpretation of the triangle -/

/-- Not all equal. -/
def Nae (x : Fin 3 → Bool) : Prop := ¬(x 0 = x 1 ∧ x 1 = x 2)

instance : DecidablePred Nae := fun _ => inferInstanceAs (Decidable (¬_))

/-- The position where a triple differs from the other two. -/
def odd (x : Fin 3 → Bool) : Fin 3 := if x 1 = x 2 then 0 else if x 0 = x 2 then 1 else 2

/-- Adjacency of two not-all-equal triples: their odd positions differ. -/
def Edge (p : Fin 2 × Fin 3 → Bool) : Prop :=
  Nae (fun c => p (0, c)) ∧ Nae (fun c => p (1, c)) ∧
    odd (fun c => p (0, c)) ≠ odd fun c => p (1, c)

instance : DecidablePred Edge := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem nae_not (x : Fin 3 → Bool) : Nae (fun i => !x i) ↔ Nae x := by revert x; decide

theorem odd_not (x : Fin 3 → Bool) : odd (fun i => !x i) = odd x := by revert x; decide

theorem edge_not (p : Fin 2 × Fin 3 → Bool) : Edge (fun i => !p i) ↔ Edge p := by
  simp only [Edge]
  rw [nae_not (fun c => p (0, c)), nae_not (fun c => p (1, c)), odd_not (fun c => p (0, c)),
    odd_not (fun c => p (1, c))]

theorem nae_cols (j j' : Fin 3) (h : ∀ t, Nae t → t j = t j') : j = j' := by
  revert j j'
  decide

theorem edge_cols (j j' : Fin 2 × Fin 3) (h : ∀ t, Edge t → t j = t j') : j = j' := by
  revert j j'
  decide

variable {L : Language.{0, 0}} {B : L.Structure Bool}

/-- A relation closed under negation is preserved by the polymorphisms of a
template without Schaefer's polymorphisms. -/
theorem preserves (hS : ¬SchaeferTractable B) {α : Type} (R : (α → Bool) → Prop)
    (hR : ∀ x, R x → R fun i => !x i) {ι : Type} [Finite ι] (f : (ι → Bool) → Bool)
    (hf : IsPolymorphism (L := L) Bool f) : Preserves f R := by
  obtain ⟨i, hi | hi⟩ := eq_proj_or_neg_of_not_schaeferTractable B hS hf <;>
    intro rows hrows <;> simp only [hi]
  · exact hrows i
  · exact hR _ (hrows i)

variable [Finite (Σ n, L.Relations n)]

theorem exists_nae (hS : ¬SchaeferTractable B) :
    ∃ φ : PPFormula L (Fin 3), ∀ x, φ.Realize x ↔ Nae x :=
  exists_ppFormula_of_preserves Nae nae_cols fun f hf =>
    preserves hS Nae (fun x hx => (nae_not x).mpr hx) f hf

theorem exists_edge (hS : ¬SchaeferTractable B) :
    ∃ φ : PPFormula L (Fin 2 × Fin 3), ∀ x, φ.Realize x ↔ Edge x :=
  exists_ppFormula_of_preserves Edge edge_cols fun f hf =>
    preserves hS Edge (fun x hx => (edge_not x).mpr hx) f hf

/-- **A Boolean template without Schaefer's polymorphisms pp-interprets the
triangle.** -/
noncomputable def k3Interp (hS : ¬SchaeferTractable B) :
    @PPInterpretation Language.graph L (Fin 3) k3 Bool B where
  d := 3
  dom := (exists_nae hS).choose
  rel {n} r := match n, r with | _, .adj => (exists_edge hS).choose
  map x := odd x.val
  map_surjective b := by
    have hn : ∀ x, (exists_nae hS).choose.Realize x ↔ Nae x := (exists_nae hS).choose_spec
    match b with
    | 0 => exact ⟨⟨![true, false, false], (hn _).mpr (by decide)⟩, rfl⟩
    | 1 => exact ⟨⟨![false, true, false], (hn _).mpr (by decide)⟩, rfl⟩
    | 2 => exact ⟨⟨![false, false, true], (hn _).mpr (by decide)⟩, rfl⟩
  rel_iff {n} r x := by
    match n, r with
    | _, .adj =>
      have hn : ∀ x, (exists_nae hS).choose.Realize x ↔ Nae x := (exists_nae hS).choose_spec
      refine ((exists_edge hS).choose_spec _).trans ?_
      exact ⟨fun h => h.2.2, fun h => ⟨(hn _).mp (x 0).property, (hn _).mp (x 1).property, h⟩⟩

end SchaeferHard

/-- **Schaefer's theorem, hardness half**: the CSP of a Boolean template with
none of the six polymorphisms of Schaefer is NP-hard. -/
theorem csp_NP_hard_of_not_schaeferTractable {L : Language.{0, 0}} [L.IsRelational]
    [Finite (Σ n, L.Relations n)] (B : L.Structure Bool) (hS : ¬SchaeferTractable B) :
    NP.Hard (@CSP L _ Bool B) :=
  NP.hard_of_foReduction (SchaeferHard.k3Interp hS).cspReduction
    (threeCol_eq_csp ▸ threeCol_NP_hard)

/-- **Schaefer's theorem, hardness half**: the CSP of a Boolean template with
none of the six polymorphisms of Schaefer is NP-complete. -/
theorem csp_NP_complete_of_not_schaeferTractable {L : Language.{0, 0}} [L.IsRelational]
    [Finite (Σ n, L.Relations n)] (B : L.Structure Bool) (hS : ¬SchaeferTractable B) :
    NP.Complete (@CSP L _ Bool B) :=
  ⟨csp_mem_NP Bool, csp_NP_hard_of_not_schaeferTractable B hS⟩

end DescriptiveComplexity
