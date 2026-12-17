/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Problems.Shapley.Kernel
public import DescriptiveComplexity.Counting.Class
import Mathlib.Tactic.FinCases
import all DescriptiveComplexity.Counting
import all DescriptiveComplexity.Counting.SharpP
import all DescriptiveComplexity.Numbers.BinRel
import all DescriptiveComplexity.Numbers.Wide
import all DescriptiveComplexity.Problems.Knapsack.Chain
import all DescriptiveComplexity.Problems.Shapley.Kernel

/-!
# #Shapley–Shubik is in #P

The orderings in which the focus is pivotal are the witnesses of the counting
kernel of `DescriptiveComplexity.Problems.Shapley.Kernel`, bijectively
(`DescriptiveComplexity.shapleyEquiv`). An ordering determines everything else
a certificate holds: the two walks add up players selected through the
ordering and the unique focus, so they are forced where they are read
(`DescriptiveComplexity.isChain_agree`), and the kernel forbids them anywhere
else. Hence `DescriptiveComplexity.sharpShapleyShubik_mem_sharpP`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure SOBlock

section Orderings

variable {A : Type} [Language.voting.Structure A]

/-- The certificate built on an ordering and two walks: the ordering, and the
totals and carries of the walks kept only where a walk reads them. -/
def shapleyCertOf (F : A → A → Prop) (PS Cy : Bool → A → A × A → Prop) :
    shapleyGuessBlock.Assignment A :=
  fun idx => match idx with
    | .ord => fun w : Fin 2 → A => F (w 0) (w 1)
    | .ps s => fun w : Fin 3 → A => PS s (w 0) (w 1, w 2) ∧ VTPlayer (w 0) ∧ VTPosn (w 2)
    | .cy s => fun w : Fin 3 → A =>
        Cy s (w 0) (w 1, w 2) ∧ VTPlayer (w 0) ∧ VTPosn (w 2) ∧ ¬MinPos VTLe VTPlayer (w 0)

/-- The players a walk selects are players. -/
private theorem shSel_player {F : A → A → Prop} {f : A}
    (hpl : ∀ x y, F x y → VTPlayer x ∧ VTPlayer y) (hfp : VTPlayer f)
    (hfu : ∀ g, VTFocus g → g = f) (s : Bool) (i : A) : ShSel F s i → VTPlayer i := by
  cases s
  · rintro ⟨g, -, h⟩
    exact (hpl _ _ h).1
  · rintro ⟨g, hg, h | h⟩
    · exact (hpl _ _ h).1
    · rw [h, hfu g hg]
      exact hfp

/-- With a unique focus `f`, the first walk selects the players before `f`. -/
private theorem shSel_false {F : A → A → Prop} {f : A}
    (hpl : ∀ x y, F x y → VTPlayer x ∧ VTPlayer y) (hff : VTFocus f)
    (hfu : ∀ g, VTFocus g → g = f) :
    {i : A | ShSel F false i} = {i : A | VTPlayer i ∧ F i f} := by
  ext i
  constructor
  · rintro ⟨g, hg, h⟩
    rw [hfu g hg] at h
    exact ⟨(hpl _ _ h).1, h⟩
  · rintro ⟨-, h⟩
    exact ⟨f, hff, h⟩

/-- With a unique focus `f`, the second walk selects the players before `f`,
and `f`. -/
private theorem shSel_true {F : A → A → Prop} {f : A}
    (hpl : ∀ x y, F x y → VTPlayer x ∧ VTPlayer y) (hff : VTFocus f) (hfp : VTPlayer f)
    (hfu : ∀ g, VTFocus g → g = f) :
    {i : A | ShSel F true i} = {i : A | VTPlayer i ∧ (F i f ∨ i = f)} := by
  ext i
  constructor
  · rintro ⟨g, hg, h⟩
    rw [hfu g hg] at h
    exact ⟨shSel_player hpl hfp hfu true i ⟨f, hff, h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨f, hff, h⟩

/-- Read on the wide positions, a weight still has its value. -/
private theorem binNum_shWt (hlin : IsLinOrd (VTLe (A := A))) {a₀ : A}
    (h₀ : ∀ y : A, VTLe a₀ y) (i : A) :
    binNum (wideLe VTLe) (WidePosn VTPosn) (ShWt i) = VTWeight i :=
  binNum_wide_bot hlin h₀ (VTBit i)

/-- Read on the wide positions, the quota still has its value. -/
private theorem binNum_shQuotaW (hlin : IsLinOrd (VTLe (A := A))) {a₀ : A}
    (h₀ : ∀ y : A, VTLe a₀ y) :
    binNum (wideLe VTLe) (WidePosn VTPosn) (ShQuotaW (A := A)) = VTQuotaVal A :=
  binNum_wide_bot hlin h₀ VTQuota

variable [Finite A]

/-- The comparison the kernel writes is `<` on the wide positions. -/
private theorem shBelow_iff (hlin : IsLinOrd (VTLe (A := A))) (b b' : A × A → Prop) :
    ShBelow b b' ↔
      binNum (wideLe VTLe) (WidePosn VTPosn) b < binNum (wideLe VTLe) (WidePosn VTPosn) b' :=
  (binNum_lt_iff (isLinOrd_wideLe hlin) _ (WidePosn VTPosn) rfl b b').symm

/-- At the last player, a walk holds the total weight of the players it
selects. -/
private theorem shChain_total (hlin : IsLinOrd (VTLe (A := A))) {a₀ : A}
    (h₀ : ∀ y : A, VTLe a₀ y) {S : A → Prop} (hS : ∀ i, S i → VTPlayer i)
    {PS Cy : A → A × A → Prop}
    (hchain : IsChain VTLe VTPlayer (wideLe VTLe) (WidePosn VTPosn) S ShWt PS Cy) {i : A}
    (hi : MaxPos VTLe VTPlayer i) :
    binNum (wideLe VTLe) (WidePosn VTPosn) (PS i) = ∑ᶠ j ∈ {j : A | S j}, VTWeight j := by
  rw [chain_sound hlin (isLinOrd_wideLe hlin) hS hchain i hi.1, partSum_max hS hi]
  exact finsum_mem_congr rfl fun j _ => binNum_shWt hlin h₀ j

/-- The ordering of a certificate is counted. -/
theorem shapleyOrder_of_cert {ρ : shapleyGuessBlock.Assignment A} (h : ShapleyCert A ρ) :
    ShapleyOrder A (ShOrd ρ) := by
  obtain ⟨hlin, ⟨f, hff, hfp, hfu⟩, hord, hchain, hlose, hwin, -, -⟩ := h
  obtain ⟨a₀, -, h₀'⟩ := exists_minPos (Le := VTLe (A := A)) (Posn := fun _ => True) hlin
    ⟨f, trivial⟩
  have h₀ : ∀ y : A, VTLe a₀ y := fun y => h₀' y trivial
  obtain ⟨imax, himax⟩ := exists_maxPos hlin ⟨f, hfp⟩
  have hS := shSel_player hord.1 hfp hfu
  refine ⟨⟨‹Finite A›, hlin, f, hff, hfp, hfu⟩, hord, fun g hg => ?_⟩
  rw [hfu g hg]
  have t0 : binNum (wideLe VTLe) (WidePosn VTPosn) (ShPS ρ false imax) =
      VTSum (fun x => ShOrd ρ x f) := by
    rw [shChain_total hlin h₀ (hS false) (hchain false) himax, shSel_false hord.1 hff hfu]
    rfl
  have t1 : binNum (wideLe VTLe) (WidePosn VTPosn) (ShPS ρ true imax) =
      VTSum (fun x => ShOrd ρ x f ∨ x = f) := by
    rw [shChain_total hlin h₀ (hS true) (hchain true) himax, shSel_true hord.1 hff hfp hfu]
    rfl
  have hl := (shBelow_iff hlin _ _).mp (hlose imax himax)
  have hw := hwin imax himax
  rw [shBelow_iff hlin, t1, binNum_shQuotaW hlin h₀] at hw
  rw [t0, binNum_shQuotaW hlin h₀] at hl
  exact ⟨fun h => absurd h (Nat.not_le.mpr hl), Nat.not_lt.mp hw⟩

/-- A counted ordering has a certificate. -/
theorem exists_shapleyCert {F : A → A → Prop} (h : ShapleyOrder A F) :
    ∃ PS Cy : Bool → A → A × A → Prop,
      (∀ s, IsChain VTLe VTPlayer (wideLe VTLe) (WidePosn VTPosn) (ShSel F s) ShWt
        (PS s) (Cy s)) ∧ ShapleyCert A (shapleyCertOf F PS Cy) := by
  obtain ⟨⟨-, hlin, f, hff, hfp, hfu⟩, hord, hpiv⟩ := h
  obtain ⟨a₀, -, h₀'⟩ := exists_minPos (Le := VTLe (A := A)) (Posn := fun _ => True) hlin
    ⟨f, trivial⟩
  have h₀ : ∀ y : A, VTLe a₀ y := fun y => h₀' y trivial
  have hwlin : IsLinOrd (wideLe (VTLe (A := A))) := isLinOrd_wideLe hlin
  have hS := shSel_player hord.1 hfp hfu
  have hex : ∀ s, ∃ PS Cy : A → A × A → Prop,
      IsChain VTLe VTPlayer (wideLe VTLe) (WidePosn VTPosn) (ShSel F s) ShWt PS Cy := by
    intro s
    refine exists_chain hlin hwlin (hS s) ?_
    rw [finsum_mem_congr rfl fun j _ => binNum_shWt hlin h₀ j]
    exact finsum_binNum_lt_wide hlin VTBit _
  choose PS Cy hchain using hex
  refine ⟨PS, Cy, hchain, ?_⟩
  have hnmin : ∀ {i j : A}, SuccPos VTLe VTPlayer i j → ¬MinPos VTLe VTPlayer j :=
    fun hij hmin => hij.2.2.2.1 (hlin.2.2.1 _ _ hij.2.2.1 (hmin.2 _ hij.1))
  -- the pinned totals still have the values of the walks
  have hval : ∀ s {i : A}, VTPlayer i →
      binNum (wideLe VTLe) (WidePosn VTPosn) (ShPS (shapleyCertOf F PS Cy) s i) =
        binNum (wideLe VTLe) (WidePosn VTPosn) (PS s i) := fun s i hi =>
    binNum_congr_on fun u hu => and_iff_left ⟨hi, hu⟩
  have ht0 := (hpiv f hff).1
  have ht1 := (hpiv f hff).2
  refine ⟨hlin, ⟨f, hff, hfp, hfu⟩, hord, fun s => ?_, fun i hi => ?_, fun i hi => ?_,
    fun s i u h => h.2, fun s i u h => h.2⟩
  · exact (hchain s).congr (fun i u hi hu => (and_iff_left ⟨hi, hu⟩).symm)
      (fun i j u hij hu => (and_iff_left ⟨hij.2.1, hu, hnmin hij⟩).symm)
  · rw [shBelow_iff hlin, hval false hi.1, shChain_total hlin h₀ (hS false) (hchain false) hi,
      shSel_false hord.1 hff hfu, binNum_shQuotaW hlin h₀]
    exact Nat.not_le.mp ht0
  · rw [shBelow_iff hlin, hval true hi.1, shChain_total hlin h₀ (hS true) (hchain true) hi,
      shSel_true hord.1 hff hfp hfu, binNum_shQuotaW hlin h₀]
    exact Nat.not_lt.mpr ht1

variable (A) in
/-- **The counted orderings are the witnesses of the counting kernel**,
bijectively: a counted ordering has exactly one certificate. -/
noncomputable def shapleyEquiv :
    {ρ : shapleyGuessBlock.Assignment A //
        @Sentence.Realize shSOLang A
          (@sumStructure _ _ A _ (shapleyGuessBlock.structure ρ)) sharpShapleyKernel} ≃
      {F : A → A → Prop // ShapleyOrder A F} where
  toFun ρ := ⟨ShOrd ρ.val, shapleyOrder_of_cert ((realize_sharpShapleyKernel ρ.val).mp ρ.property)⟩
  invFun F := ⟨shapleyCertOf F.val (exists_shapleyCert F.property).choose
      (exists_shapleyCert F.property).choose_spec.choose,
    (realize_sharpShapleyKernel _).mpr (exists_shapleyCert F.property).choose_spec.choose_spec.2⟩
  left_inv := by
    rintro ⟨ρ, hρ⟩
    have hcert := (realize_sharpShapleyKernel ρ).mp hρ
    have hsol := shapleyOrder_of_cert hcert
    obtain ⟨hlin, ⟨f, -, hfp, hfu⟩, hord, hchainρ, -, -, hpin₁, hpin₂⟩ := hcert
    have hchain := (exists_shapleyCert hsol).choose_spec.choose_spec.1
    have hagree := fun s => isChain_agree hlin (isLinOrd_wideLe hlin)
      (shSel_player hord.1 hfp hfu s) (hchain s) (hchainρ s)
    refine Subtype.ext (funext fun idx => ?_)
    cases idx with
    | ord =>
      refine funext fun (w : Fin 2 → A) => ?_
      exact congrArg (ρ .ord) (funext fun k => by fin_cases k <;> rfl)
    | ps s =>
      refine funext fun (w : Fin 3 → A) => propext ?_
      have hw : ρ (.ps s) ![w 0, w 1, w 2] ↔ ρ (.ps s) w :=
        iff_of_eq (congrArg (ρ (.ps s)) (funext fun k => by fin_cases k <;> rfl))
      constructor
      · rintro ⟨h, hi, hp⟩
        exact hw.mp (((hagree s).1 (w 0) (w 1, w 2) hi hp).mp h)
      · intro h
        obtain ⟨hi, hp⟩ := hpin₁ s (w 0) (w 1, w 2) (hw.mpr h)
        exact ⟨((hagree s).1 (w 0) (w 1, w 2) hi hp).mpr (hw.mpr h), hi, hp⟩
    | cy s =>
      refine funext fun (w : Fin 3 → A) => propext ?_
      have hw : ρ (.cy s) ![w 0, w 1, w 2] ↔ ρ (.cy s) w :=
        iff_of_eq (congrArg (ρ (.cy s)) (funext fun k => by fin_cases k <;> rfl))
      constructor
      · rintro ⟨h, hi, hp, hnmin⟩
        obtain ⟨j, hj⟩ := exists_predPos hlin hi hnmin
        exact hw.mp (((hagree s).2 j (w 0) (w 1, w 2) hj hp).mp h)
      · intro h
        obtain ⟨hi, hp, hnmin⟩ := hpin₂ s (w 0) (w 1, w 2) (hw.mpr h)
        obtain ⟨j, hj⟩ := exists_predPos hlin hi hnmin
        exact ⟨((hagree s).2 j (w 0) (w 1, w 2) hj hp).mpr (hw.mpr h), hi, hp, hnmin⟩
  right_inv := fun _ => rfl

end Orderings

/-- **#Shapley–Shubik is in `#P`**: an ordering in which the focus is pivotal
has exactly one certificate of the counting kernel. -/
theorem sharpShapleyShubik_mem_sharpP : SharpShapleyShubik ∈ SharpP :=
  sharpPDefinable_congr (fun A _ _ => Nat.card_congr (shapleyEquiv A))
    (sharpPDefinable_ofKernel shapleyGuessBlock sharpShapleyKernel)

end DescriptiveComplexity
