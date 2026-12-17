/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Counting.Certified
public import DescriptiveComplexity.Counting.UpperBounds
public import DescriptiveComplexity.Numbers.BinRel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import all DescriptiveComplexity.Padding
import all DescriptiveComplexity.Counting.Digits.SetArith
import all DescriptiveComplexity.Counting.Digits.NormalForm
import all DescriptiveComplexity.Counting.Class
import all DescriptiveComplexity.Counting.Quantitative

/-!
# The problems of `#P` are certified

A problem of `#P` counts the witnesses of a kernel. Its certificate is the
count **written in binary**: a block of relation variables whose tuples are
the positions of the digits (`DescriptiveComplexity.cntBlock`), read as a
number along the order (`DescriptiveComplexity.cntVal`). The check that the
certificate is the count is a problem of C₌P, hence of PSPACE: the number the
certificate writes is itself the number of witnesses of a kernel, a witness
being a position of the certificate together with a set of positions below it
(`DescriptiveComplexity.cntKernel`). The output is that same count, which is
in FP since it is read off the certificate by a term of quantitative
first-order logic.

**The theorem**: `DescriptiveComplexity.SharpPDefinable.certDefinable`.
-/

@[expose] public section

namespace DescriptiveComplexity

open FirstOrder

open Language Structure Digits

variable {L : Language.{0, 0}} [L.IsRelational]

/-! ### The certificate: a number in binary -/

/-- The block of `c` relation variables of arity `ℓ`: the groups of digits. -/
@[reducible]
def cntBlock (c ℓ : ℕ) : SOBlock where
  ι := Fin c
  arity _ := ℓ

/-- The positions of the digits. -/
abbrev cntPos (c ℓ : ℕ) (A : Type) : Type := Fin c ×ₗ Lex (Fin ℓ → A)

/-- A certificate, as a set of positions. -/
def cntSet {c ℓ : ℕ} {A : Type} (C : (cntBlock c ℓ).Assignment A) (q : cntPos c ℓ A) : Prop :=
  C (ofLex q).1 (ofLex (ofLex q).2)

open Classical in
/-- **The number a certificate writes**: the sum of the place values of the
positions it holds of. -/
noncomputable def cntVal {c ℓ : ℕ} {A : Type} [LinearOrder A] (C : (cntBlock c ℓ).Assignment A) :
    ℕ :=
  ∑ᶠ q : cntPos c ℓ A, if cntSet C q then 2 ^ orank q else 0

variable {c ℓ : ℕ}

/-- The order symbol of the certificate vocabulary. -/
def cntLe : (certVocab L (cntBlock c ℓ)).Relations 2 :=
  Sum.inl (Sum.inr .le)

/-- The symbol of a group of digits. -/
def cntSym (τ : Fin c) : (certVocab L (cntBlock c ℓ)).Relations ℓ :=
  Sum.inr ⟨τ, rfl⟩

section Lin

variable (L c ℓ)

/-- "The order symbol is a linear order", as a sentence: reflexive,
transitive, antisymmetric, total. -/
noncomputable def cntLinS : (certVocab L (cntBlock c ℓ)).Sentence :=
  Formula.iAlls (Fin 1) (cntLe.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0))) ⊓
    (Formula.iAlls (Fin 3)
      ((cntLe.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊓
        cntLe.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 2))) ⟹
        cntLe.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))) ⊓
    (Formula.iAlls (Fin 2)
      ((cntLe.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊓
        cntLe.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))) ⟹
        Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) ⊓
    Formula.iAlls (Fin 2)
      (cntLe.formula₂ (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) ⊔
        cntLe.formula₂ (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0)))))

variable {L c ℓ}

/-- The relation the order symbol denotes. -/
def cntLeRel (A : Type) [inst : (certVocab L (cntBlock c ℓ)).Structure A] (a b : A) : Prop :=
  @RelMap _ A inst 2 cntLe ![a, b]

omit [L.IsRelational] in
theorem realize_cntLinS (A : Type) [(certVocab L (cntBlock c ℓ)).Structure A] :
    A ⊨ cntLinS L c ℓ ↔ IsLinOrd (cntLeRel (L := L) (c := c) (ℓ := ℓ) A) := by
  simp only [cntLinS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, IsLinOrd, cntLeRel]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun a => h1 ![a], fun a b c hab hbc => h2 ![a, b, c] ⟨hab, hbc⟩,
      fun a b hab hba => h3 ![a, b] ⟨hab, hba⟩, fun a b => h4 ![a, b]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun x => h1 (x 0), fun x h => h2 _ _ _ h.1 h.2, fun x h => h3 _ _ h.1 h.2,
      fun x => h4 (x 0) (x 1)⟩

end Lin

/-! ### Witness counts under a vocabulary map -/

/-- A kernel read in a larger vocabulary, the block passing through. -/
def cntKernelLift {L₁ L₂ : Language.{0, 0}} (Φ : L₁ →ᴸ L₂) (B : SOBlock) :
    L₁.sum B.lang →ᴸ L₂.sum B.lang :=
  LHom.sumMap Φ (LHom.id B.lang)

/-- **A witness count is unchanged by reading the kernel in an expansion.** -/
theorem witnessCount_kernelLift {L₁ L₂ : Language.{0, 0}} (Φ : L₁ →ᴸ L₂) (B : SOBlock)
    (φ : (L₁.sum B.lang).Sentence) (A : Type) [i₁ : L₁.Structure A] [i₂ : L₂.Structure A]
    [h : Φ.IsExpansionOn A] :
    witnessCount (L := L₂) B ((cntKernelLift Φ B).onSentence φ) A =
      witnessCount (L := L₁) B φ A := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun ρ => ?_)
  let := B.structure ρ
  have hexp : @LHom.IsExpansionOn _ _ (cntKernelLift Φ B) A
      (@sumStructure L₁ B.lang A i₁ (B.structure ρ))
      (@sumStructure L₂ B.lang A i₂ (B.structure ρ)) := by
    refine ⟨fun {n} f x => ?_, fun {n} r x => ?_⟩
    · rcases f with f | f
      · exact h.map_onFunction f x
      · exact isEmptyElim f
    · rcases r with r | r
      · exact h.map_onRelation r x
      · rfl
  exact @LHom.realize_onSentence _ _ A
    (@sumStructure L₁ B.lang A i₁ (B.structure ρ))
    (@sumStructure L₂ B.lang A i₂ (B.structure ρ)) (cntKernelLift Φ B) hexp φ

/-! ### The kernel whose witnesses number the certificate's value -/

/-- The block of the kernel: a position (first half) and a set of positions
(second half). -/
abbrev cntKBlock (c ℓ : ℕ) : SOBlock := SOBlock.cons (cntBlock c ℓ) (cntBlock c ℓ)

/-- The vocabulary of the kernel. -/
abbrev cntKVocab (L : Language.{0, 0}) (c ℓ : ℕ) : Language.{0, 0} :=
  (certVocab L (cntBlock c ℓ)).sum (cntKBlock c ℓ).lang

section Kernel

variable (L c ℓ)

/-- The position variable of a group. -/
def kY (τ : Fin c) : (cntKVocab L c ℓ).Relations ℓ := Sum.inr ⟨Sum.inl τ, rfl⟩

/-- The set variable of a group. -/
def kS (τ : Fin c) : (cntKVocab L c ℓ).Relations ℓ := Sum.inr ⟨Sum.inr τ, rfl⟩

/-- The certificate's variable of a group. -/
def kC (τ : Fin c) : (cntKVocab L c ℓ).Relations ℓ := Sum.inl (cntSym τ)

/-- The ordered base, inside the kernel's vocabulary. -/
def kIn : L.sum Language.order →ᴸ cntKVocab L c ℓ :=
  (LHom.sumInl : certVocab L (cntBlock c ℓ) →ᴸ cntKVocab L c ℓ).comp LHom.sumInl

variable {L c ℓ}

/-- An atom at the variables a selector names. -/
def kAtom {γ : Type} (R : (cntKVocab L c ℓ).Relations ℓ) (sel : Fin ℓ → γ) :
    (cntKVocab L c ℓ).Formula γ :=
  Relations.formula R fun j => Term.var (sel j)

/-- A constant formula. -/
def boolF {γ : Type} (P : Prop) [Decidable P] : (cntKVocab L c ℓ).Formula γ :=
  if P then ⊤ else ⊥

/-- The tuple named by one selector is lexicographically below the one named
by the other, in the order of the base. -/
noncomputable def kLexLt {γ : Type} (sel sel' : Fin ℓ → γ) : (cntKVocab L c ℓ).Formula γ :=
  (kIn L c ℓ).onFormula (lexSelLtF (L := L) sel sel')

variable (L c ℓ)

/-- The body of the kernel at a group: the position variable holds exactly at
the parameters, the certificate holds there, and the set variables hold only
below it. -/
noncomputable def cntKernelBody (τ : Fin c) : (cntKVocab L c ℓ).Formula (Empty ⊕ Fin ℓ) :=
  kAtom (kY L c ℓ τ) Sum.inr ⊓ (kAtom (kC L c ℓ τ) Sum.inr ⊓
    (listInf ((List.finRange c).map fun τ' => Formula.iAlls (Fin ℓ)
      (kAtom (kY L c ℓ τ') Sum.inr ⟹ (boolF (τ' = τ) ⊓
        listInf ((List.finRange ℓ).map fun j =>
          Term.equal (Term.var (Sum.inr j)) (Term.var (Sum.inl (Sum.inr j))))))) ⊓
    listInf ((List.finRange c).map fun τ' => Formula.iAlls (Fin ℓ)
      (kAtom (kS L c ℓ τ') Sum.inr ⟹ (boolF (τ' < τ) ⊔
        (boolF (τ' = τ) ⊓ kLexLt Sum.inr (Sum.inl ∘ Sum.inr)))))))

/-- **The kernel**: the order symbol is a linear order, and some group's body
holds at some tuple. -/
noncomputable def cntKernel : (cntKVocab L c ℓ).Sentence :=
  LHom.sumInl.onSentence (cntLinS L c ℓ) ⊓
    listSup ((List.finRange c).map fun τ => Formula.iExs (Fin ℓ) (cntKernelBody L c ℓ τ))

variable {L c ℓ}

/-- The condition the kernel expresses, on an assignment of its block: some
position of the certificate is the only one the first half holds of, and the
second half holds only below it. -/
def KCond {A : Type} [LinearOrder A] (Cat : Fin c → (Fin ℓ → A) → Prop)
    (w : (cntKBlock c ℓ).Assignment A) : Prop :=
  ∃ (τ : Fin c) (p : Fin ℓ → A), w (Sum.inl τ) p ∧ Cat τ p ∧
    (∀ (τ' : Fin c) (q : Fin ℓ → A), w (Sum.inl τ') q → τ' = τ ∧ q = p) ∧
    ∀ (τ' : Fin c) (q : Fin ℓ → A), w (Sum.inr τ') q → τ' < τ ∨ (τ' = τ ∧ toLex q < toLex p)

variable {A : Type} [LinearOrder A] (instV : (certVocab L (cntBlock c ℓ)).Structure A)
  (hord : ∀ a b : A, @cntLeRel L c ℓ A instV a b ↔ a ≤ b)
  (w : (cntKBlock c ℓ).Assignment A)

/-- The base structure, read through the certificate vocabulary. -/
@[instance_reducible]
def kBase : L.Structure A :=
  ((LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ)).comp LHom.sumInl).reduct A

/-- The structure of the kernel's vocabulary. -/
@[instance_reducible]
def cntKStr : (cntKVocab L c ℓ).Structure A :=
  @sumStructure (certVocab L (cntBlock c ℓ)) (cntKBlock c ℓ).lang A instV
    ((cntKBlock c ℓ).structure w)

include hord in
theorem kIn_isExpansionOn :
    @LHom.IsExpansionOn _ _ (kIn L c ℓ) A (@sumOrderStructure L A (kBase instV) _)
      (cntKStr instV w) := by
  refine @LHom.IsExpansionOn.mk _ _ (kIn L c ℓ) A (@sumOrderStructure L A (kBase instV) _)
    (cntKStr instV w) (fun {n} f x => isEmptyElim f) (fun {n} r x => ?_)
  rcases r with r | r
  · rfl
  · cases r
    have hx : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    change (@RelMap _ A instV 2 cntLe x) = (x 0 ≤ x 1)
    rw [hx]
    exact propext (hord (x 0) (x 1))

omit [L.IsRelational] [LinearOrder A] in
theorem realize_kAtom {γ : Type} (R : (cntKVocab L c ℓ).Relations ℓ) (sel : Fin ℓ → γ)
    (v : γ → A) :
    @Formula.Realize _ A (cntKStr instV w) _ (kAtom R sel) v ↔
      @RelMap _ A (cntKStr instV w) ℓ R fun j => v (sel j) := by
  let := cntKStr instV w
  exact Formula.realize_rel

omit [L.IsRelational] [LinearOrder A] in
theorem realize_boolF {γ : Type} (P : Prop) [Decidable P] (v : γ → A) :
    @Formula.Realize _ A (cntKStr instV w) _ (boolF (L := L) (c := c) (ℓ := ℓ) P) v ↔ P := by
  let := cntKStr instV w
  unfold boolF
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Formula.realize_top.mpr trivial⟩
  · exact ⟨fun hf => (Formula.realize_bot.mp hf).elim, fun hp => absurd hp h⟩

include hord in
theorem realize_kLexLt {γ : Type} (sel sel' : Fin ℓ → γ) (v : γ → A) :
    @Formula.Realize _ A (cntKStr instV w) _ (kLexLt sel sel') v ↔
      toLex (v ∘ sel) < toLex (v ∘ sel') := by
  have hexp := kIn_isExpansionOn instV hord w
  let : L.Structure A := kBase instV
  exact (@LHom.realize_onFormula _ _ A (@sumOrderStructure L A (kBase instV) _) _
    (cntKStr instV w) (kIn L c ℓ) hexp _ v).trans (realize_lexSelLtF (L := L) (v := v) sel sel')

include hord in
/-- The body at a group and a tuple. -/
theorem realize_cntKernelBody (τ : Fin c) (p : Fin ℓ → A) :
    @Formula.Realize _ A (cntKStr instV w) _ (cntKernelBody L c ℓ τ) (Sum.elim default p) ↔
      w (Sum.inl τ) p ∧ @RelMap _ A instV ℓ (cntSym τ) p ∧
        (∀ (τ' : Fin c) (q : Fin ℓ → A), w (Sum.inl τ') q → τ' = τ ∧ q = p) ∧
        ∀ (τ' : Fin c) (q : Fin ℓ → A), w (Sum.inr τ') q →
          τ' < τ ∨ (τ' = τ ∧ toLex q < toLex p) := by
  let := cntKStr instV w
  rw [cntKernelBody, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
    realize_kAtom, realize_kAtom, realize_listInf, realize_listInf]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · intro h τ' q hq
      have h' := h _ (List.mem_map.mpr ⟨τ', List.mem_finRange τ', rfl⟩)
      rw [Formula.realize_iAlls] at h'
      have h'' := h' q
      rw [Formula.realize_imp, Formula.realize_inf, realize_kAtom, realize_boolF,
        realize_listInf] at h''
      obtain ⟨hτ, hp⟩ := h'' hq
      refine ⟨hτ, funext fun j => ?_⟩
      have := hp _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      exact Formula.realize_equal.mp this
    · intro h φ hφ
      obtain ⟨τ', -, rfl⟩ := List.mem_map.mp hφ
      rw [Formula.realize_iAlls]
      intro q
      rw [Formula.realize_imp, Formula.realize_inf, realize_kAtom, realize_boolF,
        realize_listInf]
      intro hq
      obtain ⟨hτ, hp⟩ := h τ' q hq
      refine ⟨hτ, fun ψ hψ => ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hψ
      exact Formula.realize_equal.mpr (congrFun hp j)
  · constructor
    · intro h τ' q hq
      have h' := h _ (List.mem_map.mpr ⟨τ', List.mem_finRange τ', rfl⟩)
      rw [Formula.realize_iAlls] at h'
      have h'' := h' q
      rw [Formula.realize_imp, Formula.realize_sup, Formula.realize_inf, realize_kAtom,
        realize_boolF, realize_boolF, realize_kLexLt instV hord] at h''
      exact h'' hq
    · intro h φ hφ
      obtain ⟨τ', -, rfl⟩ := List.mem_map.mp hφ
      rw [Formula.realize_iAlls]
      intro q
      rw [Formula.realize_imp, Formula.realize_sup, Formula.realize_inf, realize_kAtom,
        realize_boolF, realize_boolF, realize_kLexLt instV hord]
      exact h τ' q

include hord in
/-- **The kernel holds exactly when the condition does**, the order symbol
being a linear order. -/
theorem realize_cntKernel :
    @Sentence.Realize _ A (cntKStr instV w) (cntKernel L c ℓ) ↔
      KCond (fun τ p => @RelMap _ A instV ℓ (cntSym τ) p) w := by
  let := cntKStr instV w
  rw [cntKernel, Sentence.Realize, Formula.realize_inf, realize_listSup]
  have hlin : @Formula.Realize _ A (cntKStr instV w) _
      (LHom.sumInl.onSentence (cntLinS L c ℓ)) default := by
    refine (@LHom.realize_onSentence _ _ A instV (cntKStr instV w) LHom.sumInl
      (@LHom.sumInl_isExpansionOn _ _ A instV ((cntKBlock c ℓ).structure w)) _).mpr ?_
    refine (realize_cntLinS (L := L) (c := c) (ℓ := ℓ) A).mpr ?_
    refine ⟨fun a => (hord a a).mpr le_rfl, fun a b c hab hbc => (hord a c).mpr
      (le_trans ((hord a b).mp hab) ((hord b c).mp hbc)), fun a b hab hba =>
      le_antisymm ((hord a b).mp hab) ((hord b a).mp hba), fun a b => ?_⟩
    rcases le_total a b with h | h
    · exact Or.inl ((hord a b).mpr h)
    · exact Or.inr ((hord b a).mpr h)
  refine ⟨fun ⟨_, _, hφ, hr⟩ => ?_, fun h => ⟨hlin, ?_⟩⟩
  · obtain ⟨τ, -, rfl⟩ := List.mem_map.mp hφ
    rw [Formula.realize_iExs] at hr
    obtain ⟨p, hp⟩ := hr
    exact ⟨τ, p, (realize_cntKernelBody instV hord w τ p).mp hp⟩
  · obtain ⟨τ, p, hp⟩ := h
    refine ⟨_, List.mem_map.mpr ⟨τ, List.mem_finRange τ, rfl⟩, ?_⟩
    rw [Formula.realize_iExs]
    exact ⟨p, (realize_cntKernelBody instV hord w τ p).mpr hp⟩

end Kernel

/-! ### Counting the witnesses -/

section Count

variable {A : Type} [LinearOrder A]

/-- The sets of positions below a position number two to its rank. -/
private theorem card_subsets_below [Finite A] (q₀ : cntPos c ℓ A) :
    Nat.card {S : cntPos c ℓ A → Prop // ∀ q, S q → q < q₀} = 2 ^ orank q₀ := by
  have e : {S : cntPos c ℓ A → Prop // ∀ q, S q → q < q₀} ≃
      ({q : cntPos c ℓ A // q < q₀} → Prop) :=
    { toFun := fun S x => S.val x.val
      invFun := fun T => ⟨fun q => ∃ h : q < q₀, T ⟨q, h⟩, fun _ h => h.1⟩
      left_inv := fun ⟨S, hS⟩ => Subtype.ext (funext fun q =>
        propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨hS q h, h⟩⟩)
      right_inv := fun T => funext fun ⟨q, hq⟩ =>
        propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨hq, h⟩⟩ }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_congr Equiv.propEquivBool,
    Nat.card_eq_fintype_card, Fintype.card_bool, orank, ← Nat.card_coe_set_eq]
  rfl

/-- The witness made of a position and a set of positions. -/
def kWit (q₀ : cntPos c ℓ A) (S : cntPos c ℓ A → Prop) :
    (cntKBlock c ℓ).Assignment A :=
  consAssign (fun τ p => toLex (τ, toLex p) = q₀) fun τ p => S (toLex (τ, toLex p))

omit [LinearOrder A] in
theorem kWit_inl (q₀ : cntPos c ℓ A) (S : cntPos c ℓ A → Prop) (τ : Fin c)
    (p : Fin ℓ → A) : kWit q₀ S (Sum.inl τ) p ↔ toLex (τ, toLex p) = q₀ :=
  Iff.rfl

omit [LinearOrder A] in
theorem kWit_inr (q₀ : cntPos c ℓ A) (S : cntPos c ℓ A → Prop) (τ : Fin c)
    (p : Fin ℓ → A) : kWit q₀ S (Sum.inr τ) p ↔ S (toLex (τ, toLex p)) :=
  Iff.rfl

omit [LinearOrder A] in
/-- Two positions are equal when their groups and tuples are. -/
theorem pos_ext_iff (τ τ' : Fin c) (p p' : Fin ℓ → A) :
    (toLex (τ, toLex p) : cntPos c ℓ A) = toLex (τ', toLex p') ↔ τ = τ' ∧ p = p' := by
  constructor
  · intro h
    have h' := congrArg ofLex h
    exact ⟨congrArg Prod.fst h', congrArg ofLex (congrArg Prod.snd h')⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pos_lt_iff (τ τ' : Fin c) (p p' : Fin ℓ → A) :
    (toLex (τ, toLex p) : cntPos c ℓ A) < toLex (τ', toLex p') ↔
      τ < τ' ∨ (τ = τ' ∧ toLex p < toLex p') :=
  Prod.Lex.toLex_lt_toLex

private theorem kCond_kWit (Cat : Fin c → (Fin ℓ → A) → Prop) (q₀ : cntPos c ℓ A)
    (hq : cntSet Cat q₀) (S : cntPos c ℓ A → Prop) (hS : ∀ q, S q → q < q₀) :
    KCond Cat (kWit q₀ S) := by
  refine ⟨(ofLex q₀).1, ofLex (ofLex q₀).2, rfl, hq, fun τ' q h => ?_, fun τ' q h => ?_⟩
  · exact (pos_ext_iff _ _ _ _).mp ((kWit_inl q₀ S τ' q).mp h)
  · exact (pos_lt_iff _ _ _ _).mp (hS _ ((kWit_inr q₀ S τ' q).mp h))

/-- **The witnesses of the condition number the certificate's value.** -/
theorem card_kCond [Finite A] (Cat : Fin c → (Fin ℓ → A) → Prop) :
    Nat.card {w : (cntKBlock c ℓ).Assignment A // KCond Cat w} = cntVal (c := c) (ℓ := ℓ) Cat := by
  classical
  let F : (Σ q₀ : {q : cntPos c ℓ A // cntSet Cat q},
      {S : cntPos c ℓ A → Prop // ∀ q, S q → q < q₀.val}) → {w // KCond Cat w} :=
    fun x => ⟨kWit x.fst.val x.snd.val,
      kCond_kWit Cat x.fst.val x.fst.property x.snd.val x.snd.property⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨q₀, hq⟩, S, hS⟩ ⟨⟨q₀', hq'⟩, S', hS'⟩ h
      have h' := congrArg Subtype.val h
      change kWit q₀ S = kWit q₀' S' at h'
      have hq0 : q₀ = q₀' := by
        have := congrFun (congrFun h' (Sum.inl (ofLex q₀).1)) (ofLex (ofLex q₀).2)
        exact (kWit_inl q₀' S' _ _).mp ((iff_of_eq this).mp rfl)
      subst hq0
      have hS0 : S = S' := funext fun q =>
        congrFun (congrFun h' (Sum.inr (ofLex q).1)) (ofLex (ofLex q).2)
      subst hS0
      rfl
    · rintro ⟨w, τ, p, hY, hC, huniq, hbound⟩
      refine ⟨⟨⟨toLex (τ, toLex p), hC⟩, ⟨fun q => w (Sum.inr (ofLex q).1) (ofLex (ofLex q).2),
        fun q hq => ?_⟩⟩, ?_⟩
      · exact (pos_lt_iff _ _ _ _).mpr (hbound _ _ hq)
      · refine Subtype.ext (funext fun i => ?_)
        rcases i with τ' | τ'
        · funext q
          refine propext ((kWit_inl (toLex (τ, toLex p))
            (fun q => w (Sum.inr (ofLex q).1) (ofLex (ofLex q).2)) τ' q).trans
            ⟨fun h => ?_, fun h => ?_⟩)
          · obtain ⟨rfl, rfl⟩ := (pos_ext_iff _ _ _ _).mp h
            exact hY
          · obtain ⟨rfl, rfl⟩ := huniq τ' q h
            rfl
        · rfl
  let := Fintype.ofFinite (cntPos c ℓ A)
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma]
  simp only [card_subsets_below]
  unfold cntVal
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter,
    Finset.sum_subtype (p := cntSet Cat) (Finset.univ.filter (cntSet Cat)) (fun q => by simp)]

end Count

/-! ### The value, group by group -/

section Groups

variable {A : Type} [LinearOrder A] [Finite A]

open Classical in
/-- **The value of a certificate, group by group**: the sum, over the groups,
of the number the group writes, shifted by the place value of the group. -/
theorem cntVal_eq_groups (C : Fin c → (Fin ℓ → A) → Prop) :
    cntVal (c := c) (ℓ := ℓ) C = ∑ τ : Fin c, 2 ^ ((τ : ℕ) * Nat.card (Lex (Fin ℓ → A))) *
      ∑ᶠ p : Lex (Fin ℓ → A), if C τ (ofLex p) then 2 ^ orank p else 0 := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (Lex (Fin ℓ → A))
  let := Fintype.ofFinite (cntPos c ℓ A)
  unfold cntVal
  rw [finsum_eq_sum_of_fintype,
    ← Fintype.sum_equiv (toLex : Fin c × Lex (Fin ℓ → A) ≃ cntPos c ℓ A)
      (fun x => if cntSet C (toLex x) then 2 ^ orank (toLex x) else 0) _ fun _ => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [orank_prodLex, orank_fin, pow_add]
  change (if C τ (ofLex p) then _ else 0) = _
  split_ifs <;> simp

end Groups

/-! ### The check and the output -/

section Problems

variable (L c ℓ)

/-- The kernel of a problem of `#P`, read in the certificate vocabulary. -/
noncomputable def cntSharpKernel (B₀ : SOBlock)
    (φ : ((L.sum Language.order).sum B₀.lang).Sentence) :
    ((certVocab L (cntBlock c ℓ)).sum B₀.lang).Sentence :=
  (cntKernelLift (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ)) B₀).onSentence φ

/-- **The check**: the witnesses of the problem's kernel are as many as those
of the certificate's kernel. -/
noncomputable def cntChk (B₀ : SOBlock) (φ : ((L.sum Language.order).sum B₀.lang).Sentence) :
    DecisionProblem (certVocab L (cntBlock c ℓ)) where
  Holds A inst :=
    @witnessCount (certVocab L (cntBlock c ℓ)) B₀ (cntSharpKernel L c ℓ B₀ φ) A inst =
      @witnessCount (certVocab L (cntBlock c ℓ)) (cntKBlock c ℓ) (cntKernel L c ℓ) A inst
  iso_invariant := fun e => by
    rw [witnessCount_iso B₀ _ e, witnessCount_iso (cntKBlock c ℓ) _ e]

/-- **The output**: the number the certificate writes, as a witness count. -/
noncomputable def cntOut : CountingProblem (certVocab L (cntBlock c ℓ)) where
  Count A inst :=
    @witnessCount (certVocab L (cntBlock c ℓ)) (cntKBlock c ℓ) (cntKernel L c ℓ) A inst
  iso_invariant := fun e => witnessCount_iso (cntKBlock c ℓ) _ e

/-- The check is in C₌P. -/
theorem cntChk_mem_CeqP (B₀ : SOBlock) (φ : ((L.sum Language.order).sum B₀.lang).Sentence) :
    cntChk L c ℓ B₀ φ ∈ CeqP := by
  refine ⟨B₀, (cntKernelLift LHom.sumInl B₀).onSentence (cntSharpKernel L c ℓ B₀ φ),
    cntKBlock c ℓ, (cntKernelLift LHom.sumInl (cntKBlock c ℓ)).onSentence (cntKernel L c ℓ),
    fun A _ _ _ _ => ⟨trivial, ?_⟩⟩
  rw [witnessCount_kernelLift, witnessCount_kernelLift]
  exact Iff.rfl

/-- The check is in PSPACE. -/
theorem cntChk_mem_PSPACE (B₀ : SOBlock) (φ : ((L.sum Language.order).sum B₀.lang).Sentence) :
    cntChk L c ℓ B₀ φ ∈ PSPACE :=
  CeqP_subset_PSPACE (cntChk_mem_CeqP L c ℓ B₀ φ)

/-! #### The output is in FP -/

/-- The atom of a group at the bound tuple. -/
def cntAtom (τ : Fin c) : (certVocab L (cntBlock c ℓ)).Formula (Empty ⊕ Fin ℓ) :=
  Relations.formula (cntSym τ) fun j => Term.var (Sum.inr j)

/-- **The term reading the value off the certificate**: the order symbol is a
linear order, times the sum over the groups of the number each writes, read
along the order symbol. -/
noncomputable def cntTerm : QTerm (certVocab L (cntBlock c ℓ)) Empty :=
  .mul (.ind (cntLinS L c ℓ))
    (QTerm.listSum (List.ofFn fun τ : Fin c =>
      .mul (.prod ℓ (.const (2 ^ (τ : ℕ))))
        (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ))
          (cntAtom L c ℓ τ))))

/-- The term vocabulary of the output's definition. -/
abbrev cntOutVocab : Language.{0, 0} :=
  ((certVocab L (cntBlock c ℓ)).sum Language.order).sum SOBlock.trivial.lang

/-- The certificate vocabulary inside the term vocabulary. -/
def cntOutIn : certVocab L (cntBlock c ℓ) →ᴸ cntOutVocab L c ℓ :=
  LHom.sumInl.comp LHom.sumInl

variable {L c ℓ}

variable {A : Type} (instV : (certVocab L (cntBlock c ℓ)).Structure A)

/-- The order symbol read as the order: the base structure of the term, when
the order symbol is the order. -/
theorem cntSym_isExpansionOn [LinearOrder A]
    (hord : ∀ a b : A, @cntLeRel L c ℓ A instV a b ↔ a ≤ b) :
    @LHom.IsExpansionOn _ _ (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ)) A
      (@sumOrderStructure L A (kBase instV) _) instV := by
  refine @LHom.IsExpansionOn.mk _ _ (LHom.sumInl : L.sum Language.order →ᴸ
    certVocab L (cntBlock c ℓ)) A (@sumOrderStructure L A (kBase instV) _) instV
    (fun {n} f x => isEmptyElim f) (fun {n} r x => ?_)
  rcases r with r | r
  · rfl
  · cases r
    have hx : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    change (@RelMap _ A instV 2 cntLe x) = (x 0 ≤ x 1)
    rw [hx]
    exact propext (hord (x 0) (x 1))

/-- The value of the term, the order symbol being the order. -/
theorem value_cntTerm [LinearOrder A] [Finite A]
    (hord : ∀ a b : A, @cntLeRel L c ℓ A instV a b ↔ a ≤ b) :
    @QTerm.value _ (cntTerm L c ℓ) A instV =
      cntVal (c := c) (ℓ := ℓ) fun τ p => @RelMap _ A instV ℓ (cntSym τ) p := by
  classical
  have hlin : @Formula.Realize _ A instV _ (cntLinS L c ℓ) default := by
    refine (realize_cntLinS (L := L) (c := c) (ℓ := ℓ) A).mpr ?_
    refine ⟨fun a => (hord a a).mpr le_rfl, fun a b c hab hbc => (hord a c).mpr
      (le_trans ((hord a b).mp hab) ((hord b c).mp hbc)), fun a b hab hba =>
      le_antisymm ((hord a b).mp hab) ((hord b a).mp hba), fun a b => ?_⟩
    rcases le_total a b with h | h
    · exact Or.inl ((hord a b).mpr h)
    · exact Or.inr ((hord b a).mpr h)
  let V : Fin c → ℕ := fun τ =>
    ∑ᶠ p : Lex (Fin ℓ → A), if @RelMap _ A instV ℓ (cntSym τ) (ofLex p) then 2 ^ orank p else 0
  have hV : ∀ τ, V τ < 2 ^ Nat.card (Lex (Fin ℓ → A)) ∧
      ∀ p, bitsOf (V τ) p ↔ @RelMap _ A instV ℓ (cntSym τ) (ofLex p) := fun τ =>
    finsum_place_spec (P := Lex (Fin ℓ → A)) fun p => @RelMap _ A instV ℓ (cntSym τ) (ofLex p)
  have hexp := cntSym_isExpansionOn instV hord
  have hread : ∀ τ, @QTerm.eval _ A instV _
      (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ))
        (cntAtom L c ℓ τ)) (default : Empty → A) = V τ := by
    intro τ
    refine @Digits.eval_readT L (certVocab L (cntBlock c ℓ)) LHom.sumInl ℓ Empty A (kBase instV) _
      instV hexp _ (cntAtom L c ℓ τ) (default : Empty → A) (V τ) (fun p => ?_) (hV τ).1
    refine Formula.realize_rel.trans ?_
    exact Iff.trans Iff.rfl ((hV τ).2 (toLex p)).symm
  have hpow : ∀ τ : Fin c, @QTerm.eval _ A instV _
      (QTerm.prod ℓ (QTerm.const (2 ^ (τ : ℕ)))) (default : Empty → A) =
        2 ^ ((τ : ℕ) * Nat.card (Lex (Fin ℓ → A))) := by
    intro τ
    let := Fintype.ofFinite A
    change ∏ᶠ _ : Fin ℓ → A, 2 ^ (τ : ℕ) = 2 ^ ((τ : ℕ) * Nat.card (Fin ℓ → A))
    rw [finprod_eq_prod_of_fintype, Finset.prod_const, Finset.card_univ, ← pow_mul,
      Nat.card_eq_fintype_card]
  have hterm : ∀ τ : Fin c, @QTerm.eval _ A instV _
      (QTerm.mul (QTerm.prod ℓ (QTerm.const (2 ^ (τ : ℕ))))
        (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ))
          (cntAtom L c ℓ τ))) default =
        2 ^ ((τ : ℕ) * Nat.card (Lex (Fin ℓ → A))) * V τ := by
    intro τ
    change @QTerm.eval _ A instV _ (QTerm.prod ℓ (QTerm.const (2 ^ (τ : ℕ))))
      (default : Empty → A) * @QTerm.eval _ A instV _
        (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ))
          (cntAtom L c ℓ τ)) default = _
    rw [hpow, hread]
  change (if @Formula.Realize _ A instV _ (cntLinS L c ℓ) default then 1 else 0) *
    @QTerm.eval _ A instV _ (QTerm.listSum (List.ofFn fun τ : Fin c =>
      QTerm.mul (QTerm.prod ℓ (QTerm.const (2 ^ (τ : ℕ))))
        (Digits.readT (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ))
          (cntAtom L c ℓ τ)))) default = _
  rw [ite_eq_left hlin, one_mul, QTerm.eval_listSum, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, hterm]
  exact (cntVal_eq_groups _).symm

/-- The structure of the term vocabulary. -/
@[instance_reducible]
def cntOutStr [LinearOrder A] : (cntOutVocab L c ℓ).Structure A :=
  @sumStructure ((certVocab L (cntBlock c ℓ)).sum Language.order) SOBlock.trivial.lang A
    (@sumOrderStructure (certVocab L (cntBlock c ℓ)) A instV _)
    (SOBlock.trivial.structure (lfpAssign ([] : List (HornClause
      ((certVocab L (cntBlock c ℓ)).sum Language.order) SOBlock.trivial 0))))

theorem cntOutIn_isExpansionOn [LinearOrder A] :
    @LHom.IsExpansionOn _ _ (cntOutIn L c ℓ) A instV (cntOutStr instV) :=
  @LHom.IsExpansionOn.mk _ _ (cntOutIn L c ℓ) A instV (cntOutStr instV)
    (fun {_} f _ => isEmptyElim f) (fun {_} _ _ => rfl)

/-- **The output is in FP.** -/
theorem cntOut_mem_FP : cntOut L c ℓ ∈ FP := by
  classical
  refine ⟨⟨SOBlock.trivial, 0, [], QTerm.onTerm (cntOutIn L c ℓ) (cntTerm L c ℓ)⟩,
    fun A instV _ _ _ => ?_⟩
  change @witnessCount (certVocab L (cntBlock c ℓ)) (cntKBlock c ℓ) (cntKernel L c ℓ) A instV =
    @QTerm.value _ (QTerm.onTerm (cntOutIn L c ℓ) (cntTerm L c ℓ)) A (cntOutStr instV)
  have := cntOutIn_isExpansionOn instV
  rw [QTerm.value, QTerm.eval_onTerm]
  change _ = @QTerm.value _ (cntTerm L c ℓ) A instV
  by_cases hlin : IsLinOrd (@cntLeRel L c ℓ A instV)
  · let ord : LinearOrder A := hlin.toLinearOrder
    have hord : ∀ a b : A, @cntLeRel L c ℓ A instV a b ↔ a ≤ b := fun a b => Iff.rfl
    rw [value_cntTerm instV hord]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun w =>
      realize_cntKernel instV hord w)).trans (card_kCond _)
  · have hw : ∀ w : (cntKBlock c ℓ).Assignment A,
        ¬@Sentence.Realize _ A (cntKStr instV w) (cntKernel L c ℓ) := by
      intro w h
      let := cntKStr instV w
      rw [cntKernel, Sentence.Realize, Formula.realize_inf] at h
      refine hlin ((realize_cntLinS (L := L) (c := c) (ℓ := ℓ) A).mp ?_)
      exact (@LHom.realize_onSentence _ _ A instV (cntKStr instV w) LHom.sumInl
        (@LHom.sumInl_isExpansionOn _ _ A instV ((cntKBlock c ℓ).structure w)) _).mp h.1
    have h0 : @witnessCount (certVocab L (cntBlock c ℓ)) (cntKBlock c ℓ) (cntKernel L c ℓ) A
        instV = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun w => hw w.val w.property⟩)
    rw [h0]
    have hl : ¬@Formula.Realize _ A instV _ (cntLinS L c ℓ) default := fun h =>
      hlin ((realize_cntLinS (L := L) (c := c) (ℓ := ℓ) A).mp h)
    change 0 = (if @Formula.Realize _ A instV _ (cntLinS L c ℓ) default then 1 else 0) * _
    rw [ite_eq_right hl, zero_mul]

end Problems

/-! ### The bound, and the theorem -/

section Main

variable {A : Type} [Finite A] [Nonempty A]

omit [L.IsRelational] in
/-- A witness count is below two to the number of positions of the
certificate: there are fewer assignments than that. -/
theorem witnessCount_lt_pos (B₀ : SOBlock) (φ : ((L.sum Language.order).sum B₀.lang).Sentence)
    [L.Structure A] [LinearOrder A] :
    witnessCount B₀ φ A <
      2 ^ Nat.card (cntPos (Nat.card B₀.ι + 1) (blockArityBound B₀) A) := by
  classical
  let := Fintype.ofFinite B₀.ι
  let := Fintype.ofFinite A
  have h1 : witnessCount B₀ φ A ≤ Nat.card (B₀.Assignment A) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h2 : Nat.card (B₀.Assignment A) = 2 ^ Nat.card (Σ i : B₀.ι, Fin (B₀.arity i) → A) := by
    change Nat.card (∀ i : B₀.ι, (Fin (B₀.arity i) → A) → Prop) = _
    rw [Nat.card_congr (Equiv.piCurry fun (i : B₀.ι) (_ : Fin (B₀.arity i) → A) => Prop).symm,
      Nat.card_fun, Nat.card_congr Equiv.propEquivBool, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  have h3 : Nat.card (Σ i : B₀.ι, Fin (B₀.arity i) → A) <
      (Nat.card B₀.ι + 1) * Nat.card A ^ blockArityBound B₀ := by
    rw [Nat.card_sigma]
    have hn : 1 ≤ Nat.card A := Nat.card_pos
    have hle : ∑ i : B₀.ι, Nat.card (Fin (B₀.arity i) → A) ≤
        ∑ _i : B₀.ι, Nat.card A ^ blockArityBound B₀ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Nat.card_fun, Nat.card_fin]
      exact Nat.pow_le_pow_right hn (arity_le_blockArityBound B₀ i)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hle
    have hpos : 0 < Nat.card A ^ blockArityBound B₀ := pow_pos hn _
    calc _ ≤ Nat.card B₀.ι * Nat.card A ^ blockArityBound B₀ := hle
      _ < (Nat.card B₀.ι + 1) * Nat.card A ^ blockArityBound B₀ := by
        rw [add_mul, one_mul]
        exact Nat.lt_add_of_pos_right hpos
  have h4 : Nat.card (cntPos (Nat.card B₀.ι + 1) (blockArityBound B₀) A) =
      (Nat.card B₀.ι + 1) * Nat.card A ^ blockArityBound B₀ := by
    rw [show Nat.card (cntPos (Nat.card B₀.ι + 1) (blockArityBound B₀) A) =
      Nat.card (Fin (Nat.card B₀.ι + 1) × Lex (Fin (blockArityBound B₀) → A)) from rfl,
      Nat.card_prod, Nat.card_fin, card_lex_tuple]
  rw [h4]
  exact lt_of_le_of_lt (h1.trans h2.le) (Nat.pow_lt_pow_right (by norm_num) h3)

variable [L.Structure A] [LinearOrder A]

omit [L.IsRelational] [Finite A] [Nonempty A] in
/-- At an instance with its order, the problem's kernel counts what it counts
over the base. -/
theorem witnessCount_cntSharpKernel (B₀ : SOBlock)
    (φ : ((L.sum Language.order).sum B₀.lang).Sentence) (C : (cntBlock c ℓ).Assignment A) :
    @witnessCount (certVocab L (cntBlock c ℓ)) B₀ (cntSharpKernel L c ℓ B₀ φ) A (certInst C) =
      witnessCount B₀ φ A :=
  @witnessCount_kernelLift _ _ (LHom.sumInl : L.sum Language.order →ᴸ certVocab L (cntBlock c ℓ))
    B₀ φ A _ (certInst C) (@LHom.sumInl_isExpansionOn _ _ A _ ((cntBlock c ℓ).structure C))

omit [Nonempty A] in
/-- At an instance with its order, the certificate's kernel counts the value
the certificate writes. -/
theorem witnessCount_cntKernel (C : (cntBlock c ℓ).Assignment A) :
    @witnessCount (certVocab L (cntBlock c ℓ)) (cntKBlock c ℓ) (cntKernel L c ℓ) A (certInst C) =
      cntVal C := by
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun w =>
    realize_cntKernel (certInst C) (fun _ _ => Iff.rfl) w)).trans (card_kCond _)

end Main

/-- **The problems of `#P` are certified**: the certificate is the count in
binary, the check compares two witness counts, and the output reads the count
off the certificate. -/
theorem SharpPDefinable.certDefinable {E : CountingProblem L} (h : SharpPDefinable E) :
    CertDefinable E := by
  obtain ⟨B₀, φ, hφ⟩ := h
  refine ⟨{ B := cntBlock (Nat.card B₀.ι + 1) (blockArityBound B₀)
            chk := cntChk L _ _ B₀ φ
            out := cntOut L _ _
            chk_mem := cntChk_mem_PSPACE L _ _ B₀ φ
            out_mem := cntOut_mem_FP
            exists_cert := fun A _ _ _ _ => ?_
            correct := fun A _ _ _ _ C hC => ?_ }⟩
  · let C₀ : (cntBlock (Nat.card B₀.ι + 1) (blockArityBound B₀)).Assignment A :=
      fun τ p => bitsOf (E A) (toLex (τ, toLex p))
    refine ⟨C₀, ?_⟩
    change @witnessCount _ B₀ (cntSharpKernel L _ _ B₀ φ) A (certInst C₀) =
      @witnessCount _ (cntKBlock _ _) (cntKernel L _ _) A (certInst C₀)
    rw [witnessCount_cntSharpKernel, witnessCount_cntKernel, ← hφ A]
    unfold cntVal
    exact (finsum_bitsOf (hφ A ▸ witnessCount_lt_pos B₀ φ)).symm
  · change @witnessCount _ B₀ (cntSharpKernel L _ _ B₀ φ) A (certInst C) =
      @witnessCount _ (cntKBlock _ _) (cntKernel L _ _) A (certInst C) at hC
    change @witnessCount _ (cntKBlock _ _) (cntKernel L _ _) A (certInst C) = E A
    rw [witnessCount_cntSharpKernel, ← hφ A] at hC
    rw [witnessCount_cntKernel] at hC ⊢
    exact hC.symm

end DescriptiveComplexity
