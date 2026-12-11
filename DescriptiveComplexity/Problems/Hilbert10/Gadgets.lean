/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Senellart
-/
module

public import DescriptiveComplexity.Diophantine.Partrec
public import DescriptiveComplexity.Problems.CodeHalt.WellFormed
public import DescriptiveComplexity.Problems.Hilbert10.System

/-!
# The equations of a node of a syntax tree

The reduction of `DescriptiveComplexity.WFCODEHALT` to
`DescriptiveComplexity.HILBERT10` gives every node `x` of the tree an unknown
`e x` meant to hold the *number of the code* the node draws, plus one, and `0`
when the node draws nothing. This file lists the relations the equations
drawn at a node enforce between its unknown and those of its children
(`DescriptiveComplexity.Hilbert10.gadgetRel`), proves each of them Diophantine, and
fixes once and for all a system of elementary equations for each
(`DescriptiveComplexity.Hilbert10.gcs`).

* **A marked node** (`DescriptiveComplexity.Hilbert10.NodeRel`): either the unknown is
  `0`, or it is the number of a code with the constructor of the mark whose
  arguments are numbered by the unknowns of the children.
  `Nat.Partrec.Code.encodeCode` is a polynomial in the pairing function, so
  this is Diophantine with no more than Mathlib's closure properties.
* **A node that cannot draw a code** – no mark, or a missing child: the
  unknown is `0`.
* **The root**: the unknown is the number, plus one, of a code *halting on
  `0`*. This is the one place the theorem of Davis, Putnam, Robinson and
  Matiyasevich is used (`DescriptiveComplexity.rePred_dioph`): the halting
  codes are recursively enumerable, hence Diophantine.
* **An ill-formed instance**: the empty relation.

The system of each relation comes out of an existence theorem
(`DescriptiveComplexity.Hilbert10.dioph_system`), and is chosen once: it is *constant*
data, the same at every instance, which is what lets the defining formulas of
the interpretation name its equations.
-/

@[expose] public section

namespace DescriptiveComplexity

namespace Hilbert10

open Nat.Partrec (Code)

open Nat.Partrec.Code (eval)

open Encodable Denumerable

open Dioph Fin2 Vector3

open scoped Dioph

/-! ### The relations -/

/-- The unknowns of a node that its equations relate: its own and, read
through the child relations, those of its two children. -/
inductive Port
  /-- The unknown of the node itself. -/
  | e
  /-- A copy of the unknown of the first child. -/
  | a1
  /-- A copy of the unknown of the second child. -/
  | a2
  deriving DecidableEq

instance : Fintype Port := ⟨{.e, .a1, .a2}, by intro x; cases x <;> simp⟩

instance : Inhabited Port := ⟨.e⟩

/-- The kinds of systems drawn at a node. -/
inductive HGadget
  /-- The node carries a constructor mark. -/
  | mark (t : CodeTag)
  /-- The node cannot draw a code. -/
  | zero
  /-- The node is the root. -/
  | root
  /-- The instance is ill formed. -/
  | bad

instance : Finite HGadget :=
  Finite.of_surjective
    (fun o : Option (Option (Option CodeTag)) =>
      match o with
      | some (some (some t)) => HGadget.mark t
      | some (some none) => HGadget.zero
      | some none => HGadget.root
      | none => HGadget.bad)
    (by
      intro g
      cases g with
      | mark t => exact ⟨some (some (some t)), rfl⟩
      | zero => exact ⟨some (some none), rfl⟩
      | root => exact ⟨some none, rfl⟩
      | bad => exact ⟨none, rfl⟩)

/-- The unknowns of the children hold the numbers of the arguments of the
code, plus one. -/
def ChildRel : Code → ℕ → ℕ → Prop
  | .pair cf cg, e1, e2 => e1 = encode cf + 1 ∧ e2 = encode cg + 1
  | .comp cf cg, e1, e2 => e1 = encode cf + 1 ∧ e2 = encode cg + 1
  | .prec cf cg, e1, e2 => e1 = encode cf + 1 ∧ e2 = encode cg + 1
  | .rfind' cf, e1, _ => e1 = encode cf + 1
  | _, _, _ => True

/-- **The relation of a marked node**: its unknown is `0`, or the number plus
one of a code with the constructor `t` whose arguments are numbered by the
unknowns of the children. -/
def NodeRel (t : CodeTag) (e e1 e2 : ℕ) : Prop :=
  e = 0 ∨ ∃ c : Code, e = encode c + 1 ∧ tagOf c = t ∧ ChildRel c e1 e2

/-- The relation each kind of system enforces between the unknown of a node
and the copies of those of its children. -/
def gadgetRel : HGadget → ℕ → ℕ → ℕ → Prop
  | .mark t, e, e1, e2 => NodeRel t e e1 e2
  | .zero, e, _, _ => e = 0
  | .root, e, _, _ => ∃ c : Code, e = encode c + 1 ∧ (eval c 0).Dom
  | .bad, _, _, _ => False

/-- The relation of a kind of system, as a set of assignments of the ports. -/
def gadgetSet (g : HGadget) : Set (Port → ℕ) :=
  {v | gadgetRel g (v .e) (v .a1) (v .a2)}

/-! ### They are Diophantine -/

/-- The relation of a marked node, in arithmetic: the numbering of codes is a
polynomial in the pairing function. -/
private theorem nodeRel_iff (t : CodeTag) (e e1 e2 : ℕ) :
    NodeRel t e e1 e2 ↔ e = 0 ∨
      match t with
      | .zero => e = 1
      | .succ => e = 2
      | .left => e = 3
      | .right => e = 4
      | .pair => ∃ n1 n2 : ℕ, e1 = n1 + 1 ∧ e2 = n2 + 1 ∧ e = 2 * (2 * Nat.pair n1 n2) + 4 + 1
      | .comp => ∃ n1 n2 : ℕ, e1 = n1 + 1 ∧ e2 = n2 + 1 ∧
          e = 2 * (2 * Nat.pair n1 n2 + 1) + 4 + 1
      | .prec => ∃ n1 n2 : ℕ, e1 = n1 + 1 ∧ e2 = n2 + 1 ∧
          e = 2 * (2 * Nat.pair n1 n2) + 1 + 4 + 1
      | .rfind => ∃ n1 : ℕ, e1 = n1 + 1 ∧ e = 2 * (2 * n1 + 1) + 1 + 4 + 1 := by
  refine or_congr Iff.rfl ?_
  cases t
  case zero =>
    constructor
    · rintro ⟨c, rfl, ht, -⟩
      cases c <;> first | rfl | exact absurd ht (by simp [tagOf])
    · rintro rfl
      exact ⟨.zero, rfl, rfl, trivial⟩
  case succ =>
    constructor
    · rintro ⟨c, rfl, ht, -⟩
      cases c <;> first | rfl | exact absurd ht (by simp [tagOf])
    · rintro rfl
      exact ⟨.succ, rfl, rfl, trivial⟩
  case left =>
    constructor
    · rintro ⟨c, rfl, ht, -⟩
      cases c <;> first | rfl | exact absurd ht (by simp [tagOf])
    · rintro rfl
      exact ⟨.left, rfl, rfl, trivial⟩
  case right =>
    constructor
    · rintro ⟨c, rfl, ht, -⟩
      cases c <;> first | rfl | exact absurd ht (by simp [tagOf])
    · rintro rfl
      exact ⟨.right, rfl, rfl, trivial⟩
  case pair =>
    constructor
    · rintro ⟨c, rfl, ht, hc⟩
      cases c <;> first | exact ⟨_, _, hc.1, hc.2, rfl⟩ | exact absurd ht (by simp [tagOf])
    · rintro ⟨n1, n2, rfl, rfl, rfl⟩
      refine ⟨.pair (ofNat Code n1) (ofNat Code n2), ?_, rfl, ?_, ?_⟩
      · change _ = 2 * (2 * Nat.pair (encode (ofNat Code n1)) (encode (ofNat Code n2))) + 4 + 1
        rw [encode_ofNat, encode_ofNat]
      · rw [encode_ofNat]
      · rw [encode_ofNat]
  case comp =>
    constructor
    · rintro ⟨c, rfl, ht, hc⟩
      cases c <;> first | exact ⟨_, _, hc.1, hc.2, rfl⟩ | exact absurd ht (by simp [tagOf])
    · rintro ⟨n1, n2, rfl, rfl, rfl⟩
      refine ⟨.comp (ofNat Code n1) (ofNat Code n2), ?_, rfl, ?_, ?_⟩
      · change _ =
          2 * (2 * Nat.pair (encode (ofNat Code n1)) (encode (ofNat Code n2)) + 1) + 4 + 1
        rw [encode_ofNat, encode_ofNat]
      · rw [encode_ofNat]
      · rw [encode_ofNat]
  case prec =>
    constructor
    · rintro ⟨c, rfl, ht, hc⟩
      cases c <;> first | exact ⟨_, _, hc.1, hc.2, rfl⟩ | exact absurd ht (by simp [tagOf])
    · rintro ⟨n1, n2, rfl, rfl, rfl⟩
      refine ⟨.prec (ofNat Code n1) (ofNat Code n2), ?_, rfl, ?_, ?_⟩
      · change _ =
          2 * (2 * Nat.pair (encode (ofNat Code n1)) (encode (ofNat Code n2))) + 1 + 4 + 1
        rw [encode_ofNat, encode_ofNat]
      · rw [encode_ofNat]
      · rw [encode_ofNat]
  case rfind =>
    constructor
    · rintro ⟨c, rfl, ht, hc⟩
      cases c <;> first | exact ⟨_, hc, rfl⟩ | exact absurd ht (by simp [tagOf])
    · rintro ⟨n1, rfl, rfl⟩
      refine ⟨.rfind' (ofNat Code n1), ?_, rfl, ?_⟩
      · change _ = 2 * (2 * encode (ofNat Code n1) + 1) + 1 + 4 + 1
        rw [encode_ofNat]
      · change _ = encode (ofNat Code n1) + 1
        rw [encode_ofNat]

/-- The codes halting on `0` are numbered by a Diophantine set: they are
recursively enumerable. -/
private theorem halting_dioph :
    Dioph {v : Vector3 ℕ 1 | (eval (ofNat Code (v &0)) 0).Dom} :=
  rePred_dioph (p := fun n => (eval (ofNat Code n) 0).Dom)
    (Nat.Partrec.Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re

private theorem gadgetRel_dioph (g : HGadget) :
    Dioph {v : Vector3 ℕ 3 | gadgetRel g (v &0) (v &1) (v &2)} := by
  cases g with
  | mark t =>
    change Dioph {v : Vector3 ℕ 3 | NodeRel t (v &0) (v &1) (v &2)}
    simp only [nodeRel_iff]
    cases t
    case zero => exact D&0 D= D.0 D∨ D&0 D= D.1
    case succ => exact D&0 D= D.0 D∨ D&0 D= D.2
    case left => exact D&0 D= D.0 D∨ D&0 D= D.3
    case right => exact D&0 D= D.0 D∨ D&0 D= D.4
    case pair =>
      exact D&0 D= D.0 D∨ ((D∃) 3 <| (D∃) 4 <| D&3 D= D&1 D+ D.1 D∧ D&4 D= D&0 D+ D.1 D∧
        D&2 D= D.2 D* (D.2 D* pair_dioph (D&1) (D&0)) D+ D.4 D+ D.1)
    case comp =>
      exact D&0 D= D.0 D∨ ((D∃) 3 <| (D∃) 4 <| D&3 D= D&1 D+ D.1 D∧ D&4 D= D&0 D+ D.1 D∧
        D&2 D= D.2 D* (D.2 D* pair_dioph (D&1) (D&0) D+ D.1) D+ D.4 D+ D.1)
    case prec =>
      exact D&0 D= D.0 D∨ ((D∃) 3 <| (D∃) 4 <| D&3 D= D&1 D+ D.1 D∧ D&4 D= D&0 D+ D.1 D∧
        D&2 D= D.2 D* (D.2 D* pair_dioph (D&1) (D&0)) D+ D.1 D+ D.4 D+ D.1)
    case rfind =>
      exact D&0 D= D.0 D∨ ((D∃) 3 <| D&2 D= D&0 D+ D.1 D∧
        D&1 D= D.2 D* (D.2 D* D&0 D+ D.1) D+ D.1 D+ D.4 D+ D.1)
  | zero => exact D&0 D= D.0
  | root =>
    have : Dioph {v : Vector3 ℕ 3 | ∃ n : ℕ, v &0 = n + 1 ∧ (eval (ofNat Code n) 0).Dom} :=
      (D∃) 3 <| D&1 D= D&0 D+ D.1 D∧ halting_dioph.reindex_dioph (Fin2 4) [&0]
    refine Dioph.ext this fun v => ?_
    change (∃ n : ℕ, v &0 = n + 1 ∧ (eval (ofNat Code n) 0).Dom) ↔
      ∃ c : Code, v &0 = encode c + 1 ∧ (eval c 0).Dom
    constructor
    · rintro ⟨n, hn, hd⟩
      exact ⟨ofNat Code n, by rw [encode_ofNat]; exact hn, hd⟩
    · rintro ⟨c, hc, hd⟩
      exact ⟨encode c, hc, by rw [ofNat_encode]; exact hd⟩
  | bad =>
    have : Dioph {v : Vector3 ℕ 3 | v &0 < v &0} := D&0 D< D&0
    exact Dioph.ext this fun v =>
      ⟨fun h => absurd (show v &0 < v &0 from h) (lt_irrefl _), fun h => h.elim⟩

/-- **Every relation drawn at a node is Diophantine.** -/
theorem gadgetSet_dioph (g : HGadget) : Dioph (gadgetSet g) :=
  (gadgetRel_dioph g).reindex_dioph Port [Port.e, Port.a1, Port.a2]

/-! ### Their systems, fixed -/

theorem gadget_system (g : HGadget) :
    ∃ (W : Type) (_ : Finite W) (cs : Set (DCon (Port ⊕ W))),
      ∀ v, v ∈ gadgetSet g ↔ ∃ w : W → ℕ, SysSat cs (Sum.elim v w) :=
  dioph_system (gadgetSet_dioph g)

/-- The auxiliary unknowns of the system of a kind. -/
noncomputable def GW (g : HGadget) : Type := (gadget_system g).choose

instance (g : HGadget) : Finite (GW g) := (gadget_system g).choose_spec.choose

/-- The equations of the system of a kind, over the ports and its auxiliary
unknowns. -/
noncomputable def gcs (g : HGadget) : Set (DCon (Port ⊕ GW g)) :=
  (gadget_system g).choose_spec.choose_spec.choose

/-- **The system of a kind defines its relation.** -/
theorem gcs_spec (g : HGadget) (v : Port → ℕ) :
    v ∈ gadgetSet g ↔ ∃ w : GW g → ℕ, SysSat (gcs g) (Sum.elim v w) :=
  (gadget_system g).choose_spec.choose_spec.choose_spec v

end Hilbert10

end DescriptiveComplexity
