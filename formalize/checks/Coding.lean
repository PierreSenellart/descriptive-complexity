/-!
# Recursion on a budget

For the encoder and the decoder of a statement file. A recursion that the
linter does not accept on its own is written with `Coding.Budget.fix`: every
recursive call then spends one unit of a budget that is passed along from
call to call, so that a computation started with `Coding.Budget.run x n`
makes at most `n` recursive calls, on every input. The linter asks that `n`
be a count; that the budget suffices where it must (for a decoder, on
well-formed structures) is part of the proofs of the statement file.

A statement file uses `pure`, `bind` (the `do` notation), `Budget.fail`,
`Budget.ofOption`, `Budget.fix`, and `Budget.run`. The field `raw` and the
constructor are for proofs only: the linter rejects them in a definition.
-/

namespace Coding

/-- A computation on a budget: given what is left of the budget, it fails or
returns a value with what is left afterwards. -/
structure Budget (α : Type) where
  /-- For proofs only. -/
  raw : Nat → Option (α × Nat)

namespace Budget

variable {α β : Type}

@[ext] theorem ext {x y : Budget α} (h : ∀ n, x.raw n = y.raw n) : x = y := by
  cases x; cases y; congr; funext n; exact h n

/-- The computation that fails. -/
def fail : Budget α := ⟨fun _ => none⟩

instance : Monad Budget where
  pure a := ⟨fun n => some (a, n)⟩
  bind x f := ⟨fun n => match x.raw n with
    | none => none
    | some (a, m) => (f a).raw m⟩

/-- An optional value, as a computation that spends nothing. -/
def ofOption : Option α → Budget α
  | none => fail
  | some a => pure a

/-- `fix`, with a bound on the depth of the recursion. -/
def fixAux (F : (α → Budget β) → α → Budget β) : Nat → α → Budget β
  | 0, _ => fail
  | k + 1, a => ⟨fun n => match n with
    | 0 => none
    | n + 1 => (F (fixAux F k) a).raw n⟩

/-- The function defined by the recursion `F`: `F rec a` computes the value
at `a`, calling `rec` for the recursive calls. Every call of the function,
the first one included, spends one unit of the budget, and fails when
nothing is left. -/
def fix (F : (α → Budget β) → α → Budget β) (a : α) : Budget β :=
  ⟨fun n => (fixAux F n a).raw n⟩

/-- The value of a computation started with the budget `n`, if it does not fail. -/
def run (x : Budget α) (n : Nat) : Option α := (x.raw n).map Prod.fst

@[simp] theorem raw_fail (n : Nat) : (fail : Budget α).raw n = none := rfl

@[simp] theorem raw_pure (a : α) (n : Nat) : (pure a : Budget α).raw n = some (a, n) := rfl

@[simp] theorem raw_bind (x : Budget α) (f : α → Budget β) (n : Nat) :
    (x >>= f).raw n = match x.raw n with
      | none => none
      | some (a, m) => (f a).raw m := rfl

@[simp] theorem raw_ofOption_none (n : Nat) : (ofOption (none : Option α)).raw n = none := rfl

@[simp] theorem raw_ofOption_some (a : α) (n : Nat) :
    (ofOption (some a)).raw n = some (a, n) := rfl

@[simp] theorem raw_fixAux_zero (F : (α → Budget β) → α → Budget β) (a : α) (n : Nat) :
    (fixAux F 0 a).raw n = none := rfl

@[simp] theorem raw_fixAux_succ_zero (F : (α → Budget β) → α → Budget β) (k : Nat) (a : α) :
    (fixAux F (k + 1) a).raw 0 = none := rfl

@[simp] theorem raw_fixAux_succ (F : (α → Budget β) → α → Budget β) (k : Nat) (a : α)
    (n : Nat) : (fixAux F (k + 1) a).raw (n + 1) = (F (fixAux F k) a).raw n := rfl

theorem raw_fix (F : (α → Budget β) → α → Budget β) (a : α) (n : Nat) :
    (fix F a).raw n = (fixAux F n a).raw n := rfl

theorem run_eq_some {x : Budget α} {n : Nat} {a : α} :
    x.run n = some a ↔ ∃ m, x.raw n = some (a, m) := by
  unfold run
  cases h : x.raw n with
  | none => simp
  | some p => cases p; simp

instance : LawfulMonad Budget := LawfulMonad.mk' Budget
  (id_map := fun x => by
    apply ext; intro n
    show (x >>= fun a => pure (id a)).raw n = x.raw n
    simp only [raw_bind]
    cases x.raw n with
    | none => rfl
    | some p => cases p; rfl)
  (pure_bind := fun a f => by apply ext; intro n; rfl)
  (bind_assoc := fun x f g => by
    apply ext; intro n
    simp only [raw_bind]
    cases x.raw n with
    | none => rfl
    | some p => cases p; rfl)

end Budget

end Coding
