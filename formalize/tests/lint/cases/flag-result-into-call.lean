import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! On a budget, the result of a call is the argument of the next one: the base
case doubles its list, and each level applies the level below twice, so the
length is `2 ^ ((b + 1) / 2)` for a budget `b = 2 ^ k - 1` at the depth
`log₂ (b + 1) - 1`, which the budget allows (b = 31 gives 65536). -/
namespace Spec
def grow : ℕ × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec p => match p with
    | (0, l) => pure (l ++ l)
    | (n + 1, l) => do
      let r ← rec (n, l)
      rec (n, r)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨((grow (Nat.log 2 (S.card + 1) - 1, readEdges S)).run S.card).getD [], readNum S⟩,
    sorry, sorry⟩
end Spec
