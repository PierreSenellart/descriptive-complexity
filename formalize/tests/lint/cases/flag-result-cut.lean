import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! The result is the list that is cut, not the index: `r.take n` is a part of
the result `r`, which nothing bounds. -/
namespace Spec
def grow : ℕ × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec p => match p with
    | (0, l) => pure (l ++ l)
    | (n + 1, l) => do
      let r ← rec (n, l)
      rec (n, r.take (n + r.length))
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨((grow (Nat.log 2 (S.card + 1) - 1, readEdges S)).run S.card).getD [], readNum S⟩,
    sorry, sorry⟩
end Spec
