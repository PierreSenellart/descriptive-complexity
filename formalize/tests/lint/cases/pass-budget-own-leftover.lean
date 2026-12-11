import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! On a budget, a call takes what the previous call left: the recursion is
checked to return a suffix of its input. -/
namespace Spec
def items : ℕ × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec p => match p with
    | (0, l) => match l with
      | [] => pure ([], [])
      | x :: r => pure ([x], r)
    | (n + 1, l) => do
      let b ← rec (0, l)
      let c ← rec (n, b.2)
      pure (b.1 ++ c.1, c.2)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((items (S.card, readEdges S)).run (S.card + 1)).map Prod.fst |>.getD [], readNum S⟩, sorry, sorry⟩
end Spec
