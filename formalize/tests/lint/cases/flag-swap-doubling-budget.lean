import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! The same doubling, on a budget: the argument is a pair, and the new pair
uses its second component twice. -/
namespace Spec
def step : List (ℕ × ℕ) × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec p => match p with
    | (a, b) => if b.length > 1000000 then pure b else rec (b, a ++ b)
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨((step ([], [(0, 0)])).run S.card).getD [], readNum S⟩, sorry, sorry⟩
def encoding : Encoding L Instance := baseEncoding
end Spec
