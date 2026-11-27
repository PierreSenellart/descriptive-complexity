import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A fold whose step passes the accumulator to a recursive definition: not accepted,
whatever that definition does. -/
namespace Spec

def twice : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: l => a :: a :: twice l

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range S.card).foldl (fun acc _ => twice acc) [(0, 0)], readNum S⟩, sorry, sorry⟩
end Spec
