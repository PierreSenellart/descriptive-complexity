import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! The new argument joins a list and its own tail, two overlapping parts. -/
namespace Spec
def dup : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | n + 1, l => match l with
    | [] => dup n []
    | _ :: xs => dup n (l ++ xs)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨dup S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
