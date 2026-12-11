import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def dupC : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | n + 1, l => match l ++ l with
    | [] => dupC n []
    | x :: r => dupC n (x :: r)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨dupC S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
