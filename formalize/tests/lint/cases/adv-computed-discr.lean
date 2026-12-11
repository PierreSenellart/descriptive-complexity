import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def dupB : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | n + 1, l => match l ++ l, n with
    | r, m => dupB m r
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨dupB S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
