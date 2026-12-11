import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def dupA : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | n + 1, l => match l, l with
    | _ :: xs, _ :: ys => dupA n (xs ++ ys)
    | _, _ => dupA n []
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨dupA S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
