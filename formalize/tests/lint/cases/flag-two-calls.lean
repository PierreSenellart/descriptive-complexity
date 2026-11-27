import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A recursion with two calls on a path. -/
namespace Spec
def tree : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => tree n ++ tree n
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(tree S.card).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
