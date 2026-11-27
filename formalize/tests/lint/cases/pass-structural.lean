import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A structural recursion with one call, whose result is used once under an addition. -/
namespace Spec
def cnt : List (ℕ × ℕ) → ℕ
  | [] => 0
  | _ :: l => cnt l + 1
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, cnt (readEdges S)⟩, sorry, sorry⟩
end Spec
