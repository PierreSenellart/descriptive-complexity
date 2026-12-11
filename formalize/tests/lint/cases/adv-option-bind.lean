import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def dupE : ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, l => some l
  | n + 1, l => (some (l ++ l)).bind fun r => dupE n r
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(dupE S.card (readEdges S)).getD [], readNum S⟩, sorry, sorry⟩
end Spec
