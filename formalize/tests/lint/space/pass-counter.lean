import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
namespace Spec
def numbered : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | i, e :: es => (i, e.1) :: numbered (i + 1) es
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨numbered 0 (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
