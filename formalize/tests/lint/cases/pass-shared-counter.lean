import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A counter used in two arguments, as `conv` of icdt24-prop12: the stack
grows by one entry per call, the counter by one. -/
namespace Spec
def conv : List (ℕ × ℕ) → ℕ → List ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | p :: r, k, st => (p.1, st.length) :: conv r (k + 1) (k :: st)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨conv (readEdges S) 0 [], readNum S⟩, sorry, sorry⟩
end Spec
