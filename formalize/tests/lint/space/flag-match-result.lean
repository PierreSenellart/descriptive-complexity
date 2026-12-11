import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec space
namespace Spec
def merge : List (ℕ × ℕ) → List ℕ
  | [] => []
  | e :: es => match merge es with
    | [] => [e.1]
    | y :: ys => (e.1 + y) :: ys
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(merge (readEdges S)).map fun v => (v, v), readNum S⟩, sorry, sorry⟩
end Spec
