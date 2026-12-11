import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec space
namespace Spec
def uniq : List ℕ → List ℕ
  | [] => []
  | x :: xs => let r := uniq xs; if x ∈ r then r else x :: r
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(uniq ((readEdges S).map Prod.fst)).map fun v => (v, v), readNum S⟩, sorry, sorry⟩
end Spec
