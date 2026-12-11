import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec space
namespace Spec
def rev : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | e :: es, acc => rev es (e.1 :: acc)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(rev (readEdges S) []).map fun v => (v, v), readNum S⟩, sorry, sorry⟩
end Spec
