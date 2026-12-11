import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
namespace Spec
def anyLoop : List (ℕ × ℕ) → Bool
  | [] => false
  | e :: es => e.1 == e.2 || anyLoop es
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨if anyLoop (readEdges S) then [] else readEdges S, readNum S⟩, sorry, sorry⟩
end Spec
