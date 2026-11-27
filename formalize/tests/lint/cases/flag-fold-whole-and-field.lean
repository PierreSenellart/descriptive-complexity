import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! The step uses the accumulator as a whole and one of its components on the same path. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, ((List.range S.card).foldl (fun (acc : List ℕ × List ℕ) _ => (acc.1 ++ acc.2, (if acc.1.length < 2 then acc else acc).1)) ([0], [0])).1.length⟩, sorry, sorry⟩
end Spec
