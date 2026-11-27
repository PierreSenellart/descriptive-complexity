import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A sort and a lookup. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(readEdges S).mergeSort (fun a b => a.1 ≤ b.1), ((readEdges S).lookup 0).getD 0⟩, sorry, sorry⟩
end Spec
