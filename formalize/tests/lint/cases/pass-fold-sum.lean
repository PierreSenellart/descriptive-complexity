import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A fold that adds. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, (List.range S.card).foldl (fun a i => a + i) 0⟩, sorry, sorry⟩
end Spec
