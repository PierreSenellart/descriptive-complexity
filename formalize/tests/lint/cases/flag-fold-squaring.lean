import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A fold whose step squares a number. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, (List.range S.card).foldl (fun a _ => a * a) 2⟩, sorry, sorry⟩
end Spec
