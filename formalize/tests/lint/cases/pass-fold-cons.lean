import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A fold whose step adds an element to the accumulator, under a test. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(readEdges S).foldr (fun p acc => if p.1 < p.2 then p :: acc else acc) [], readNum S⟩, sorry, sorry⟩
end Spec
