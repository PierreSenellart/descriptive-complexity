import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A range bounded by a count to a fixed power. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range (S.card ^ 2)).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
