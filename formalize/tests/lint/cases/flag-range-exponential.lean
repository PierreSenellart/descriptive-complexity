import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
/-! A range bounded by a power of two. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range (2 ^ S.card)).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
