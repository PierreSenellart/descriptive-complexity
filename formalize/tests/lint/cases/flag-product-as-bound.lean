import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
/-! The product of a list of counts is not a count. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range (List.replicate S.card 2).prod).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
