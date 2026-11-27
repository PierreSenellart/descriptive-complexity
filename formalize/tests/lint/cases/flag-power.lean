import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec power
/-! A count to a count. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, S.card ^ S.card⟩, sorry, sorry⟩
end Spec
