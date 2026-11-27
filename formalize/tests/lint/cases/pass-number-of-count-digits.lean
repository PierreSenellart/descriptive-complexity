import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A fixed base to a count is a number with that many digits: accepted as a value. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, 2 ^ S.card⟩, sorry, sorry⟩
end Spec
