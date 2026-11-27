import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec enumeration
-- expect: dec library
/-! The permutations of a list. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((readEdges S).permutations.headD []), readNum S⟩, sorry, sorry⟩
end Spec
