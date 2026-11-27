import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec enumeration
-- expect: dec library
/-! The subsets of the universe. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, ((Finset.univ : Finset (Fin S.card)).powerset.filter fun s => s.card = 1).card⟩, sorry, sorry⟩
end Spec
