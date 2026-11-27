import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec library
/-! A function of Mathlib that is not on the list. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, Nat.factorial S.card⟩, sorry, sorry⟩
end Spec
