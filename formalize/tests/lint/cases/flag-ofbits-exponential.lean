import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
/-! A number given by as many bits as a power of two. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, Nat.ofBits fun _ : Fin (2 ^ S.card) => true⟩, sorry, sorry⟩
end Spec
