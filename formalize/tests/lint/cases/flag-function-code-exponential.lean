import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
-- expect: dec power
/-! The code of a function whose domain has as many elements as the value of a number in binary. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, (finFunctionFinEquiv (fun _ : Fin (readNum S) => (0 : Fin 2))).val⟩, sorry, sorry⟩
end Spec
