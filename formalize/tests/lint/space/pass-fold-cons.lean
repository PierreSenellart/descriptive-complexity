import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
namespace Spec
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(readEdges S).foldr (fun e acc => (e.2, e.1) :: acc) [], readNum S⟩, sorry, sorry⟩
end Spec
