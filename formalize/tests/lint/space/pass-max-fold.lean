import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
namespace Spec
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨[((readEdges S).foldr (fun e acc => max acc (Nat.size e.1)) 0, 0)], readNum S⟩, sorry, sorry⟩
end Spec
