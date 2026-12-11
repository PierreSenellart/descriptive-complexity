import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
namespace Spec
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBits bs
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨[(ofBits ((readEdges S).map fun e => decide (e.1 < e.2)), 0)], readNum S⟩, sorry, sorry⟩
end Spec
