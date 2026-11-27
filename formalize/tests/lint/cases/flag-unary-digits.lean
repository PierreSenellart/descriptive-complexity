import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
/-! The digits of a number in base 1: their number is the value. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range (Nat.digits 1 (readNum S)).length).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
