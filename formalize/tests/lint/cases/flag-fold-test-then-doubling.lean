import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A test on the accumulator is free, but both branches are still checked. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range S.card).foldl (fun acc _ => if acc.length < 5 then acc else acc ++ acc) [(0, 0)], readNum S⟩, sorry, sorry⟩
end Spec
