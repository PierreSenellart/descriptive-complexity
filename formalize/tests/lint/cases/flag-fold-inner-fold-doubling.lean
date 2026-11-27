import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! The step of a fold folds the accumulator into a list twice as long. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range S.card).foldl (fun acc _ => acc.foldl (fun b x => b ++ [x, x]) []) [(0, 0)], readNum S⟩, sorry, sorry⟩
end Spec
