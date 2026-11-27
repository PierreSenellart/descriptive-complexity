import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A fold whose step doubles a list. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((List.range S.card).foldl (fun acc _ => acc ++ acc) [(0, 0)]), readNum S⟩, sorry, sorry⟩
end Spec
