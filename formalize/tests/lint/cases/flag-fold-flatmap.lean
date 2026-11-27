import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A fold whose step maps the accumulator to a list twice as long. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, (List.flatMap (fun _ => [0, 1]) (List.range S.card)).length + ((List.range S.card).foldr (fun _ acc => acc.flatMap fun l => [0 :: l, 1 :: l]) [[]]).length⟩, sorry, sorry⟩
end Spec
