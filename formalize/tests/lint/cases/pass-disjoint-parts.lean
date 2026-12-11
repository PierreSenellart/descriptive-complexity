import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The new argument is rebuilt from disjoint parts of the old one, as
`flatGL` of pods3725231-thm54. -/
namespace Spec
def walkL : ℕ → List (List (ℕ × ℕ)) → List (ℕ × ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, [] :: s => walkL f s
  | f + 1, (a :: b) :: s => a :: walkL f ([a] :: b :: s)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨walkL S.card [readEdges S], readNum S⟩, sorry, sorry⟩
end Spec
