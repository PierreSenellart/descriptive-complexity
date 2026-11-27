import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
/-! A size certificate with a hypothesis other than well-formedness is not one. -/
namespace Spec
def wellFormed : DecisionProblem L := P
def width (S : FinPresentation L) : ℕ := readNum S
theorem Bound.width_le (S : FinPresentation L) (h : readNum S = 0) : width S ≤ S.card := sorry
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(List.range (width S)).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
