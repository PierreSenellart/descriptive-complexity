import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec space
namespace Spec
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨[((∑ e ∈ (readEdges S).toFinset, (e.1 : ℚ) / (e.2 : ℚ)).num.natAbs, 0)], readNum S⟩, sorry, sorry⟩
end Spec
