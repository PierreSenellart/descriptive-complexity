import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A well-founded recursion. -/
namespace Spec
def halve (n : ℕ) : ℕ := if h : n = 0 then 0 else halve (n / 2) + 1
decreasing_by omega
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, halve S.card⟩, sorry, sorry⟩
end Spec
