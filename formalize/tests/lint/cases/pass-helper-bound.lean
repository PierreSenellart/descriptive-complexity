import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The same helper, called with a count. -/
namespace Spec
def upto (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (i, i)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨upto S.card, readNum S⟩, sorry, sorry⟩
end Spec
