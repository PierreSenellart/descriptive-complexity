import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec argument
/-! A helper uses its parameter as a bound, and is called with a number that is not a count. -/
namespace Spec
def upto (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (i, i)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨upto (readNum S), readNum S⟩, sorry, sorry⟩
end Spec
