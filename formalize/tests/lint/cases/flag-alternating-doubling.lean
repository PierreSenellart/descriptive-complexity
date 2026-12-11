import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! Each call alone lets one argument absorb the other, but the two calls,
taken in turn, make the lengths grow like the Fibonacci numbers. -/
namespace Spec
def alt : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _, b => b
  | p :: xs, a, b => if p.1 = 0 then alt xs (a ++ b) b else alt xs a (a ++ b)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨alt (readEdges S) [(0, 0)] [(0, 0)], readNum S⟩, sorry, sorry⟩
end Spec
