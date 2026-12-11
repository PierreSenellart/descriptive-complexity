import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! Two growing arguments, each passed to the call once, but one of them in
both new arguments: the lengths grow like the Fibonacci numbers. -/
namespace Spec
def fib : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], _, b => b
  | _ :: xs, a, b => fib xs b (a ++ b)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨fib (readEdges S) [] [(0, 0)], readNum S⟩, sorry, sorry⟩
end Spec
