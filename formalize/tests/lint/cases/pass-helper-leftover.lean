import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A recursion passes on what a helper left of its input: a suffix, which the
helper is checked to return. -/
namespace Spec
def readN : ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | acc, (a, b) :: l => if a = 0 then (acc, l) else readN (acc + b) l
  | acc, [] => (acc, [])
def readAll : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, l => match readN 0 l with
    | (n, l₁) => (n, n) :: readAll f l₁
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readAll S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
