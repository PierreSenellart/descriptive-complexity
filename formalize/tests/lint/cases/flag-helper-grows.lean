import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A helper that returns more than its input: what it returns is not a part. -/
namespace Spec
def grows : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | l => (0, l ++ l)
def growAll : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | f + 1, l => match grows l with
    | (_, l₁) => growAll f l₁
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨growAll S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
