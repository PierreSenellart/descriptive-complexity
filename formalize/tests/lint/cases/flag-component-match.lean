import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! As `pass-component-match`, with a helper that returns its input twice. -/
namespace Spec
def readOne : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))
  | (a, b) :: l => some ((b, a), l ++ l)
  | [] => none
def readAll : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, l => ((readOne l).bind fun p => match p.2 with
      | _ :: r => some (p.1 :: readAll n r)
      | [] => some [p.1]).getD []
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readAll S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
