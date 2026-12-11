import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The same with a helper that may fail, written with Option.map. -/
namespace Spec
def pNum : List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | (a, b) :: r => if a = 0 then some (0, r) else (pNum r).map fun p => (p.1 + b, p.2)
  | [] => none
def pAll : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, l => match pNum l with
    | some (n, l₁) => (n, n) :: pAll f l₁
    | none => []
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨pAll S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
