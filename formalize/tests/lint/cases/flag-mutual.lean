import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A mutual recursion. -/
namespace Spec
mutual
def ev : ℕ → Bool
  | 0 => true
  | n + 1 => od n
def od : ℕ → Bool
  | 0 => false
  | n + 1 => ev n
end
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => if ev S.card then baseDec S else none, sorry, sorry⟩
end Spec
