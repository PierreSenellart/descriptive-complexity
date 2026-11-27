import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! The result of the recursive call is used twice. -/
namespace Spec
def dup : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => let r := dup n; r ++ r
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(dup S.card).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
