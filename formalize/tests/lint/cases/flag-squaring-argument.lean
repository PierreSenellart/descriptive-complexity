import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! An argument is squared from call to call. -/
namespace Spec
def sq : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => sq n (a * a)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, sq S.card 2⟩, sorry, sorry⟩
end Spec
