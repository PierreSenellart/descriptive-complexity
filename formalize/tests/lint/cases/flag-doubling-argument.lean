import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! An argument doubles from call to call. -/
namespace Spec
def grow : ℕ → List ℕ → List ℕ
  | 0, l => l
  | n + 1, l => grow n (l ++ l)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(grow S.card [0]).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
