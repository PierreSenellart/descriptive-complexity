import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec library
/-! An iteration whose step doubles a list. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(fun l : List (ℕ × ℕ) => l ++ l)^[S.card] [(0, 0)], readNum S⟩, sorry, sorry⟩
end Spec
