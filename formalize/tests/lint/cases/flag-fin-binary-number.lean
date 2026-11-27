import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
/-! A quantification over `Fin n` for a number `n` that is not a count. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => if ∃ i : Fin (readNum S), i.val = 3 then baseDec S else none, sorry, sorry⟩
end Spec
