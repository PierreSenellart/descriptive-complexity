import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec opaque
/-! An opaque definition. -/
namespace Spec
opaque hidden : ℕ → ℕ
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, hidden S.card⟩, sorry, sorry⟩
end Spec
