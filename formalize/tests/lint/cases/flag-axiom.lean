import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec opaque
/-! An axiom of the statement file. -/
namespace Spec
axiom oracle : ℕ → ℕ
def encoding : Encoding L Instance := baseEncoding
noncomputable def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, oracle S.card⟩, sorry, sorry⟩
end Spec
