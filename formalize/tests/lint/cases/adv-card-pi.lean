import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec argument
-- expect: dec library
namespace Spec
def bigI (n : ℕ) : List ℕ := List.range (Fintype.card (Fin n → Bool))
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(bigI S.card).map fun i => (i, i), readNum S⟩, sorry, sorry⟩
end Spec
