import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec enumeration
/-! A search over all functions from the universe. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => if ∃ f : Fin S.card → Fin 2, ∀ i, (f i).val = 0 then baseDec S else none, sorry, sorry⟩
end Spec
