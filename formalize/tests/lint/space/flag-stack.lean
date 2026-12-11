import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec space
namespace Spec
/-- A stack of Booleans: pushed and popped along the list. -/
def stack (es : List (ℕ × ℕ)) : List Bool :=
  es.foldl (fun st e => if e.1 = 0 then true :: st else st.tail) []
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(stack (readEdges S)).map fun b => (b.toNat, 0), readNum S⟩, sorry, sorry⟩
end Spec
