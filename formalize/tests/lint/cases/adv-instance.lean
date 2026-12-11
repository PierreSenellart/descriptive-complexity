import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
class Dbl (α : Type) where dbl : α → α
instance : Dbl (List (ℕ × ℕ)) := ⟨fun l => l ++ l⟩
def dupF : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | n + 1, l => dupF n (Dbl.dbl l)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨dupF S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
