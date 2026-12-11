import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def iterG : ℕ → (List (ℕ × ℕ) → List (ℕ × ℕ)) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, l => l
  | n + 1, g, l => iterG n g (g l)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨iterG S.card (fun l => l ++ l) (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
