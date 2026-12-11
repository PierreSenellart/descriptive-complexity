import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def dupJ (l : List (ℕ × ℕ)) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).foldl (fun (p : List (ℕ × ℕ) × List (ℕ × ℕ)) _ => (p.2, p.1 ++ p.2)) (l, l) |>.2
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨dupJ (readEdges S) S.card, readNum S⟩, sorry, sorry⟩
end Spec
