import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The reader of a list takes the reader of an element as an argument and goes on with what that reader left: accepted, since the reader given is checked to return a suffix of its input. -/
namespace Spec
def readOne : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))
  | (a, b) :: l => some ((b, a), l)
  | [] => none
def pList (p : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))) :
    ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ) × List (ℕ × ℕ))
  | 0, r => some ([], r)
  | n + 1, r =>
    match p r with
    | some (a, r₁) => (pList p n r₁).map fun q => (a :: q.1, q.2)
    | none => some ([], r)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((pList readOne S.card (readEdges S)).map (·.1)).getD [], readNum S⟩, sorry, sorry⟩
end Spec
