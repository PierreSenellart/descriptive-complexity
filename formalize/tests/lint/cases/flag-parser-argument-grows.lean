import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec argument
/-! As `pass-parser-argument`, with a reader of an element that returns its input twice: the list reader is then exponential, and the reader given is flagged where the list reader is applied. -/
namespace Spec
def readOne : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))
  | (a, b) :: l => some ((b, a), l ++ l)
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
