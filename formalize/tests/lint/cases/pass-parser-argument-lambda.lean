import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! As `pass-parser-argument`, the reader of an element being a function written in place. -/
namespace Spec
def pList (p : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))) :
    ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ) × List (ℕ × ℕ))
  | 0, r => some ([], r)
  | n + 1, r =>
    match p r with
    | some (a, r₁) => (pList p n r₁).map fun q => (a :: q.1, q.2)
    | none => some ([], r)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((pList (fun l => match l with | x :: t => some (x, t) | [] => none) S.card (readEdges S)).map (·.1)).getD [], readNum S⟩, sorry, sorry⟩
end Spec
