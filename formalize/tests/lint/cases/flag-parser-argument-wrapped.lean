import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec argument
/-! As `flag-parser-argument-grows`, the list reader being applied through another definition that passes its own parameter on: the requirement follows the parameter. -/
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
def wrap (p : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))) (n : ℕ) (r : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((pList p n r).map (·.1)).getD []
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨wrap readOne S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
