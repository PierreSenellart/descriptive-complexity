import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec argument
/-! As `pass-parser-argument-budget`, with a reader of an element that returns its input twice. -/
namespace Spec
def readOne : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))
  | (a, b) :: l => some ((b, a), l ++ l)
  | [] => none
def pListB (p : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))) :
    List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec w =>
    match w with
    | [] => pure ([], [])
    | _ :: r => do
      let (a, r₁) ← Coding.Budget.ofOption (p r)
      let (l, r₂) ← rec r₁
      pure (a :: l, r₂)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(((pListB readOne (readEdges S)).run S.card).map (·.1)).getD [], readNum S⟩, sorry, sorry⟩
end Spec
