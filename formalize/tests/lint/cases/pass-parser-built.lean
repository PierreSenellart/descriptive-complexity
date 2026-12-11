import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The reader of an element is built from another reader by a definition that is not recursive (the value read is changed, what is left is passed on): its body is read with the reader given to it. -/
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
def pMap (f : ℕ × ℕ → ℕ × ℕ) (p : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ))) :
    List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ)) := fun w =>
  (p w).map fun q => (f q.1, q.2)
def readSwapped : List (ℕ × ℕ) → Option ((ℕ × ℕ) × List (ℕ × ℕ)) := pMap (fun x => (x.2, x.1)) readOne
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((pList readSwapped S.card (readEdges S)).map (·.1)).getD [], readNum S⟩, sorry, sorry⟩
end Spec
