import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def twice (l : List (ℕ × ℕ)) : Coding.Budget (List (ℕ × ℕ)) := pure (l ++ l)
def dupD : ℕ × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec p => match p with
    | (0, l) => pure l
    | (n + 1, l) => do
      let r ← twice l
      rec (n, r)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((dupD (S.card, readEdges S)).run (S.card + 1)).getD [], readNum S⟩, sorry, sorry⟩
end Spec
