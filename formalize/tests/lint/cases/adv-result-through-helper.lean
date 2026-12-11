import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def keep (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l
def dupK : ℕ × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec p => match p with
    | (0, l) => pure (l ++ l)
    | (n + 1, l) => do
      let r ← rec (n, l)
      rec (n, keep r)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((dupK (Nat.log 2 (S.card + 1) - 1, readEdges S)).run S.card).getD [], readNum S⟩, sorry, sorry⟩
end Spec
