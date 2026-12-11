import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! As `flag-result-into-call`, with the step given by a named definition: the
unfolded step is checked, and its doubling found. -/
namespace Spec
def growStep (rec : ℕ × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ))) :
    ℕ × List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ))
  | (0, l) => pure (l ++ l)
  | (n + 1, l) => do
    let r ← rec (n, l)
    rec (n, r)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨((Coding.Budget.fix growStep (Nat.log 2 (S.card + 1) - 1, readEdges S)).run S.card).getD [], readNum S⟩,
    sorry, sorry⟩
end Spec
