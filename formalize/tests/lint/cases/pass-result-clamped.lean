import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A number taken from the result of a call reaches the argument of the next
call through `min · k`, for `k` the same at every call: the argument grows by
at most `k + 1` per call, whatever the results. -/
namespace Spec
def lay (k : ℕ) : List (ℕ × ℕ) × ℕ → Coding.Budget (ℕ × List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec a => match a with
    | ([], g) => pure (g, [])
    | (p :: l, g) => do
      let r ← rec (l, g + 1)
      let s ← rec (l.tail, g + 1 + min r.1 k)
      pure (s.1, (p.1, g) :: (r.2 ++ s.2))
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨((lay S.card (readEdges S, 0)).run (2 * S.card + 1)).getD (0, []) |>.2, readNum S⟩,
    sorry, sorry⟩
end Spec
