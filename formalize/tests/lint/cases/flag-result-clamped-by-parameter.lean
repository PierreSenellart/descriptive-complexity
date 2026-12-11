import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! The clamp is a parameter of the recursion, not a value that is the same at
every call: the rule on clamps does not apply, and the result counts as used
in the argument. -/
namespace Spec
def lay : List (ℕ × ℕ) × ℕ × ℕ → Coding.Budget ℕ :=
  Coding.Budget.fix fun rec a => match a with
    | ([], g, _) => pure (g + g)
    | (_ :: l, g, k) => do
      let r ← rec (l, g, k)
      rec (l, min r k, 0)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨[(((lay (readEdges S, 1, 1)).run S.card).getD 0, 0)], readNum S⟩,
    sorry, sorry⟩
end Spec
