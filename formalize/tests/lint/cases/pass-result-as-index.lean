import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A parser on a budget that passes on what is left as a part of its own
argument: each call returns the number of pairs it read, and the next call
starts at `l.drop n`, which is a part of `l` whatever `n` is. -/
namespace Spec
def skip : List (ℕ × ℕ) → Coding.Budget (ℕ × List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec l => match l with
    | [] => pure (0, [])
    | p :: l => if p.1 = 0 then pure (1, [p]) else do
      let a ← rec l
      let b ← rec (l.drop a.1)
      pure (a.1 + b.1 + 1, p :: (a.2 ++ b.2))
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨((skip (readEdges S)).run (2 * S.card + 1)).getD (0, []) |>.2, readNum S⟩,
    sorry, sorry⟩
end Spec
