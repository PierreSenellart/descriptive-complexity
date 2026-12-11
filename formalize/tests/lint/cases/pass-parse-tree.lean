import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A preorder parser on a budget: a call takes a number read from the input and
what the previous call left (as in the machine arm's `parseStep`). -/
namespace Spec
inductive T where
  | node : ℕ → List T → T
def parseStep (rec : ℕ × List (ℕ × ℕ) → Coding.Budget (List T × List (ℕ × ℕ))) :
    ℕ × List (ℕ × ℕ) → Coding.Budget (List T × List (ℕ × ℕ))
  | (0, l) => pure ([], l)
  | (_ + 1, []) => Coding.Budget.fail
  | (k + 1, (a, m) :: l) => do
    let p ← rec (m, l)
    let q ← rec (k, p.2)
    pure (.node a p.1 :: q.1, q.2)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((Coding.Budget.fix parseStep (1, readEdges S)).run (S.card + 1)).map (fun p => p.1.length) |>.getD 0 |> fun _ => readEdges S, readNum S⟩, sorry, sorry⟩
end Spec
