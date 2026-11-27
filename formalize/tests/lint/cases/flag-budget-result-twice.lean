import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! On a budget, the result of a call is used twice. -/
namespace Spec
def walk : ℕ → Coding.Budget (List ℕ) :=
  Coding.Budget.fix fun rec n => if n = 0 then pure [0] else do
    let a ← rec (n - 1)
    pure (a ++ a)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => (Coding.Budget.run (walk S.card) S.card).map fun l => ⟨l.map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
