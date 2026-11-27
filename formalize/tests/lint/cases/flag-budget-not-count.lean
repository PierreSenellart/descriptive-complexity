import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec iteration bound
/-! A recursion on a budget that is not a count. -/
namespace Spec
def walk : ℕ → Coding.Budget (List ℕ) :=
  Coding.Budget.fix fun rec n => if n = 0 then pure [] else do
    let a ← rec (n - 1)
    pure (n :: a)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => (Coding.Budget.run (walk S.card) (2 ^ S.card)).map fun l => ⟨l.map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
