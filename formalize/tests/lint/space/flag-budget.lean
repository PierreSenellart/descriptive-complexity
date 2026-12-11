import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec space
/-! A recursion on a budget, started with a count. -/
namespace Spec
def walk : ℕ → Coding.Budget (List ℕ) :=
  Coding.Budget.fix fun rec n => if n = 0 then pure [] else do
    let a ← rec (n / 2)
    let b ← rec (n - 1)
    pure (n :: a)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => (Coding.Budget.run (walk S.card) (S.card ^ 2)).map fun l => ⟨l.map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
