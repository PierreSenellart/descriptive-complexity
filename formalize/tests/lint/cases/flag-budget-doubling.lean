import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! On a budget, an argument doubles from call to call. -/
namespace Spec
def walk : ℕ × List ℕ → Coding.Budget (List ℕ) :=
  Coding.Budget.fix fun rec p => if p.1 = 0 then pure p.2 else rec (p.1 - 1, p.2 ++ p.2)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => (Coding.Budget.run (walk (S.card, [0])) S.card).map fun l => ⟨l.map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
