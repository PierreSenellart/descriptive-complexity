import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A direct use of the recursor. -/
namespace Spec
def viaRec (n : ℕ) : List ℕ := Nat.rec [0] (fun _ r => r ++ r) n
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(viaRec S.card).map (fun i => (i, i)), readNum S⟩, sorry, sorry⟩
end Spec
