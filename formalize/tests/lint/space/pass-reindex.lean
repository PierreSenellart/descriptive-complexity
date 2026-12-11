import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
namespace Spec
def ofBitsF : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | w + 1, bits => Nat.bit (bits 0) (ofBitsF w fun b => bits (b + 1))
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨[(ofBitsF S.card (fun i => (readEdges S).any fun e => e.1 == i), 0)], readNum S⟩, sorry, sorry⟩
end Spec
