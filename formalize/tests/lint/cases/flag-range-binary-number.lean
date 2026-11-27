import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: enc iteration bound
/-! The encoder iterates up to a number of the instance written in binary. -/
namespace Spec

def encoding : Encoding L Instance := { baseEncoding with relBool := fun x {n} R t => (List.range x.num).any (fun i => i = n) && rel x R t }
def decoding : Decoding L P IsYes P := ⟨baseDec, sorry, sorry⟩
end Spec
