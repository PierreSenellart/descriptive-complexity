import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The reference encoder and decoder. -/
namespace Spec

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨baseDec, sorry, sorry⟩
end Spec
