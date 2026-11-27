import Problem
import Coding
import DescriptiveComplexity.Problems.SetFamily.Defs
open DescriptiveComplexity Problem
-- expect: clean
/-! A vocabulary of the library and one of its relation symbols, used as values. -/
namespace Spec

def arity {V : FirstOrder.Language.{0, 0}} {k : ℕ} (_ : V.Relations k) : ℕ := k

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => if arity (V := FirstOrder.Language.setSystem) FirstOrder.Language.ssElem = 1 then baseDec S else none, sorry, sorry⟩
end Spec
