import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
/-! A fold whose step is a definition that uses a field of the state twice. -/
namespace Spec

structure St where
  cur : ℕ
  done : List (ℕ × ℕ)

def step (s : St) (_ : ℕ × ℕ) : St := { s with done := s.done ++ s.done }

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((readEdges S).foldl step ⟨0, [(0, 0)]⟩).done, readNum S⟩, sorry, sorry⟩
end Spec
