import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! A fold over a state with fields, whose step is a definition that is not recursive. -/
namespace Spec

structure St where
  cur : ℕ
  done : List (ℕ × ℕ)

def step (s : St) (p : ℕ × ℕ) : St :=
  if p.1 = 0 then { cur := 0, done := (s.cur, p.2) :: s.done } else { s with cur := 2 * s.cur + 1 }

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨((readEdges S).foldl step ⟨0, []⟩).done, readNum S⟩, sorry, sorry⟩
end Spec
