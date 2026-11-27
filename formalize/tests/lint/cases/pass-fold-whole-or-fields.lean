import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The step returns the state unchanged on one path and rebuilds it from its fields on another. -/
namespace Spec

structure St where
  cur : ℕ
  done : List ℕ

def step (s : St) (p : ℕ × ℕ) : St :=
  if p.1 = 0 then s else { cur := 0, done := s.done ++ [s.cur] }

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, ((readEdges S).foldl step ⟨0, []⟩).done.length⟩, sorry, sorry⟩
end Spec
