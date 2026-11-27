import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The step of a fold tests a field of the state, and folds a field into a number. -/
namespace Spec

structure St where
  digs : List Bool
  nums : List ℕ

def ofBits (l : List Bool) : ℕ := l.foldl (fun n b => 2 * n + b.toNat) 0

def step (s : St) (p : ℕ × ℕ) : St :=
  if s.digs.length < 3 ∧ p.1 = 0 then { s with digs := s.digs ++ [true] }
  else { digs := [], nums := s.nums ++ [ofBits s.digs] }

def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨readEdges S, (((readEdges S).foldl step ⟨[], []⟩).nums).length⟩, sorry, sorry⟩
end Spec
