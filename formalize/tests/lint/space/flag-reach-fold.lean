import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec space
namespace Spec
/-- The vertices reached from `0` when the edges are listed in a topological
order: one pass, which reads at each edge the set built so far. Reachability
in such a graph is hard for nondeterministic logarithmic space. -/
def reach (es : List (ℕ × ℕ)) : List ℕ :=
  es.foldl (fun acc e => if e.1 ∈ acc then e.2 :: acc else acc) [0]
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨(reach (readEdges S)).map fun v => (v, v), readNum S⟩, sorry, sorry⟩
end Spec
