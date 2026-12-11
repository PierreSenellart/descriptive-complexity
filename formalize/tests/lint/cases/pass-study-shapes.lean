import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: clean
/-! The shape of the decoders that the rule on results in arguments flags in
the study, written with the two accepted forms. `reg` reads an expression in
prefix notation, as `regB` of pods3725237-cor64b and `parseJob` of
icdt22-prop18-3safe: each call returns the number of tokens it read, and the
next call starts at `l.drop n`. `lay` lays out a forest in preorder, as `layF`
of icdt22-prop18-3effsafe: the position after a subtree comes from the result
of the call on it, clamped by a bound `k` that is the same at every call. -/
namespace Spec
def reg : List (ℕ × ℕ) → Coding.Budget (List (ℕ × ℕ) × ℕ) :=
  Coding.Budget.fix fun rec l => match l with
    | [] => pure ([], 0)
    | t :: l =>
      if t.1 = 0 then pure ([t], 1)
      else if t.1 = 1 then do
        let p ← rec l
        let q ← rec (l.drop p.2)
        pure (t :: (p.1 ++ q.1), p.2 + q.2 + 1)
      else do
        let p ← rec l
        pure (t :: p.1, p.2 + 1)
inductive RTree where
  | node (v : ℕ) (ks : List RTree)
def lay (k : ℕ) : List RTree × ℕ × ℕ → Coding.Budget (ℕ × List (ℕ × ℕ)) :=
  Coding.Budget.fix fun rec a => match a with
    | ([], _, g) => pure (g, [])
    | (.node v ks :: rest, p, g) => do
      let r ← rec (ks, p + 1 + g, 0)
      let s ← rec (rest, p, g + 1 + min r.1 k)
      pure (s.1, (v, p) :: (r.2 ++ s.2))
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P :=
  ⟨fun S => some ⟨(((reg (readEdges S)).run (2 * S.card + 1)).getD ([], 0)).1 ++
      (((lay S.card ([.node 0 []], 0, 0)).run (2 * S.card + 1)).getD (0, [])).2, readNum S⟩,
    sorry, sorry⟩
end Spec
