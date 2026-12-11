import Problem
import Coding
open DescriptiveComplexity Problem
-- expect: dec recursion
namespace Spec
def h0 (l : List (ℕ × ℕ)) := l ++ l
def h1 (l : List (ℕ × ℕ)) := h0 l
def h2 (l : List (ℕ × ℕ)) := h1 l
def h3 (l : List (ℕ × ℕ)) := h2 l
def h4 (l : List (ℕ × ℕ)) := h3 l
def h5 (l : List (ℕ × ℕ)) := h4 l
def h6 (l : List (ℕ × ℕ)) := h5 l
def h7 (l : List (ℕ × ℕ)) := h6 l
def h8 (l : List (ℕ × ℕ)) := h7 l
def h9 (l : List (ℕ × ℕ)) := h8 l
def h10 (l : List (ℕ × ℕ)) := h9 l
def h11 (l : List (ℕ × ℕ)) := h10 l
def h12 (l : List (ℕ × ℕ)) := h11 l
def h13 (l : List (ℕ × ℕ)) := h12 l
def h14 (l : List (ℕ × ℕ)) := h13 l
def h15 (l : List (ℕ × ℕ)) := h14 l
def h16 (l : List (ℕ × ℕ)) := h15 l
def h17 (l : List (ℕ × ℕ)) := h16 l
def dupH : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, l => l
  | n + 1, l => dupH n (h17 l)
def encoding : Encoding L Instance := baseEncoding
def decoding : Decoding L P IsYes P := ⟨fun S => some ⟨dupH S.card (readEdges S), readNum S⟩, sorry, sorry⟩
end Spec
