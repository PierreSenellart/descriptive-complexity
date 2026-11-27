import Spec
open DescriptiveComplexity
example : MainStatement =
    ((∀ q, (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.@MEM@) ∧
     (∀ c, ∃ q, Problem.caseOf q = c ∧
       DescriptiveComplexity.@HARD@ (Spec.wellFormed q ⊓ Spec.problem q))) := rfl
example (q : Problem.Param) : DecisionProblem (Spec.L q) := Spec.problem q
example (q : Problem.Param) :
    Spec.wellFormed q = DecisionProblem.ofSentence (Spec.wfSentence q) := rfl
example (q : Problem.Param) : Encoding (Spec.L q) Problem.Instance := Spec.encoding q
example (q : Problem.Param) : (Spec.encoding q).size = Problem.size := Spec.encoding_size q
example (q : Problem.Param) :
    (Spec.encoding q).Faithful (Problem.IsYes q) (Spec.wellFormed q ⊓ Spec.problem q) :=
  Spec.faithful q
example (q : Problem.Param) :
    Decoding (Spec.L q) (Spec.wellFormed q) (Problem.IsYes q) (Spec.problem q) := Spec.decoding q
-- The encoder and the decoder must be computations: these two definitions
-- are compiled, which fails if either is noncomputable.
def checkEncoderComputable (q : Problem.Param) (i : Problem.Instance) {n : ℕ}
    (R : (Spec.L q).Relations n) (x : Fin n → (Spec.encoding q).Univ i) : Bool :=
  (Spec.encoding q).relBool i R x
def checkDecoderComputable (q : Problem.Param) :
    FinPresentation (Spec.L q) → Option Problem.Instance := (Spec.decoding q).dec
#print axioms MainStatement
#print axioms Spec.encoding_size
#print axioms Spec.faithful
#print axioms Spec.decoding
