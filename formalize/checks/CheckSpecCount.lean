import Spec
open DescriptiveComplexity
example : MainStatement = DescriptiveComplexity.@CLAIM@ (Spec.problem.restrict Spec.wfSentence) := rfl
noncomputable example : CountingProblem Spec.L := Spec.problem
example : Spec.wellFormed = DecisionProblem.ofSentence Spec.wfSentence := rfl
example : Encoding Spec.L Problem.Instance := Spec.encoding
example : Spec.encoding.size = Problem.size := Spec.encoding_size
example : Spec.encoding.CountFaithful Problem.count (Spec.problem.restrict Spec.wfSentence) :=
  Spec.faithful
example : CountDecoding Spec.L Spec.wellFormed Problem.count Spec.problem := Spec.decoding
-- The encoder and the decoder must be computations: these two definitions
-- are compiled, which fails if either is noncomputable.
def checkEncoderComputable (i : Problem.Instance) {n : ℕ} (R : Spec.L.Relations n)
    (x : Fin n → Spec.encoding.Univ i) : Bool := Spec.encoding.relBool i R x
def checkDecoderComputable : FinPresentation Spec.L → Option Problem.Instance :=
  Spec.decoding.dec
#print axioms MainStatement
#print axioms Spec.encoding_size
#print axioms Spec.faithful
#print axioms Spec.decoding
