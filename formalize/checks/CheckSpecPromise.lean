import Spec
open DescriptiveComplexity
example : MainStatement =
    ((∃ P : DecisionProblem Spec.L, P ∈ DescriptiveComplexity.@MEM@ ∧
        Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem) ∧
     (∀ P : DecisionProblem Spec.L,
        Spec.wellFormed ⊓ Spec.promise ⊓ P = Spec.wellFormed ⊓ Spec.promise ⊓ Spec.problem →
        DescriptiveComplexity.@HARD@ P)) := rfl
example : DecisionProblem Spec.L := Spec.promise
example : Spec.encoding.Faithful Problem.Promise (Spec.wellFormed ⊓ Spec.promise) :=
  Spec.promise_faithful
example : ∀ (S : FinPresentation Spec.L) (i : Problem.Instance), i ∈ Spec.decoding.dec S →
    (Problem.Promise i ↔ Spec.promise (Fin S.card)) := Spec.promise_sound
example : DecisionProblem Spec.L := Spec.problem
example : Spec.wellFormed = DecisionProblem.ofSentence Spec.wfSentence := rfl
example : Encoding Spec.L Problem.Instance := Spec.encoding
example : Spec.encoding.size = Problem.size := Spec.encoding_size
example : Spec.encoding.Faithful Problem.IsYes (Spec.wellFormed ⊓ Spec.problem) := Spec.faithful
example : Decoding Spec.L Spec.wellFormed Problem.IsYes Spec.problem := Spec.decoding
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
#print axioms Spec.promise_faithful
#print axioms Spec.promise_sound
