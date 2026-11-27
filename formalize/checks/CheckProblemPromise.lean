import Problem
example : Type := Problem.Instance
example : Problem.Instance → ℕ := Problem.size
example : Problem.Instance → Prop := Problem.IsYes
example : Problem.Instance → Prop := Problem.Promise
#print axioms Problem.Instance
#print axioms Problem.size
#print axioms Problem.IsYes
#print axioms Problem.Promise
