import Problem
example : Type := Problem.Instance
example : Problem.Instance → ℕ := Problem.size
example : Problem.Instance → ℕ := Problem.count
#print axioms Problem.Instance
#print axioms Problem.size
#print axioms Problem.count
