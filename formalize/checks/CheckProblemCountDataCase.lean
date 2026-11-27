import Problem
example : Type := Problem.Param
example : Type := Problem.Case
example : Problem.Param → Problem.Case := Problem.caseOf
example : Type := Problem.Instance
example : Problem.Instance → ℕ := Problem.size
example : Problem.Param → Problem.Instance → ℕ := Problem.count
#print axioms Problem.Param
#print axioms Problem.Case
#print axioms Problem.caseOf
#print axioms Problem.Instance
#print axioms Problem.size
#print axioms Problem.count
