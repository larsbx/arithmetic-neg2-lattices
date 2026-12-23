import SpecZNeg2
open SpecZNeg2
/-- Mutant: the trial vector's quadratic value off by one (true value 18). -/
example : Q (weilGram (4 : Rat) 1 10) (weilVec 4 5 2) = 17 := by
  rw [Q_weilVec]; simp only [weilForm]; grind
