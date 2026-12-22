import SpecZNeg2
open SpecZNeg2
-- A class `C` orthogonal to both rulings with `C² = +2`: its projected kernel is `(2)`,
-- which is not semidefinite. The same proof with `C² = −2` is accepted; this must be rejected.
def M : Mat 3 := fun i j => match i.val, j.val with
  | 0, 0 => 2 | 1, 2 | 2, 1 => 1 | _, _ => 0
example : NegSemiDef (proj (k := 1) M) := fun w => by
  have := sq_nonneg (w 0); simp [Q, sum, proj, M]; grind
