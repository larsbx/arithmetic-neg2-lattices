import SpecZNeg2
open SpecZNeg2
/-- Mutant: the span-level Hodge index at the countermodel's numerics (4, 1, 10). -/
example : WeilHodge (4 : Rat) 1 10 := (weilHodge_iff (by grind)).mpr (by grind)
