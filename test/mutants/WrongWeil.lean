import SpecZNeg2
-- One point past the Weil bound: g = 1, q = 4, N = 10 gives (N − q − 1)² = 25 > 16 = 4g²q.
-- `weilHodge_boundary` (N = 9) is accepted; this must be rejected.
example : SpecZNeg2.WeilHodge (K := Rat) 4 1 10 := (SpecZNeg2.weilHodge_iff (by grind)).mpr (by grind)
