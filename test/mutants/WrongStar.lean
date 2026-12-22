import SpecZNeg2
-- Star witness strictness `1/(p+1) + 1/(q+1) + 1/(r+1) > 1`, cleared of denominators.
-- (1,2,4) = E₈ passes: 2·3·5 < 3·5 + 2·5 + 2·3. (1,2,5) = Ẽ₈ is the boundary and must fail.
example : 2 * 3 * 6 < 3 * 6 + 2 * 6 + 2 * 3 := by decide
