import SpecZNeg2
open SpecZNeg2
-- E₈ certificate with one weight perturbed (420 → 421): the factorisation must fail.
example : ∀ i j, (840 : Int) * Kodaira.IIstar.config i j
    = - sumZ 8 (fun k => cert_IIstar.L k i * (ofList [421, 140, 70, 42, 28, 20, 15, 105] : IVec 8) k * cert_IIstar.L k j) := by decide
