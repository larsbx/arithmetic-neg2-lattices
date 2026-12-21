import SpecZNeg2
open SpecZNeg2
-- II* with the branch multiplicity 6 replaced by 5: F·Cⱼ ≠ 0, Zariski's hypothesis must fail.
example : ∀ i, sumZ 9 (fun j => Kodaira.IIstar.fibre i j * (ofList [1,2,3,4,5,5,4,2,3] : IVec 9) j) = 0 := by decide
