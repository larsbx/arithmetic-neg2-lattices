import SpecZNeg2
open SpecZNeg2
/-- Mutant: a linear F₁-square with Weil numerics (q, g, N) = (4, 1, 10), one past the bound. -/
example : ∃ (S : F1Square Rat) (_ : S.Linear) (Δ Γ : S.Cl),
    S.pair Δ S.F₁ = 1 ∧ S.pair Δ S.F₂ = 1 ∧ S.pair Γ S.F₁ = 4 ∧ S.pair Γ S.F₂ = 1 ∧
    S.pair Δ Δ = 2 - 2 * 1 ∧ S.pair Γ Γ = 4 * (2 - 2 * 1) ∧ S.pair Δ Γ = 10 :=
  (weil_realizable (by grind)).mpr (by grind)
