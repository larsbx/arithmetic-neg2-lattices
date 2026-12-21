import SpecZNeg2.Sum
/-!
# Intersection forms

`Mat n` is an intersection matrix on `n` classes; `Q M v = vᵀ M v`.
Sign convention is geometric: (−2)-curves have `M i i = -2`, so the
target property is *negative* definiteness.
-/
namespace SpecZNeg2

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (n : Nat) := Fin n → Fin n → Rat

/-- The quadratic form `vᵀ M v`. -/
def Q {n : Nat} (M : Mat n) (v : Vec n) : Rat :=
  sum n (fun i => sum n (fun j => M i j * v i * v j))

def Symm {n : Nat} (M : Mat n) : Prop := ∀ i j, M i j = M j i

/-- Off-diagonal entries are intersection numbers of distinct curves: `≥ 0`. -/
def OffDiagNonneg {n : Nat} (M : Mat n) : Prop := ∀ i j, i ≠ j → 0 ≤ M i j

def NegSemiDef {n : Nat} (M : Mat n) : Prop := ∀ v, Q M v ≤ 0
/-- `v ≠ 0`, componentwise. -/
def NonZero {n : Nat} (v : Vec n) : Prop := ∃ i, v i ≠ 0
def NegDef {n : Nat} (M : Mat n) : Prop := ∀ v, NonZero v → Q M v < 0

/-- `M · m = 0`: `m` is a kernel vector (e.g. fibre multiplicities). -/
def IsKernel {n : Nat} (M : Mat n) (m : Vec n) : Prop :=
  ∀ i, sum n (fun j => M i j * m j) = 0

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases (Rat.le_total : (0:Rat) ≤ x ∨ x ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind

/-- A nonzero isotropic vector rules out definiteness. -/
theorem not_negDef_of_isotropic {n : Nat} {M : Mat n} {v : Vec n}
    (hv : NonZero v) (hQ : 0 ≤ Q M v) : ¬ NegDef M := by
  intro h; have := h v hv; grind

/-- Monotonicity: raising off-diagonal entries raises `Q` on nonnegative vectors. -/
theorem Q_mono {n : Nat} {M N : Mat n} {v : Vec n}
    (hMN : ∀ i j, M i j ≤ N i j) (hv : ∀ i, 0 ≤ v i) : Q M v ≤ Q N v :=
  sum_le_sum n fun i => sum_le_sum n fun j => by
    have := Rat.mul_nonneg (hv i) (hv j)
    have := Rat.mul_nonneg (a := N i j - M i j) (by have := hMN i j; grind) this
    grind

/-- **Affine obstruction.** If `M` dominates a configuration `H` admitting a
nonnegative isotropic vector (an affine Dynkin diagram with its null root δ),
then `M` is not negative definite. -/
theorem not_negDef_of_dominates {n : Nat} {M H : Mat n} {δ : Vec n}
    (hHM : ∀ i j, H i j ≤ M i j) (hδ : ∀ i, 0 ≤ δ i) (hne : NonZero δ) (hQ : Q H δ = 0) :
    ¬ NegDef M :=
  not_negDef_of_isotropic hne (hQ ▸ Q_mono hHM hδ)

end SpecZNeg2
