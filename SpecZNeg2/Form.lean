import SpecZNeg2.Sum
/-!
# Intersection forms

`Mat n` is an intersection matrix on `n` classes; `Q M v = vᵀ M v`.
Sign convention is geometric: (−2)-curves have `M i i = -2`, so the
target property is *negative* definiteness.
-/
namespace SpecZNeg2

universe u

/-- Vectors and matrices over a coefficient field `K`; `Vec`, `Mat` are the rational ones. -/
abbrev VecOver (K : Type u) (n : Nat) := Fin n → K
abbrev MatOver (K : Type u) (n : Nat) := Fin n → Fin n → K
abbrev Vec (n : Nat) := VecOver Rat n
abbrev Mat (n : Nat) := MatOver Rat n

section Ring
variable {K : Type u} [Lean.Grind.CommRing K]

/-- The quadratic form `vᵀ M v`. -/
def Q {n : Nat} (M : MatOver K n) (v : VecOver K n) : K :=
  sum n (fun i => sum n (fun j => M i j * v i * v j))

/-- `(M v)ᵢ = v · Cᵢ`. -/
def app {n : Nat} (M : MatOver K n) (v : VecOver K n) (i : Fin n) : K :=
  sum n (fun j => M i j * v j)

theorem Q_eq_sum_app {n : Nat} (M : MatOver K n) (v : VecOver K n) :
    Q M v = sum n (fun i => v i * app M v i) :=
  sum_congr n fun i => by unfold app; rw [← sum_mul_left]; exact sum_congr n fun j => by grind

def Symm {n : Nat} (M : MatOver K n) : Prop := ∀ i j, M i j = M j i

/-- `v ≠ 0`, componentwise. -/
def NonZero {n : Nat} (v : VecOver K n) : Prop := ∃ i, v i ≠ 0

/-- `M · m = 0`: `m` is a kernel vector (e.g. fibre multiplicities). -/
def IsKernel {n : Nat} (M : MatOver K n) (m : VecOver K n) : Prop :=
  ∀ i, sum n (fun j => M i j * m j) = 0

end Ring

section Order
variable {K : Type u} [Lean.Grind.CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Off-diagonal entries are intersection numbers of distinct curves: `≥ 0`. -/
def OffDiagNonneg {n : Nat} (M : MatOver K n) : Prop := ∀ i j, i ≠ j → 0 ≤ M i j

def NegSemiDef {n : Nat} (M : MatOver K n) : Prop := ∀ v, Q M v ≤ 0
def NegDef {n : Nat} (M : MatOver K n) : Prop := ∀ v, NonZero v → Q M v < 0

theorem sq_nonneg (x : K) : 0 ≤ x * x := by
  rcases Std.le_total (a := (0:K)) (b := x) with h | h
  · exact Lean.Grind.OrderedRing.mul_nonneg h h
  · exact Lean.Grind.OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h

theorem one_ne_zero' : (1 : K) ≠ 0 := fun h => by
  have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind

theorem mul_ne_zero' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have tri : ∀ x : K, x ≠ 0 → x < 0 ∨ 0 < x := fun x hx => by
    rcases Std.le_total (a := x) (b := 0) with h | h
    · exact .inl (Std.lt_of_le_of_ne h hx)
    · exact .inr (Std.lt_of_le_of_ne h (Ne.symm hx))
  rcases tri a ha with ha | ha <;> rcases tri b hb with hb | hb
  · have := Lean.Grind.OrderedRing.mul_pos_of_neg_of_neg ha hb; grind
  · have := Lean.Grind.OrderedRing.mul_pos (a := -a) (b := b) (by grind) hb; grind
  · have := Lean.Grind.OrderedRing.mul_pos (a := a) (b := -b) ha (by grind); grind
  · have := Lean.Grind.OrderedRing.mul_pos ha hb; grind

theorem eq_zero_of_mul_self_eq_zero {x : K} (h : x * x = 0) : x = 0 :=
  Classical.byContradiction fun hx => by
    rcases Std.le_total (a := x) (b := 0) with h1 | h1
    · have := Lean.Grind.OrderedRing.mul_pos_of_neg_of_neg (Std.lt_of_le_of_ne h1 hx) (Std.lt_of_le_of_ne h1 hx)
      grind
    · have := Lean.Grind.OrderedRing.mul_pos (Std.lt_of_le_of_ne h1 (Ne.symm hx)) (Std.lt_of_le_of_ne h1 (Ne.symm hx))
      grind

/-- A nonzero isotropic vector rules out definiteness. -/
theorem not_negDef_of_isotropic {n : Nat} {M : MatOver K n} {v : VecOver K n}
    (hv : NonZero v) (hQ : 0 ≤ Q M v) : ¬ NegDef M := by
  intro h; have := h v hv; grind

/-- Monotonicity: raising off-diagonal entries raises `Q` on nonnegative vectors. -/
theorem Q_mono {n : Nat} {M N : MatOver K n} {v : VecOver K n}
    (hMN : ∀ i j, M i j ≤ N i j) (hv : ∀ i, 0 ≤ v i) : Q M v ≤ Q N v :=
  sum_le_sum n fun i => sum_le_sum n fun j => by
    have := Lean.Grind.OrderedRing.mul_nonneg (hv i) (hv j)
    have := Lean.Grind.OrderedRing.mul_nonneg (a := N i j - M i j) (by have := hMN i j; grind) this
    grind

/-- **Affine obstruction.** If `M` dominates a configuration `H` admitting a
nonnegative isotropic vector (an affine Dynkin diagram with its null root δ),
then `M` is not negative definite. -/
theorem not_negDef_of_dominates {n : Nat} {M H : MatOver K n} {δ : VecOver K n}
    (hHM : ∀ i j, H i j ≤ M i j) (hδ : ∀ i, 0 ≤ δ i) (hne : NonZero δ) (hQ : Q H δ = 0) :
    ¬ NegDef M :=
  not_negDef_of_isotropic hne (hQ ▸ Q_mono hHM hδ)

end Order

end SpecZNeg2
