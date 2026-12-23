import SpecZNeg2.Form
/-!
# Zariski's lemma

Let `X → Spec ℤ` be a regular arithmetic surface and `F = ∑ mᵢ Cᵢ` the fibre over a
prime `p`. Then `M = (Cᵢ · Cⱼ)` is symmetric, has `Mᵢⱼ ≥ 0` for `i ≠ j`, and
`M m = 0` (since `F · Cⱼ = 0`). Zariski: such `M` is negative semidefinite.

Proof is the identity, with `wᵢ = vᵢ / mᵢ`,
  `vᵀ M v = -½ ∑ᵢⱼ Mᵢⱼ mᵢ mⱼ (wᵢ - wⱼ)²`.
This is the local (at `p`) half of "positivity forces finiteness".
-/
namespace SpecZNeg2

/-- The Zariski identity `vᵀMv = -∑ᵢⱼ ½ Mᵢⱼ mᵢ mⱼ (vᵢ/mᵢ - vⱼ/mⱼ)²`. -/
theorem zariski_identity {n : Nat} {M : Mat n} {m : Vec n}
    (hS : Symm M) (hm : ∀ i, 0 < m i) (hK : IsKernel M m) (v : Vec n) :
    Q M v = - sum n (fun i => sum n (fun j =>
      1/2 * (M i j * m i * m j * ((v i / m i - v j / m j) * (v i / m i - v j / m j))))) := by
  let w : Vec n := fun i => v i / m i
  have hvw : ∀ i, v i = m i * w i := fun i => by
    have := hm i; simp only [w]; grind
  let A : Fin n → Fin n → Rat := fun i j => (1/2 * (m i * w i * w i)) * (M i j * m j)
  let B : Fin n → Fin n → Rat := fun i j => (1/2 * (m j * w j * w j)) * (M i j * m i)
  let C : Fin n → Fin n → Rat := fun i j => 1/2 * (M i j * m i * m j * ((w i - w j) * (w i - w j)))
  have hT : ∀ i j, M i j * v i * v j = A i j + B i j - C i j := by
    intro i j; rw [hvw i, hvw j]; simp only [A, B, C]; grind
  have hA : sum n (fun i => sum n (fun j => A i j)) = 0 :=
    sum_eq_zero n fun i => by simp only [A]; rw [sum_mul_left, hK i]; grind
  have hB : sum n (fun i => sum n (fun j => B i j)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero n fun j => ?_
    simp only [B]; rw [sum_mul_left]
    have : sum n (fun i => M i j * m i) = 0 := by
      rw [← hK j]; exact sum_congr n fun i => by rw [hS]
    rw [this]; grind
  have hQ : Q M v = sum n (fun i => sum n (fun j => A i j))
      + sum n (fun i => sum n (fun j => B i j)) - sum n (fun i => sum n (fun j => C i j)) := by
    unfold Q
    rw [← sum_add, ← sum_sub]
    exact sum_congr n fun i => by
      rw [← sum_add, ← sum_sub]; exact sum_congr n fun j => hT i j
  rw [hQ, hA, hB]; grind

theorem zariski_term_nonneg {n : Nat} {M : Mat n} {m : Vec n}
    (hO : OffDiagNonneg M) (hm : ∀ i, 0 < m i) (v : Vec n) (i j : Fin n) :
    0 ≤ 1/2 * (M i j * m i * m j * ((v i / m i - v j / m j) * (v i / m i - v j / m j))) := by
  by_cases hij : i = j
  · subst hij; grind
  · have h2 := Rat.mul_nonneg (hO i j hij) (Rat.le_of_lt (hm i))
    have h3 := Rat.mul_nonneg h2 (Rat.le_of_lt (hm j))
    have h4 := Rat.mul_nonneg h3 (sq_nonneg (v i / m i - v j / m j))
    grind

/-- **Zariski's lemma.** -/
theorem zariski {n : Nat} {M : Mat n} {m : Vec n}
    (hS : Symm M) (hO : OffDiagNonneg M) (hm : ∀ i, 0 < m i) (hK : IsKernel M m) :
    NegSemiDef M := fun v => by
  rw [zariski_identity hS hm hK v]
  have := sum_nonneg n fun i => sum_nonneg n fun j => zariski_term_nonneg hO hm v i j
  grind

/-- Equality case: `vᵀMv = 0` forces `vᵢ/mᵢ = vⱼ/mⱼ` across every edge. -/
theorem zariski_eq {n : Nat} {M : Mat n} {m : Vec n}
    (hS : Symm M) (hO : OffDiagNonneg M) (hm : ∀ i, 0 < m i) (hK : IsKernel M m)
    {v : Vec n} (hQ : Q M v = 0) {i j : Fin n} (hij : 0 < M i j) :
    v i * m j = v j * m i := by
  rw [zariski_identity hS hm hK v] at hQ
  have h0 := eq_zero_of_sum_eq_zero n (fun i => sum_nonneg n fun j => zariski_term_nonneg hO hm v i j)
    (by grind) i
  have h1 := eq_zero_of_sum_eq_zero n (fun j => zariski_term_nonneg hO hm v i j) h0 j
  have hmi := hm i; have hmj := hm j
  have hpos : 0 < M i j * m i * m j := Rat.mul_pos (Rat.mul_pos hij hmi) hmj
  have hsq : (v i / m i - v j / m j) * (v i / m i - v j / m j) = 0 := by
    apply Classical.byContradiction; intro hne
    have := Rat.mul_pos hpos (by have := sq_nonneg (v i / m i - v j / m j); grind :
      0 < (v i / m i - v j / m j) * (v i / m i - v j / m j))
    grind
  have : v i / m i = v j / m j := by grind
  grind

/-! ### Deleting a component: from semidefinite to definite -/

/-- `j` is reachable from component `0` along positive intersections. -/
inductive Reach {n : Nat} (M : Mat n) (o : Fin n) : Fin n → Prop
  | base : Reach M o o
  | step {i j} : Reach M o i → 0 < M i j → Reach M o j

/-- Delete component `0`. -/
def Mat.drop0 {n : Nat} (M : Mat (n+1)) : Mat n := fun i j => M i.succ j.succ

/-- Extend by zero at component `0`. -/
def Vec.ext0 {n : Nat} (v : Vec n) : Vec (n+1) := fun i => Fin.cases 0 v i

theorem Q_ext0 {n : Nat} (M : Mat (n+1)) (v : Vec n) : Q M (Vec.ext0 v) = Q M.drop0 v := by
  unfold Q
  rw [sum_succ_zero]
  have h0 : sum (n+1) (fun j => M 0 j * (Vec.ext0 v) 0 * (Vec.ext0 v) j) = 0 :=
    sum_eq_zero _ fun j => by simp [Vec.ext0]
  rw [h0]
  refine (by grind : ∀ a b : Rat, a = b → 0 + a = b) _ _ (sum_congr n fun i => ?_)
  rw [sum_succ_zero]; simp [Vec.ext0, Mat.drop0] <;> grind

/-- **Strict Zariski.** If the fibre is connected, deleting any one component
(here `0`, the identity component) leaves a negative *definite* configuration. -/
theorem negDef_drop0 {n : Nat} {M : Mat (n+1)} {m : Vec (n+1)}
    (hS : Symm M) (hO : OffDiagNonneg M) (hm : ∀ i, 0 < m i) (hK : IsKernel M m)
    (hconn : ∀ j, Reach M 0 j) : NegDef M.drop0 := by
  intro v ⟨i, hvi⟩
  rw [← Q_ext0]
  have hle := zariski hS hO hm hK (Vec.ext0 v)
  apply Classical.byContradiction; intro hlt
  have hQ : Q M (Vec.ext0 v) = 0 := by grind
  have hz : ∀ j, Reach M 0 j → (Vec.ext0 v) j = 0 := by
    intro j hj
    induction hj with
    | base => simp [Vec.ext0]
    | step _ hpos ih =>
      rename_i a b
      have := zariski_eq hS hO hm hK hQ hpos
      rw [ih] at this
      have := hm a
      grind
  exact hvi (by simpa [Vec.ext0] using hz i.succ (hconn i.succ))

end SpecZNeg2
