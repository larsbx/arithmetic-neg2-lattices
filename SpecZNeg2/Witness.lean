import SpecZNeg2.Dichotomy
/-!
# Finite-type witnesses (Kac's criterion, one direction)

Generalised Zariski identity, for symmetric `G` and `x > 0`, with `w = v / x`:

  `vᵀGv = ∑ᵢ (Gx)ᵢ xᵢ wᵢ² − ½ ∑ᵢⱼ Gᵢⱼ xᵢ xⱼ (wᵢ − wⱼ)²`.

Zariski's lemma is the case `Gx = 0`. If instead `Gx ≤ 0` with strict inequality
somewhere, and the configuration is connected, then `G` is negative **definite**
(`negDef_of_witness`).

Duality with pseudo-fibres (`witness_excludes_pseudoFibre`): a configuration
cannot carry both a witness and a pseudo-fibre, since `uᵀ(Gx) < 0 ≤ xᵀ(Gu)`.
So proving `PseudoFibre.ContainsAffine` on an ADE-shaped support comes down to
writing down an explicit positive `x`.
-/
namespace SpecZNeg2

theorem zariski_identity_gen {n : Nat} {M : Mat n} {x : Vec n}
    (hS : Symm M) (hx : ∀ i, 0 < x i) (v : Vec n) :
    Q M v = sum n (fun i => app M x i * (x i * ((v i / x i) * (v i / x i))))
      - sum n (fun i => sum n (fun j =>
          1/2 * (M i j * x i * x j * ((v i / x i - v j / x j) * (v i / x i - v j / x j))))) := by
  let w : Vec n := fun i => v i / x i
  have hvw : ∀ i, v i = x i * w i := fun i => by have := hx i; simp only [w]; grind
  let A : Fin n → Fin n → Rat := fun i j => (1/2 * (x i * w i * w i)) * (M i j * x j)
  let B : Fin n → Fin n → Rat := fun i j => (1/2 * (x j * w j * w j)) * (M i j * x i)
  let C : Fin n → Fin n → Rat := fun i j => 1/2 * (M i j * x i * x j * ((w i - w j) * (w i - w j)))
  have hT : ∀ i j, M i j * v i * v j = A i j + B i j - C i j := by
    intro i j; rw [hvw i, hvw j]; simp only [A, B, C]; grind
  have hA : sum n (fun i => sum n (fun j => A i j))
      = sum n (fun i => 1/2 * (app M x i * (x i * (w i * w i)))) :=
    sum_congr n fun i => by simp only [A]; rw [sum_mul_left]; unfold app; grind
  have hB : sum n (fun i => sum n (fun j => B i j))
      = sum n (fun i => 1/2 * (app M x i * (x i * (w i * w i)))) := by
    rw [sum_comm]
    refine sum_congr n fun j => ?_
    simp only [B]; rw [sum_mul_left]
    have : sum n (fun i => M i j * x i) = app M x j :=
      sum_congr n fun i => by rw [hS]
    rw [this]; grind
  have hQ : Q M v = sum n (fun i => sum n (fun j => A i j))
      + sum n (fun i => sum n (fun j => B i j)) - sum n (fun i => sum n (fun j => C i j)) := by
    unfold Q
    rw [← sum_add, ← sum_sub]
    exact sum_congr n fun i => by
      rw [← sum_add, ← sum_sub]; exact sum_congr n fun j => hT i j
  rw [hQ, hA, hB, ← sum_add]
  congr 1
  exact sum_congr n fun i => by grind

/-- **Finite-type witness ⇒ negative definite.** -/
theorem negDef_of_witness {n : Nat} {M : Mat n} {x : Vec n}
    (hS : Symm M) (hO : OffDiagNonneg M) (hx : ∀ i, 0 < x i)
    (hle : ∀ i, app M x i ≤ 0) {i₀ : Fin n} (hlt : app M x i₀ < 0)
    (hconn : ∀ j, Reach M i₀ j) : NegDef M := by
  intro v ⟨k, hvk⟩
  have hid := zariski_identity_gen hS hx v
  have hterm : ∀ i, app M x i * (x i * ((v i / x i) * (v i / x i))) ≤ 0 := fun i => by
    have h1 := Rat.mul_nonneg (Rat.le_of_lt (hx i)) (sq_nonneg (v i / x i))
    have h2 := Rat.mul_nonneg (a := -app M x i) (by have := hle i; grind) h1
    grind
  have hC : ∀ i j, 0 ≤ 1/2 * (M i j * x i * x j * ((v i / x i - v j / x j) * (v i / x i - v j / x j))) :=
    fun i j => zariski_term_nonneg (m := x) hO hx v i j
  have hS1 : sum n (fun i => app M x i * (x i * ((v i / x i) * (v i / x i)))) ≤ 0 := by
    have := sum_nonneg n (f := fun i => -(app M x i * (x i * ((v i / x i) * (v i / x i)))))
      fun i => by have := hterm i; grind
    rw [show (fun i => -(app M x i * (x i * ((v i / x i) * (v i / x i)))))
        = (fun i => (-1) * (app M x i * (x i * ((v i / x i) * (v i / x i))))) from
        funext fun i => by grind, sum_mul_left] at this
    grind
  have hS2 := sum_nonneg n fun i => sum_nonneg n fun j => hC i j
  apply Classical.byContradiction; intro hnot
  have h0 : Q M v = 0 := by grind
  have hA0 : sum n (fun i => app M x i * (x i * ((v i / x i) * (v i / x i)))) = 0 := by grind
  have hC0 : sum n (fun i => sum n (fun j =>
      1/2 * (M i j * x i * x j * ((v i / x i - v j / x j) * (v i / x i - v j / x j))))) = 0 := by grind
  -- `w` vanishes at the strict vertex
  have hw0 : v i₀ / x i₀ = 0 := by
    have := eq_zero_of_sum_eq_zero n (f := fun i => -(app M x i * (x i * ((v i / x i) * (v i / x i)))))
      (fun i => by have := hterm i; grind)
      (by rw [show (fun i => -(app M x i * (x i * ((v i / x i) * (v i / x i)))))
            = (fun i => (-1) * (app M x i * (x i * ((v i / x i) * (v i / x i))))) from
            funext fun i => by grind, sum_mul_left, hA0]; grind) i₀
    have hxi := hx i₀
    apply Classical.byContradiction; intro hne
    have hsq : 0 < (v i₀ / x i₀) * (v i₀ / x i₀) := by
      rcases (by grind : v i₀ / x i₀ < 0 ∨ 0 < v i₀ / x i₀) with h | h
      · have := Rat.mul_pos (a := -(v i₀ / x i₀)) (b := -(v i₀ / x i₀)) (by grind) (by grind); grind
      · exact Rat.mul_pos h h
    have := Rat.mul_pos (Rat.mul_pos (a := -app M x i₀) (by grind) hxi) hsq
    grind
  -- and is constant along edges
  have hedge : ∀ {i j}, 0 < M i j → v i / x i = v j / x j := fun {i j} hij => by
    have h1 := eq_zero_of_sum_eq_zero n (fun i => sum_nonneg n fun j => hC i j) hC0 i
    have h2 := eq_zero_of_sum_eq_zero n (fun j => hC i j) h1 j
    have hpos : 0 < M i j * x i * x j := Rat.mul_pos (Rat.mul_pos hij (hx i)) (hx j)
    apply Classical.byContradiction; intro hne
    have hsq : 0 < (v i / x i - v j / x j) * (v i / x i - v j / x j) := by
      rcases (by grind : v i / x i - v j / x j < 0 ∨ 0 < v i / x i - v j / x j) with h | h
      · have := Rat.mul_pos (a := -(v i / x i - v j / x j)) (b := -(v i / x i - v j / x j))
          (by grind) (by grind); grind
      · exact Rat.mul_pos h h
    have := Rat.mul_pos hpos hsq
    grind
  have hall : ∀ j, Reach M i₀ j → v j / x j = 0 := by
    intro j hj
    induction hj with
    | base => exact hw0
    | step _ hpos ih => rw [← hedge hpos]; exact ih
  have := hall k (hconn k)
  have hxk := hx k
  exact hvk (by
    have e : v k = x k * (v k / x k) := by grind
    rw [e, this]; grind)

/-- **Duality.** A witness and a pseudo-fibre whose support is everything cannot
coexist. -/
theorem witness_excludes_pseudoFibre {n : Nat} {M : Mat n} {x : Vec n}
    (hS : Symm M) (hx : ∀ i, 0 < x i) (hle : ∀ i, app M x i ≤ 0) {i₀ : Fin n}
    (hlt : app M x i₀ < 0) {u : Fin n → Nat} (hfull : ∀ i, u i ≠ 0)
    (hu : ∀ i, u i ≠ 0 → 0 ≤ app M (toQ u) i) : False := by
  -- uᵀ(Mx) = xᵀ(Mu)
  have hsym : sum n (fun i => toQ u i * app M x i) = sum n (fun i => x i * app M (toQ u) i) := by
    unfold app
    rw [sum_congr n fun i => (sum_mul_left n _ _).symm, sum_comm]
    refine sum_congr n fun j => ?_
    rw [← sum_mul_left]
    exact sum_congr n fun i => by rw [hS]; grind
  have hR : 0 ≤ sum n (fun i => x i * app M (toQ u) i) :=
    sum_nonneg n fun i => Rat.mul_nonneg (Rat.le_of_lt (hx i)) (hu i (hfull i))
  have hL : sum n (fun i => toQ u i * app M x i) < 0 := by
    have hpos : 0 < toQ u i₀ := by
      have := toQ_nonneg u i₀
      rcases (by grind : toQ u i₀ = 0 ∨ 0 < toQ u i₀) with h | h
      · exact absurd (toQ_eq_zero h) (hfull i₀)
      · exact h
    have hneg := sum_pos_of n (f := fun i => -(toQ u i * app M x i))
      (fun i => by have := Rat.mul_nonneg (toQ_nonneg u i) (a := toQ u i) (b := -app M x i)
                     (by have := hle i; grind); grind)
      i₀ (by have := Rat.mul_pos hpos (a := toQ u i₀) (b := -app M x i₀) (by grind); grind)
    rw [show (fun i => -(toQ u i * app M x i)) = (fun i => (-1) * (toQ u i * app M x i)) from
      funext fun i => by grind, sum_mul_left] at hneg
    grind
  grind

end SpecZNeg2
