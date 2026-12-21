import SpecZNeg2.ADE
/-!
# The pseudo-fibre dichotomy

For an integral, symmetric configuration of (−2)-curves with nonnegative
off-diagonal intersections:

  `NegDef G  ⇔  there is no pseudo-fibre`,

where a **pseudo-fibre** is a nonzero effective integral divisor `u = ∑ uᵢ Cᵢ`
with `u · Cᵢ ≥ 0` for every component `Cᵢ` in its support. A genuine fibre
`F` (where `F · Cᵢ = 0`) is the prototype. No classification is used.

Proof of `⇐`: if `G` is not definite, some `v ≠ 0` has `vᵀGv ≥ 0`. Replacing `v`
by `|v|` only increases `vᵀGv`, and scaling clears denominators, which gives an
effective `u` with `uᵀGu ≥ 0`. Take `u` of minimal degree `∑uᵢ`. If some
`uᵃ > 0` had `u · Cₐ < 0`, then by integrality `u · Cₐ ≤ −1`, so
  `(u − Cₐ)² = u² − 2 u·Cₐ + Cₐ² ≥ u² + 2 − 2 ≥ 0`,
and `u − Cₐ` would be a smaller effective solution (it is nonzero, since `Cₐ² = −2 < 0`).

Consequence: `ADE.Combinatorial` reduces to `PseudoFibre.ContainsAffine`, i.e.
every pseudo-fibre on (−2)-curves contains an affine (Kodaira) configuration.
That statement needs no connectivity hypothesis.
-/
namespace SpecZNeg2

/-! ### Linear algebra -/

/-- `(G v)ᵢ = v · Cᵢ`. -/
def app {n : Nat} (G : Mat n) (v : Vec n) (i : Fin n) : Rat := sum n (fun j => G i j * v j)

def basis {n : Nat} (a : Fin n) : Vec n := fun j => if j = a then 1 else 0

theorem Q_eq_sum_app {n : Nat} (G : Mat n) (v : Vec n) :
    Q G v = sum n (fun i => v i * app G v i) :=
  sum_congr n fun i => by unfold app; rw [← sum_mul_left]; exact sum_congr n fun j => by grind

theorem sum_mul_basis {n : Nat} (a : Fin n) (f : Fin n → Rat) :
    sum n (fun j => f j * basis a j) = f a := by
  rw [sum_congr n (g := fun j => if j = a then f a else 0) fun j => by
    unfold basis; by_cases h : j = a
    · subst h; simp <;> grind
    · simp [h] <;> grind]
  exact sum_ite_eq n a _

theorem sum_basis_mul {n : Nat} (a : Fin n) (f : Fin n → Rat) :
    sum n (fun j => basis a j * f j) = f a := by
  rw [sum_congr n (g := fun j => f j * basis a j) fun j => by grind]; exact sum_mul_basis a f

/-- `(v − Cₐ)² = v² − 2 v·Cₐ + Cₐ²`. -/
theorem Q_sub_basis {n : Nat} {G : Mat n} (hS : Symm G) (v : Vec n) (a : Fin n) :
    Q G (fun j => v j - basis a j) = Q G v - 2 * app G v a + G a a := by
  let e := basis a
  have pt : ∀ i j, G i j * (v i - e i) * (v j - e j)
      = G i j * v i * v j - (G i j * v i) * e j - e i * (G i j * v j) + (G i j * e i) * e j :=
    fun i j => by grind
  have S2 : sum n (fun i => sum n (fun j => (G i j * v i) * e j)) = app G v a := by
    rw [sum_congr n fun i => sum_mul_basis a (fun j => G i j * v i)]
    exact sum_congr n fun i => by rw [hS] <;> grind
  have S3 : sum n (fun i => sum n (fun j => e i * (G i j * v j))) = app G v a := by
    rw [sum_congr n fun i => sum_mul_left n (e i) (fun j => G i j * v j)]
    exact sum_basis_mul a (fun i => app G v i)
  have S4 : sum n (fun i => sum n (fun j => (G i j * e i) * e j)) = G a a := by
    rw [sum_congr n fun i => sum_mul_basis a (fun j => G i j * e i)]
    rw [sum_congr n (g := fun i => e i * G i a) fun i => by grind]
    exact sum_basis_mul a (fun i => G i a)
  unfold Q
  rw [sum_congr n fun i => sum_congr n fun j => pt i j]
  rw [sum_congr n fun i => by rw [sum_add, sum_sub, sum_sub]]
  rw [sum_add, sum_sub, sum_sub, S2, S3, S4]
  grind

/-- Scaling: `(c v)² = c² v²`. -/
theorem Q_smul {n : Nat} (G : Mat n) (c : Rat) (v : Vec n) :
    Q G (fun i => c * v i) = c * c * Q G v := by
  unfold Q
  rw [← sum_mul_left]
  exact sum_congr n fun i => by
    rw [← sum_mul_left]; exact sum_congr n fun j => by grind

/-! ### Absolute values -/

def rabs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem rabs_nonneg (x : Rat) : 0 ≤ rabs x := by unfold rabs; split <;> grind

theorem rabs_mul_self (x : Rat) : rabs x * rabs x = x * x := by unfold rabs; split <;> grind

theorem mul_le_rabs (x y : Rat) : x * y ≤ rabs x * rabs y := by
  unfold rabs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [hx, hy, ite_true, ite_false]
  · grind
  · have := Rat.mul_nonneg (a := x) (b := -y) hx (by grind); grind
  · have := Rat.mul_nonneg (a := -x) (b := y) (by grind) hy; grind
  · grind

theorem rabs_ne_zero {x : Rat} (h : x ≠ 0) : rabs x ≠ 0 := by unfold rabs; split <;> grind

/-- Taking absolute values only increases the form. -/
theorem Q_le_Q_rabs {n : Nat} {G : Mat n} (hO : OffDiagNonneg G) (v : Vec n) :
    Q G v ≤ Q G (fun i => rabs (v i)) :=
  sum_le_sum n fun i => sum_le_sum n fun j => by
    by_cases h : i = j
    · subst h
      rw [Rat.mul_assoc, Rat.mul_assoc, rabs_mul_self]; exact Rat.le_refl
    · have := Rat.mul_nonneg (hO i j h) (by have := mul_le_rabs (v i) (v j); grind :
        0 ≤ rabs (v i) * rabs (v j) - v i * v j)
      grind

/-! ### Effective integral divisors -/

/-- An effective integral divisor, as a rational vector. -/
def toQ {n : Nat} (u : Fin n → Nat) : Vec n := fun i => ((u i : Int) : Rat)

theorem toQ_nonneg {n : Nat} (u : Fin n → Nat) (i : Fin n) : 0 ≤ toQ u i :=
  Rat.intCast_nonneg.mpr (by omega)

theorem toQ_eq_zero {n : Nat} {u : Fin n → Nat} {i : Fin n} (h : toQ u i = 0) : u i = 0 := by
  have : ((u i : Int)) = 0 := Rat.intCast_inj.mp (by simpa [toQ] using h)
  omega

theorem mul_den (x : Rat) : x * (x.den : Rat) = (x.num : Rat) := by
  have h := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div] at h
  have hc : (((x.den : Nat) : Int) : Rat) = ((x.den : Nat) : Rat) := Rat.intCast_natCast _
  rw [hc] at h
  have hd : ((x.den : Nat) : Rat) ≠ 0 := by
    have := Rat.den_pos x; intro h0; have := (Rat.natCast_eq_zero_iff).mp h0; omega
  calc x * (x.den : Rat) = ((x.num : Rat) / (x.den : Rat)) * (x.den : Rat) := by rw [h]
    _ = (x.num : Rat) := by grind

def prodN : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodN n (fun i => f i.castSucc) * f (Fin.last n)

theorem prodN_dvd (n : Nat) (f : Fin n → Nat) (i : Fin n) : ∃ k, prodN n f = f i * k := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases hl : i = Fin.last n
    · subst hl; exact ⟨prodN n (fun i => f i.castSucc), by simp only [prodN]; grind⟩
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.castSucc :=
        ⟨⟨i.val, by have := i.isLt; simp [Fin.ext_iff] at hl; omega⟩, by simp⟩
      obtain ⟨k, hk⟩ := ih (fun i => f i.castSucc) i'
      exact ⟨k * f (Fin.last n), by simp only [prodN, hk]; grind⟩

theorem prodN_pos (n : Nat) (f : Fin n → Nat) (h : ∀ i, 0 < f i) : 0 < prodN n f := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (ih _ fun i => h _) (h _)

/-- Clearing denominators of a nonnegative rational vector. -/
theorem clear_denominators {n : Nat} (w : Vec n) (hw : ∀ i, 0 ≤ w i) :
    ∃ (D : Nat) (u : Fin n → Nat), 0 < D ∧ ∀ i, toQ u i = w i * (D : Rat) := by
  let D := prodN n (fun i => (w i).den)
  have hD : 0 < D := prodN_pos n _ fun i => Rat.den_pos _
  have hz : ∀ i, ∃ z : Int, 0 ≤ z ∧ w i * (D : Rat) = (z : Rat) := fun i => by
    obtain ⟨k, hk⟩ := prodN_dvd n (fun i => (w i).den) i
    refine ⟨(w i).num * k, ?_, ?_⟩
    · have h1 : w i * (D : Rat) = ((w i).num * k : Int) := by
        show w i * ((prodN n (fun i => (w i).den) : Nat) : Rat) = _
        rw [hk, Rat.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast, ← mul_den]; grind
      have h2 : 0 ≤ w i * (D : Rat) :=
        Rat.mul_nonneg (hw i) (Rat.natCast_nonneg)
      rw [h1] at h2; exact Rat.intCast_nonneg.mp h2
    · show w i * ((prodN n (fun i => (w i).den) : Nat) : Rat) = _
      rw [hk, Rat.natCast_mul, Rat.intCast_mul, Rat.intCast_natCast, ← mul_den]; grind
  refine ⟨D, fun i => (Classical.choose (hz i)).toNat, hD, fun i => ?_⟩
  have ⟨h0, h1⟩ := Classical.choose_spec (hz i)
  have e : ((Classical.choose (hz i)).toNat : Int) = Classical.choose (hz i) := by omega
  simp only [toQ]; rw [e]; exact h1.symm

/-! ### The dichotomy -/

/-- Integral intersection numbers make `u · Cᵢ` an integer. -/
theorem app_integral {n : Nat} {G : Mat n} (hZ : Integral G) (u : Fin n → Nat) (i : Fin n) :
    ∃ z : Int, app G (toQ u) i = z := by
  let Z : Fin n → Fin n → Int := fun i j => Classical.choose (hZ i j)
  refine ⟨sumZ n (fun j => Z i j * (u j : Int)), ?_⟩
  rw [← sum_cast]
  exact sum_congr n fun j => by
    rw [Rat.intCast_mul, ← Classical.choose_spec (hZ i j)]; rfl

/-- A pseudo-fibre: a nonzero effective divisor meeting each of its own components
nonnegatively. -/
def IsPseudoFibre {n : Nat} (G : Mat n) (u : Fin n → Nat) : Prop :=
  (∃ i, u i ≠ 0) ∧ ∀ i, u i ≠ 0 → 0 ≤ app G (toQ u) i

/-- Degree `∑ uᵢ`. -/
def deg {n : Nat} (u : Fin n → Nat) : Nat := (sumZ n (fun i => (u i : Int))).toNat

theorem sumZ_nonneg {n : Nat} (u : Fin n → Nat) : 0 ≤ sumZ n (fun i => (u i : Int)) := by
  have := sum_nonneg n (toQ_nonneg u)
  rw [show toQ u = fun i => ((u i : Int) : Rat) from rfl, sum_cast] at this
  exact Rat.intCast_nonneg.mp this

/-- Descent: an effective `u` with `u² ≥ 0` can be lowered to a pseudo-fibre. -/
theorem descend {n : Nat} {G : Mat n} (hZ : Integral G) (hS : Symm G) (hd : ∀ i, G i i = -2) :
    ∀ k (u : Fin n → Nat), deg u = k → (∃ i, u i ≠ 0) → 0 ≤ Q G (toQ u) →
      ∃ u', IsPseudoFibre G u' := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro u hk hnz hQ
  by_cases hp : ∀ i, u i ≠ 0 → 0 ≤ app G (toQ u) i
  · exact ⟨u, hnz, hp⟩
  obtain ⟨a, hua, hneg⟩ : ∃ a, u a ≠ 0 ∧ app G (toQ u) a < 0 :=
    Classical.byContradiction fun h => hp fun i hi =>
      Classical.byContradiction fun hlt => h ⟨i, hi, by grind⟩
  obtain ⟨z, hz⟩ := app_integral hZ u a
  have hz1 : app G (toQ u) a ≤ -1 := by
    rw [hz] at hneg ⊢
    have : z < 0 := Rat.intCast_lt_intCast.mp (by simpa using hneg)
    have : z ≤ -1 := by omega
    have := Rat.intCast_le_intCast.mpr this; simpa using this
  let u' : Fin n → Nat := fun j => if j = a then u j - 1 else u j
  have htoQ : toQ u' = fun j => toQ u j - basis a j := funext fun j => by
    simp only [toQ, basis, u']
    by_cases h : j = a
    · subst h
      have : ((u j - 1 : Nat) : Int) = (u j : Int) - 1 := by omega
      simp only [ite_true, this, Rat.intCast_sub]; rfl
    · simp [h]; grind
  have hQ' : Q G (toQ u') = Q G (toQ u) - 2 * app G (toQ u) a + G a a := by
    rw [htoQ, Q_sub_basis hS]
  -- the new divisor is nonzero
  have hnz' : ∃ i, u' i ≠ 0 := by
    apply Classical.byContradiction; intro hall
    have hz' : ∀ j, u' j = 0 := fun j => Classical.byContradiction fun h => hall ⟨j, h⟩
    have hb : toQ u = basis a := funext fun j => by
      have := hz' j; simp only [u'] at this
      simp only [toQ, basis]
      by_cases h : j = a
      · subst h; simp only [ite_true] at this
        have : (u j : Int) = 1 := by omega
        simp [this]
      · simp only [h, ite_false] at this ⊢; simp [this]
    have h0 : Q G (toQ u') = 0 := by
      rw [show toQ u' = fun _ => 0 from funext fun j => by simp [toQ, hz' j]]
      exact sum_eq_zero n fun i => sum_eq_zero n fun j => by grind
    have happ : app G (toQ u) a = G a a := by rw [hb]; exact sum_mul_basis a (fun j => G a j)
    rw [h0, happ, hd a] at hQ'
    grind
  -- and of smaller degree
  have hdeg : sumZ n (fun i => (u' i : Int)) = sumZ n (fun i => (u i : Int)) - 1 := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_sub, ← sum_cast, ← sum_cast]
    show sum n (toQ u') = sum n (toQ u) - ((1 : Int) : Rat)
    rw [htoQ, sum_sub, show sum n (basis a) = 1 from by
      have := sum_mul_basis a (fun _ => 1); rw [← this]; exact sum_congr n fun j => by grind]
    rfl
  have hlt : deg u' < k := by
    have := sumZ_nonneg u'; have := sumZ_nonneg u
    simp only [deg] at hk ⊢; omega
  exact ih _ hlt u' rfl hnz' (by rw [hQ', hd a]; grind)

/-- A pseudo-fibre has nonnegative self-intersection. -/
theorem pseudoFibre_Q_nonneg {n : Nat} {G : Mat n} {u : Fin n → Nat} (hu : IsPseudoFibre G u) :
    0 ≤ Q G (toQ u) := by
  rw [Q_eq_sum_app]
  exact sum_nonneg n fun i => by
    by_cases h : u i = 0
    · simp [toQ, h]
    · exact Rat.mul_nonneg (toQ_nonneg u i) (hu.2 i h)

/-- **Pseudo-fibre dichotomy.** An integral (−2)-configuration is negative
definite iff it carries no pseudo-fibre. -/
theorem negDef_iff_no_pseudoFibre {n : Nat} {G : Mat n} (hZ : Integral G) (hS : Symm G)
    (hd : ∀ i, G i i = -2) (hO : OffDiagNonneg G) :
    NegDef G ↔ ¬ ∃ u, IsPseudoFibre G u := by
  constructor
  · rintro hG ⟨u, hu⟩
    obtain ⟨i, hi⟩ := hu.1
    have := hG (toQ u) ⟨i, fun h => hi (toQ_eq_zero h)⟩
    have := pseudoFibre_Q_nonneg hu
    grind
  · intro hno v ⟨i, hvi⟩
    apply Classical.byContradiction; intro hlt
    have hQv : 0 ≤ Q G v := by grind
    let w : Vec n := fun i => rabs (v i)
    have hQw : 0 ≤ Q G w := Rat.le_trans hQv (Q_le_Q_rabs hO v)
    obtain ⟨D, u, hD, hu⟩ := clear_denominators w (fun i => rabs_nonneg _)
    have hDq : (0 : Rat) < (D : Rat) := Rat.natCast_pos.mpr hD
    have hQu : 0 ≤ Q G (toQ u) := by
      rw [show toQ u = fun i => (D : Rat) * w i from funext fun i => by rw [hu]; grind, Q_smul]
      exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hDq) (Rat.le_of_lt hDq)) hQw
    have hnz : ∃ i, u i ≠ 0 := ⟨i, fun h => by
      have h1 := hu i; rw [show toQ u i = 0 by simp [toQ, h]] at h1
      have : w i ≠ 0 := rabs_ne_zero hvi
      have : w i * (D : Rat) ≠ 0 := by
        intro h0
        rcases (by grind : w i = 0 ∨ (D : Rat) = 0) with h | h
        · exact this h
        · grind
      exact this h1.symm⟩
    exact hno (descend hZ hS hd _ u rfl hnz hQu)

/-! ### Reduction of the classification -/

/-- **Open (refined).** Every pseudo-fibre on an integral configuration of
(−2)-curves contains an affine Kodaira configuration. No connectivity is assumed. -/
def PseudoFibre.ContainsAffine : Prop :=
  ∀ {n : Nat} (G : Mat n), Integral G → Symm G → (∀ i, G i i = -2) → OffDiagNonneg G →
    ∀ u, IsPseudoFibre G u → SpecZNeg2.ContainsAffine G

/-- The refined lemma implies the classification lemma (connectivity is not even needed). -/
theorem ADE.combinatorial_of_pseudoFibre (h : PseudoFibre.ContainsAffine) : ADE.Combinatorial :=
  fun G hZ hS hd hO _ hna => Classical.byContradiction fun hnd =>
    hna (by
      obtain ⟨u, hu⟩ := Classical.byContradiction fun hno =>
        hnd ((negDef_iff_no_pseudoFibre hZ hS hd hO).mpr hno)
      exact h G hZ hS hd hO u hu)

end SpecZNeg2
