import SpecZNeg2.Zariski
/-!
# Kernel-checkable certificates

Concrete configurations are given by integer data; all side conditions are
closed `Int` statements discharged by `decide` (kernel evaluation, no
`native_decide`). Soundness lemmas transport them to the `Rat` forms.

Definiteness certificate (integral LDLᵀ):
  `c · A = -Lᵀ diag(d) L`, `c > 0`, `d > 0`, and `K L = e · I` with `e ≠ 0`.
Then `c · vᵀAv = -∑ₖ dₖ (Lv)ₖ²`, and `Lv = 0 ⇒ e v = K L v = 0`.
-/
namespace SpecZNeg2

abbrev IMat (n : Nat) := Fin n → Fin n → Int
abbrev IVec (n : Nat) := Fin n → Int

def IMat.toRat {n : Nat} (A : IMat n) : Mat n := fun i j => (A i j : Rat)
def IVec.toRat {n : Nat} (b : IVec n) : Vec n := fun i => (b i : Rat)

section Cast
universe u
attribute [local instance] Lean.Grind.Ring.intCast
variable (K : Type u) [Lean.Grind.CommRing K]

/-- Integer data in any `grind` ring (`toRat` is the case `K = Rat`). -/
def IMat.toK {n : Nat} (A : IMat n) : MatOver K n := fun i j => ((A i j : Int) : K)
def IVec.toK {n : Nat} (b : IVec n) : VecOver K n := fun i => ((b i : Int) : K)

variable {K}

/-- A kernel vector is isotropic, in any ring. -/
theorem Q_toK_eq_zero_of_kernel {n : Nat} {A : IMat n} {m : IVec n}
    (hK : ∀ i, sumZ n (fun j => A i j * m j) = 0) : Q (A.toK K) (m.toK K) = 0 := by
  have : Q (A.toK K) (m.toK K)
      = sum n (fun a => ((m a : Int) : K) * ((sumZ n (fun b => A a b * m b) : Int) : K)) := by
    unfold Q
    exact sum_congr n fun a => by
      rw [← sum_cast, ← sum_mul_left]
      exact sum_congr n fun b => by simp [IMat.toK, IVec.toK, Lean.Grind.Ring.intCast_mul]; grind
  rw [this, sum_eq_zero n fun a => by rw [hK a]; simp [Lean.Grind.Ring.intCast_zero]]

end Cast

/-- `∑ᵢ∑ⱼ (∑ₖ fₖᵢ gₖ fₖⱼ) vᵢ vⱼ = ∑ₖ gₖ (∑ᵢ fₖᵢ vᵢ)²`. -/
theorem quad_expand {n : Nat} (f : Fin n → Fin n → Rat) (g : Fin n → Rat) (v : Vec n) :
    sum n (fun i => sum n (fun j => sum n (fun k => f k i * g k * f k j) * v i * v j))
      = sum n (fun k => g k * (sum n (fun i => f k i * v i) * sum n (fun j => f k j * v j))) := by
  have lhs : ∀ i j, sum n (fun k => f k i * g k * f k j) * v i * v j
      = sum n (fun k => g k * (f k i * v i * (f k j * v j))) := fun i j => by
    rw [← sum_mul_right, ← sum_mul_right]
    exact sum_congr n fun k => by grind
  rw [sum_congr n fun i => sum_congr n fun j => lhs i j]
  rw [sum_congr n fun i => sum_comm n n (fun j k => g k * (f k i * v i * (f k j * v j)))]
  rw [sum_comm]
  exact sum_congr n fun k => by
    rw [sum_mul_sum, ← sum_mul_left]
    exact sum_congr n fun i => by rw [← sum_mul_left]

structure NegDefCert (n : Nat) (A : IMat n) where
  c : Int
  d : IVec n
  L : IMat n
  K : IMat n
  e : Int
  hc : 0 < c
  hd : ∀ k, 0 < d k
  hfac : ∀ i j, c * A i j = - sumZ n (fun k => L k i * d k * L k j)
  hinv : ∀ i j, sumZ n (fun k => K i k * L k j) = if i = j then e else 0
  he : e ≠ 0

theorem NegDefCert.negDef {n : Nat} {A : IMat n} (C : NegDefCert n A) : NegDef A.toRat := by
  intro v ⟨i, hvi⟩
  let u : Vec n := fun k => sum n (fun j => (C.L k j : Rat) * v j)
  -- c · Q = -∑ dₖ uₖ²
  have hcQ : (C.c : Rat) * Q A.toRat v = - sum n (fun k => (C.d k : Rat) * (u k * u k)) := by
    unfold Q IMat.toRat
    rw [← sum_mul_left]
    have : ∀ a b, (C.c : Rat) * ((A a b : Rat) * v a * v b)
        = - (sum n (fun k => (C.L k a : Rat) * (C.d k : Rat) * (C.L k b : Rat)) * v a * v b) := by
      intro a b
      have h := congrArg (fun z : Int => (z : Rat)) (C.hfac a b)
      simp only [Rat.intCast_mul, Rat.intCast_neg, ← sum_cast] at h
      grind
    have hsum : sum n (fun a => (C.c : Rat) * sum n (fun b => (A a b : Rat) * v a * v b))
        = sum n (fun a => sum n (fun b =>
            - (sum n (fun k => (C.L k a : Rat) * (C.d k : Rat) * (C.L k b : Rat)) * v a * v b))) :=
      sum_congr n fun a => by rw [← sum_mul_left]; exact sum_congr n fun b => this a b
    rw [hsum]
    have neg : ∀ (F : Fin n → Fin n → Rat), sum n (fun a => sum n (fun b => - F a b))
        = - sum n (fun a => sum n (fun b => F a b)) := fun F => by
      have : ∀ a, sum n (fun b => - F a b) = (-1) * sum n (fun b => F a b) := fun a => by
        rw [← sum_mul_left]; exact sum_congr n fun b => by grind
      rw [sum_congr n this, sum_mul_left]; grind
    rw [neg, quad_expand]
  -- `e vᵢ = ∑ₖ Kᵢₖ uₖ`
  have hrec : (C.e : Rat) * v i = sum n (fun k => (C.K i k : Rat) * u k) := by
    have h1 : sum n (fun k => (C.K i k : Rat) * u k)
        = sum n (fun j => sum n (fun k => (C.K i k : Rat) * (C.L k j : Rat)) * v j) := by
      rw [sum_congr n fun k => (sum_mul_left n _ _).symm, sum_comm]
      exact sum_congr n fun j => by rw [← sum_mul_right]; exact sum_congr n fun k => by grind
    have h2 : ∀ j, sum n (fun k => (C.K i k : Rat) * (C.L k j : Rat)) * v j
        = if j = i then (C.e : Rat) * v i else 0 := fun j => by
      have h := congrArg (fun z : Int => (z : Rat)) (C.hinv i j)
      simp only [← sum_cast, Rat.intCast_mul] at h
      rw [h]; by_cases hij : j = i
      · subst hij; simp
      · have : ¬ i = j := fun e => hij e.symm
        simp [this, hij]
    rw [h1, sum_congr n h2, sum_ite_eq]
  -- some `uₖ ≠ 0`
  have : ∃ k, u k ≠ 0 := by
    apply Classical.byContradiction; intro hall
    have hz : sum n (fun k => (C.K i k : Rat) * u k) = 0 :=
      sum_eq_zero n fun k => by
        have : u k = 0 := Classical.byContradiction fun h => hall ⟨k, h⟩
        rw [this]; grind
    have he : (C.e : Rat) ≠ 0 := fun h => C.he (Rat.intCast_inj.mp (by simpa using h))
    rw [← hrec] at hz
    rcases (by grind : (C.e : Rat) = 0 ∨ v i = 0) with h | h
    · exact he h
    · exact hvi h
  obtain ⟨k, hk⟩ := this
  have hpos : 0 < sum n (fun k => (C.d k : Rat) * (u k * u k)) := by
    refine sum_pos_of n (fun k => Rat.mul_nonneg ?_ (sq_nonneg _)) k ?_
    · exact Rat.le_of_lt (Rat.intCast_pos.mpr (C.hd k))
    · have hd : (0 : Rat) < C.d k := Rat.intCast_pos.mpr (C.hd k)
      have hu : 0 < u k * u k := by
        rcases (by grind : u k < 0 ∨ 0 < u k) with h | h
        · have := Rat.mul_pos (a := -u k) (b := -u k) (by grind) (by grind); grind
        · exact Rat.mul_pos h h
      exact Rat.mul_pos hd hu
  have hc : (0 : Rat) < C.c := Rat.intCast_pos.mpr C.hc
  apply Classical.byContradiction; intro hQ
  have : 0 ≤ (C.c : Rat) * Q A.toRat v := Rat.mul_nonneg (Rat.le_of_lt hc) (by grind)
  grind

/-- Zariski's lemma for integer data, every hypothesis decidable. -/
theorem zariski_int {n : Nat} {A : IMat n} {m : IVec n}
    (hS : ∀ i j, A i j = A j i) (hO : ∀ i j, i ≠ j → 0 ≤ A i j) (hm : ∀ i, 0 < m i)
    (hK : ∀ i, sumZ n (fun j => A i j * m j) = 0) : NegSemiDef A.toRat :=
  zariski (m := m.toRat)
    (fun i j => by simp [IMat.toRat, hS i j])
    (fun i j h => Rat.intCast_nonneg.mpr (hO i j h))
    (fun i => Rat.intCast_pos.mpr (hm i))
    (fun i => by
      have := congrArg (fun z : Int => (z : Rat)) (hK i)
      simp only [← sum_cast, Rat.intCast_mul] at this
      simpa [IMat.toRat, IVec.toRat] using this)

/-- A kernel vector is isotropic. -/
theorem Q_eq_zero_of_kernel {n : Nat} {A : IMat n} {m : IVec n}
    (hK : ∀ i, sumZ n (fun j => A i j * m j) = 0) : Q A.toRat m.toRat = 0 :=
  Q_toK_eq_zero_of_kernel (K := Rat) hK

/-- The multiplicity vector is isotropic, so the fibre form is not definite. -/
theorem not_negDef_int {n : Nat} {A : IMat n} {m : IVec n} (i : Fin n) (hi : m i ≠ 0)
    (hK : ∀ i, sumZ n (fun j => A i j * m j) = 0) : ¬ NegDef A.toRat :=
  not_negDef_of_isotropic (v := m.toRat)
    ⟨i, fun h => hi (Rat.intCast_inj.mp (by simpa [IVec.toRat] using h))⟩
    (by rw [Q_eq_zero_of_kernel hK]; decide)

end SpecZNeg2
