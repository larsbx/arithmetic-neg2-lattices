/-!
# Finite sums over `Fin n` (core Lean, no Mathlib)

Minimal summation calculus used by the intersection-form layer, over any commutative
ring `K` in the sense of core's `grind` (`Lean.Grind.CommRing`); the order lemmas
need an ordered field (`Lean.Grind.Field`, `Std.IsLinearOrder`, `Lean.Grind.OrderedRing`).
`Rat` and Mathlib's `ℝ` are instances.
-/
namespace SpecZNeg2

universe u
attribute [local instance] Lean.Grind.Ring.intCast
variable {K : Type u} [Lean.Grind.CommRing K]

/-! Ring normalisations `simp` gets for free on `Rat`; here for any `grind` ring. -/
section Simp
@[simp] theorem ring_mul_zero (a : K) : a * 0 = 0 := by grind
@[simp] theorem ring_zero_mul (a : K) : 0 * a = 0 := by grind
@[simp] theorem ring_add_zero (a : K) : a + 0 = a := by grind
@[simp] theorem ring_zero_add (a : K) : 0 + a = a := by grind
@[simp] theorem ring_mul_one (a : K) : a * 1 = a := by grind
@[simp] theorem ring_one_mul (a : K) : 1 * a = a := by grind
@[simp] theorem ring_sub_zero (a : K) : a - 0 = a := by grind
end Simp

/-- `∑ i : Fin n, f i`, by recursion on `n`. -/
def sum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sum n (fun i => f i.castSucc) + f (Fin.last n)

@[simp] theorem sum_zero (f : Fin 0 → K) : sum 0 f = 0 := rfl
@[simp] theorem sum_succ (n : Nat) (f : Fin (n+1) → K) :
    sum (n+1) f = sum n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sum_add (n : Nat) (f g : Fin n → K) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_succ, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; grind

theorem sum_sub (n : Nat) (f g : Fin n → K) :
    sum n (fun i => f i - g i) = sum n f - sum n g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_succ, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; grind

theorem sum_mul_left (n : Nat) (c : K) (f : Fin n → K) :
    sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_succ, ih (fun i => f i.castSucc)]; grind

theorem sum_mul_right (n : Nat) (c : K) (f : Fin n → K) :
    sum n (fun i => f i * c) = sum n f * c := by
  rw [show (fun i => f i * c) = (fun i => c * f i) from funext fun i => by grind, sum_mul_left]
  grind

/-- `(∑ f)(∑ g) = ∑∑ f g`. -/
theorem sum_mul_sum (n : Nat) (f g : Fin n → K) :
    sum n f * sum n g = sum n (fun i => sum n (fun j => f i * g j)) := by
  rw [← sum_mul_right]
  congr 1; funext i; rw [sum_mul_left]

theorem sum_congr (n : Nat) {f g : Fin n → K} (h : ∀ i, f i = g i) : sum n f = sum n g := by
  have : f = g := funext h
  subst this; rfl

theorem sum_eq_zero (n : Nat) {f : Fin n → K} (h : ∀ i, f i = 0) : sum n f = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_succ, ih (fun i => h i.castSucc), h (Fin.last n)]; grind

/-- Peel off index `0`. -/
theorem sum_succ_zero (n : Nat) (f : Fin (n+1) → K) :
    sum (n+1) f = f 0 + sum n (fun i => f i.succ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ, ih (fun i => f i.castSucc), sum_succ]
    simp only [Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero]
    grind

/-! ### Integer sums, for kernel-checkable certificates -/

def sumZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumZ n (fun i => f i.castSucc) + f (Fin.last n)

theorem sum_cast (n : Nat) (f : Fin n → Int) :
    sum n (fun i => ((f i : Int) : K)) = ((sumZ n f : Int) : K) := by
  induction n with
  | zero => simp [sumZ, Lean.Grind.Ring.intCast_zero]
  | succ n ih => simp only [sum_succ, sumZ, ih, Lean.Grind.Ring.intCast_add]

/-- Fubini for finite double sums. -/
theorem sum_comm (n m : Nat) (f : Fin n → Fin m → K) :
    sum n (fun i => sum m (fun j => f i j)) = sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp [sum_eq_zero]
  | succ n ih =>
    simp only [sum_succ]
    rw [ih (fun i j => f i.castSucc j), ← sum_add]

/-- A sum supported at one index. -/
theorem sum_ite_eq (n : Nat) (a : Fin n) (c : K) :
    sum n (fun j => if j = a then c else 0) = c := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    simp only [sum_succ]
    by_cases ha : a = Fin.last n
    · subst ha
      have : sum n (fun i => if i.castSucc = Fin.last n then c else 0) = 0 :=
        sum_eq_zero n (fun i => by simp [Fin.ext_iff]; omega)
      simp [this]
    · obtain ⟨a', rfl⟩ : ∃ a' : Fin n, a = a'.castSucc :=
        ⟨⟨a.val, by have := a.isLt; simp [Fin.ext_iff] at ha; omega⟩, by simp⟩
      have h1 : (fun i : Fin n => if i.castSucc = a'.castSucc then c else 0)
          = (fun i => if i = a' then c else 0) := by
        funext i; simp [Fin.castSucc_inj]
      rw [h1, ih a']
      have hne : ¬ (Fin.last n = a'.castSucc) := by
        intro h; have := congrArg Fin.val h; have := a'.isLt; simp at *; omega
      simp only [hne, ite_false]; grind

section Order
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem sum_nonneg (n : Nat) {f : Fin n → K} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_succ]
    have := ih (fun i => h i.castSucc); have := h (Fin.last n); grind

theorem sum_le_sum (n : Nat) {f g : Fin n → K} (h : ∀ i, f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_succ]
    have := ih (fun i => h i.castSucc); have := h (Fin.last n); grind

theorem sum_pos_of (n : Nat) {f : Fin n → K} (h : ∀ i, 0 ≤ f i) (a : Fin n) (ha : 0 < f a) :
    0 < sum n f := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    simp only [sum_succ]
    by_cases hl : a = Fin.last n
    · subst hl; have := sum_nonneg n (fun i => h i.castSucc); grind
    · obtain ⟨a', rfl⟩ : ∃ a' : Fin n, a = a'.castSucc :=
        ⟨⟨a.val, by have := a.isLt; simp [Fin.ext_iff] at hl; omega⟩, by simp⟩
      have := ih (fun i => h i.castSucc) a' ha; have := h (Fin.last n); grind

theorem eq_zero_of_sum_eq_zero (n : Nat) {f : Fin n → K} (h : ∀ i, 0 ≤ f i)
    (hs : sum n f = 0) (a : Fin n) : f a = 0 :=
  Classical.byContradiction fun ha => by
    have := sum_pos_of n h a (by have := h a; grind); grind

end Order

end SpecZNeg2
