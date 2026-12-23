import SpecZNeg2.Form
/-!
# Sub-configurations

Negative definiteness passes to sub-configurations (`negDef_restrict`), so a
definite configuration contains no sub-configuration dominating an affine diagram
(`no_affine_sub`). This is the "finiteness is forced" direction.
-/
namespace SpecZNeg2

universe u
variable {K : Type u} [Lean.Grind.CommRing K]

/-- Pull a configuration back along `φ : Fin k → Fin n`. -/
def Mat.restrict {n k : Nat} (G : MatOver K n) (φ : Fin k → Fin n) : MatOver K k := fun i j => G (φ i) (φ j)

/-- Push a vector forward along `φ`. -/
def Vec.push {n k : Nat} (φ : Fin k → Fin n) (δ : VecOver K k) : VecOver K n :=
  fun j => sum k (fun i => if φ i = j then δ i else 0)

theorem Q_push {n k : Nat} (G : MatOver K n) (φ : Fin k → Fin n) (δ : VecOver K k) :
    Q G (Vec.push φ δ) = Q (Mat.restrict G φ) δ := by
  unfold Q Vec.push Mat.restrict
  -- expand both pushes and move the `k`-sums outside
  have h : ∀ j l, G j l * sum k (fun i => if φ i = j then δ i else 0)
        * sum k (fun i' => if φ i' = l then δ i' else 0)
      = sum k (fun i => sum k (fun i' =>
          (if j = φ i then (if l = φ i' then G (φ i) (φ i') * δ i * δ i' else 0) else 0))) := by
    intro j l
    rw [show ∀ a b c : K, a * b * c = a * (b * c) from fun a b c => by grind, sum_mul_sum,
      ← sum_mul_left]
    refine sum_congr k fun i => ?_
    rw [← sum_mul_left]
    refine sum_congr k fun i' => ?_
    by_cases h1 : φ i = j <;> by_cases h2 : φ i' = l
    · subst h1; subst h2; simp; grind
    · have : ¬ l = φ i' := fun e => h2 e.symm
      subst h1; simp [h2, this]
    · have : ¬ j = φ i := fun e => h1 e.symm
      simp [h1, this]
    · have : ¬ j = φ i := fun e => h1 e.symm
      simp [h1, this]
  rw [sum_congr n fun j => sum_congr n fun l => h j l]
  rw [sum_congr n fun j => sum_comm n k _, sum_comm n k]
  refine sum_congr k fun i => ?_
  rw [sum_congr n fun j => sum_comm n k _, sum_comm n k]
  refine sum_congr k fun i' => ?_
  have inner : ∀ j : Fin n, sum n (fun l => if j = φ i then
      (if l = φ i' then G (φ i) (φ i') * δ i * δ i' else 0) else 0)
      = if j = φ i then G (φ i) (φ i') * δ i * δ i' else 0 := fun j => by
    by_cases hj : j = φ i
    · simp only [hj, ite_true]; exact sum_ite_eq n (φ i') _
    · simp only [hj, ite_false]; exact sum_eq_zero n fun _ => rfl
  rw [sum_congr n inner]
  exact sum_ite_eq n (φ i) _

theorem push_apply {n k : Nat} {φ : Fin k → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (δ : VecOver K k) (i : Fin k) : Vec.push φ δ (φ i) = δ i := by
  unfold Vec.push
  rw [sum_congr k fun i' => (show (if φ i' = φ i then δ i' else 0) = (if i' = i then δ i else 0) by
    by_cases h : i' = i
    · subst h; simp
    · have : ¬ φ i' = φ i := fun e => h (hφ _ _ e)
      simp [h, this])]
  exact sum_ite_eq k i _

variable [LT K]

/-- Definiteness is inherited by sub-configurations. -/
theorem negDef_restrict {n k : Nat} {G : MatOver K n} (hG : NegDef G) {φ : Fin k → Fin n}
    (hφ : ∀ a b, φ a = φ b → a = b) : NegDef (Mat.restrict G φ) := by
  intro δ ⟨i, hi⟩
  rw [← Q_push]
  exact hG _ ⟨φ i, by rw [push_apply hφ]; exact hi⟩

variable [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- **No affine sub-configuration.** If `G` is negative definite, no injective
`φ` embeds a configuration `H` with a nonnegative isotropic vector below `G`. -/
theorem no_affine_sub {n k : Nat} {G : MatOver K n} (hG : NegDef G) {φ : Fin k → Fin n}
    (hφ : ∀ a b, φ a = φ b → a = b) {H : MatOver K k} (hHG : ∀ i j, H i j ≤ G (φ i) (φ j))
    {δ : VecOver K k} (hδ : ∀ i, 0 ≤ δ i) (hne : NonZero δ) (hQ : Q H δ = 0) : False :=
  not_negDef_of_dominates hHG hδ hne hQ (negDef_restrict hG hφ)

end SpecZNeg2
