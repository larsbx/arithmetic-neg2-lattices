import SpecZNeg2.F1Linear
/-!
# From the weak Hodge index to an `F₁`-square

`WeakF1 K` is a bilinear intersection space (`BilinSpace`) with two rulings
(`F₁² = F₂² = 0`, `F₁·F₂ = 1`) and the **weak** Hodge index
`D ⊥ F₁, F₂ ⇒ D² ≤ 0`. This is what geometric inputs usually supply. In the Arakelov
case, for instance, `ĥ ≥ 0` is not strict.

`F1Square` asks for the **strict** Hodge index (`NegDef`) on independent families. The
bridge is `radical`: a class orthogonal to both rulings with `D² = 0` pairs to zero
with *every* class. So if independence is taken to mean *numerical* independence (no
nontrivial combination pairs to zero with everything), strictness follows.
`WeakF1.toF1Square` and `WeakF1.toLinear` package this once. Every model in the
programme, both the coordinate lattices (`Realize`) and the Arakelov surfaces (Mathlib
side repository), is an instance.
-/
namespace SpecZNeg2

universe u
variable {K : Type u} [Lean.Grind.CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable (K) in
/-- A bilinear intersection space with rulings and the weak Hodge index. -/
structure WeakF1 extends BilinSpace K where
  F₁ : Cl
  F₂ : Cl
  F11 : pair F₁ F₁ = 0
  F22 : pair F₂ F₂ = 0
  F12 : pair F₁ F₂ = 1
  hodge : ∀ D, pair D F₁ = 0 → pair D F₂ = 0 → pair D D ≤ 0

namespace WeakF1
variable (W : WeakF1 K)

/-- **Radical.** A null class orthogonal to both rulings pairs to zero with every class.
For any `C`, write `w` for `C` projected away from the rulings, and set `b = D·w`,
`c = w² ≤ 0`. Then `u = (1 − c)D + b w` is orthogonal to both rulings and
`u² = b²(2 − c) ≤ 0`, so `b = 0`. No division is needed. -/
theorem radical {D : W.Cl} (h1 : W.pair D W.F₁ = 0) (h2 : W.pair D W.F₂ = 0)
    (h0 : W.pair D D = 0) (C : W.Cl) : W.pair D C = 0 := by
  have s := W.pair_symm
  have hF21 : W.pair W.F₂ W.F₁ = 1 := (s _ _).trans W.F12
  let a₁ := W.pair C W.F₁; let a₂ := W.pair C W.F₂
  let w := W.add C (W.add (W.smul (-a₂) W.F₁) (W.smul (-a₁) W.F₂))
  have hw1 : W.pair w W.F₁ = 0 := by
    simp only [w, W.pair_add, W.pair_smul, W.F11, hF21]; grind
  have hw2 : W.pair w W.F₂ = 0 := by
    simp only [w, W.pair_add, W.pair_smul, W.F22, W.F12]; grind
  have hDw : W.pair D w = W.pair D C := by
    rw [s]; simp only [w, W.pair_add, W.pair_smul]
    rw [s W.F₁, s W.F₂, h1, h2, s]; grind
  rw [← hDw]
  obtain ⟨b, hbd⟩ : ∃ b, W.pair D w = b := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, W.pair w w = c := ⟨_, rfl⟩
  have hc : c ≤ 0 := hcd ▸ W.hodge w hw1 hw2
  let u := W.add (W.smul (1 - c) D) (W.smul b w)
  have hu1 : W.pair u W.F₁ = 0 := by simp only [u, W.pair_add, W.pair_smul, h1, hw1]; grind
  have hu2 : W.pair u W.F₂ = 0 := by simp only [u, W.pair_add, W.pair_smul, h2, hw2]; grind
  have hwD : W.pair w D = b := (s w D).trans hbd
  have eD : W.pair u D = b * b := by simp only [u, W.pair_add, W.pair_smul, h0, hwD]; grind
  have eW : W.pair u w = (1 - c) * b + b * c := by
    simp only [u, W.pair_add, W.pair_smul, hbd, hcd]
  have e : W.pair u u = b * b * (2 - c) := by
    have : W.pair u u = (1 - c) * W.pair D u + b * W.pair w u := by
      simp only [u, W.pair_add, W.pair_smul]
    rw [this, s D, s w, eD, eW]; grind
  have hu := W.hodge u hu1 hu2
  have hb := sq_nonneg b
  have : b * b = 0 := by
    rcases Std.le_total (a := b * b) (b := 0) with h | h
    · exact Std.le_antisymm h hb
    · have h2c : 0 < 2 - c := by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
      rcases Std.le_iff_lt_or_eq.mp h with hp | hp
      · have := Lean.Grind.OrderedRing.mul_pos hp h2c; grind
      · exact hp.symm
  exact hbd ▸ eq_zero_of_mul_self_eq_zero this

/-- Numerical independence: no nontrivial combination pairs to zero with every class. -/
def NumIndep {n : Nat} (e : Fin n → W.Cl) : Prop :=
  ∀ v : VecOver K n, NonZero v → ∃ C, W.pair (W.comb n e v) C ≠ 0

/-- **The `F₁`-square of a weak-Hodge space.** -/
def toF1Square : F1Square K where
  Cl := W.Cl
  pair := W.pair
  F₁ := W.F₁
  F₂ := W.F₂
  Indep := W.NumIndep
  hodge {n} e horth hind v hv := by
    rw [W.Q_gram_comb]
    have h1 : W.pair (W.comb n e v) W.F₁ = 0 := by
      rw [W.pair_comb]; exact sum_eq_zero _ fun i => by rw [(horth i).1]; simp
    have h2 : W.pair (W.comb n e v) W.F₂ = 0 := by
      rw [W.pair_comb]; exact sum_eq_zero _ fun i => by rw [(horth i).2]; simp
    rcases Std.le_iff_lt_or_eq.mp (W.hodge _ h1 h2) with h | h
    · exact h
    · obtain ⟨C, hC⟩ := hind v hv
      exact absurd (W.radical h1 h2 h C) hC

/-- **Its linear structure.** -/
def toLinear : W.toF1Square.Linear where
  zero := W.zero
  add := W.add
  smul := W.smul
  pair_symm := W.pair_symm
  pair_zero := W.pair_zero
  pair_add := W.pair_add
  pair_smul := W.pair_smul
  F11 := W.F11
  F22 := W.F22
  F12 := W.F12
  indep_one (D : W.Cl) hD v hv := ⟨D, by
    show W.pair (W.comb 1 (fun _ : Fin 1 => D) v) D ≠ 0
    obtain ⟨i, hi⟩ := hv
    rw [W.pair_comb]; simp only [sum, Fin.last, ring_zero_add]
    exact mul_ne_zero' (by rwa [Subsingleton.elim i 0] at hi) hD⟩

end WeakF1
end SpecZNeg2
