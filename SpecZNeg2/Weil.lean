import SpecZNeg2.SpecZ
/-!
# Weil's step: Hodge index on `⟨F₁, F₂, Δ, Γ⟩` ⇔ the Riemann hypothesis bound

Pure algebra on a 4×4 Gram matrix over any ordered field `K`, with no geometry. Over `𝔽_q`, Weil's proof of RH
for a curve `C` of genus `g` uses the surface `C × C`, which has these classes:
* `F₁`, `F₂`: the two rulings
* `Δ`: the diagonal
* `Γ`: the graph of Frobenius

Their intersection numbers are:
* `F₁·F₂ = F₁·Δ = F₂·Δ = F₂·Γ = 1` and `F₁·Γ = q`
* `Δ² = 2 − 2g` and `Γ² = q(2 − 2g)`
* `Δ·Γ = N`, the number of rational points

`weilHodge_iff` proves that for `g ≥ 0` the Hodge index on this span, i.e.
`Q ≤ 0` on the part orthogonal to both rulings, holds **iff**
`(N − q − 1)² ≤ 4g²q`, i.e. `|N − q − 1| ≤ 2g√q`.

`F1Square.Weil` records the classes `Δ` and `Γ` and this span-level Hodge index, which a
hypothetical `Spec ℤ ×_{𝔽₁} Spec ℤ` would have to supply. They are **hypotheses**.
`F1Square.hodge` does not imply them, because `F1Square` has no linear structure in
which to form `xΔ + yΓ − aF₁ − bF₂`. This is proved in `Countermodel`
(`hodge_not_imp_weilHodge`, at `(q, g, N) = (4, 1, 10)`). With that structure added (`F1Square.Linear`
in `F1Linear`), they follow (`F1Square.Linear.weilHodge`). Nothing here is used by the
unconditional results.
-/
namespace SpecZNeg2

universe u
variable {K : Type u} [Lean.Grind.CommRing K]

/-- Gram matrix of `F₁, F₂, Δ, Γ` (indices `0, 1, 2, 3`). -/
def weilGram (q g N : K) : MatOver K 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 1, 3 | 3, 1 => 1
  | 0, 3 | 3, 0 => q
  | 2, 2 => 2 - 2 * g
  | 2, 3 | 3, 2 => N
  | 3, 3 => q * (2 - 2 * g)
  | _, _ => 0

/-- The form on the complement, in the coordinates `D = xΔ + yΓ` (projected). -/
def weilForm (q g N x y : K) : K :=
  -2 * g * x * x + 2 * (N - q - 1) * x * y - 2 * g * q * y * y

/-- `xΔ + yΓ − (x + y)F₁ − (x + qy)F₂`, the projection of `xΔ + yΓ`. -/
def weilVec (q x y : K) : VecOver K 4 := fun i =>
  match i.val with
  | 0 => -(x + y)
  | 1 => -(x + q * y)
  | 2 => x
  | _ => y

theorem weilVec_orth (q g N x y : K) :
    app (weilGram q g N) (weilVec q x y) 0 = 0 ∧ app (weilGram q g N) (weilVec q x y) 1 = 0 := by
  simp [app, sum, weilGram, weilVec]; grind

theorem Q_weilVec (q g N x y : K) :
    Q (weilGram q g N) (weilVec q x y) = weilForm q g N x y := by
  simp [Q, sum, weilGram, weilVec, weilForm]; grind

/-- Every vector orthogonal to both rulings is a projected `xΔ + yΓ`. -/
theorem eq_weilVec {q g N : K} {v : VecOver K 4} (h0 : app (weilGram q g N) v 0 = 0)
    (h1 : app (weilGram q g N) v 1 = 0) : v = weilVec q (v 2) (v 3) := by
  simp [app, sum, weilGram] at h0 h1
  funext i; match i with
  | ⟨0, _⟩ => simp [weilVec]; grind
  | ⟨1, _⟩ => simp [weilVec]; grind
  | ⟨2, _⟩ => simp [weilVec]
  | ⟨3, _⟩ => simp [weilVec]

variable [LE K]

/-- **Hodge index on the span**: `Q ≤ 0` on vectors orthogonal to both rulings. -/
def WeilHodge (q g N : K) : Prop :=
  ∀ v : VecOver K 4, app (weilGram q g N) v 0 = 0 → app (weilGram q g N) v 1 = 0 →
    Q (weilGram q g N) v ≤ 0

theorem weilHodge_iff_form (q g N : K) :
    WeilHodge q g N ↔ ∀ x y, weilForm q g N x y ≤ 0 := by
  constructor
  · intro h x y
    have ⟨h0, h1⟩ := weilVec_orth q g N x y
    exact Q_weilVec q g N x y ▸ h _ h0 h1
  · intro h v h0 h1
    rw [eq_weilVec h0 h1, Q_weilVec]; exact h _ _

variable [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

private theorem nonpos_of_mul {g t : K} (hg : 0 < g) (h : g * t ≤ 0) : t ≤ 0 :=
  Classical.byContradiction fun ht => by
    have := Lean.Grind.OrderedRing.mul_pos hg (by grind : (0:K) < t); grind

/-- **Weil's step.** For `g ≥ 0`, Hodge index on `⟨F₁, F₂, Δ, Γ⟩` ⇔ `(N − q − 1)² ≤ 4g²q`. -/
theorem weilHodge_iff {q g N : K} (hg : 0 ≤ g) :
    WeilHodge q g N ↔ (N - q - 1) * (N - q - 1) ≤ 4 * g * g * q := by
  rw [weilHodge_iff_form]
  rcases (by grind : g = 0 ∨ 0 < g) with rfl | hg
  · constructor
    · intro h; have := h (N - q - 1) 1; simp [weilForm] at this; grind
    · intro hB x y
      have hB0 : N - q - 1 = 0 := by
        have := sq_nonneg (N - q - 1)
        have : (N - q - 1) * (N - q - 1) = 0 := by grind
        exact eq_zero_of_mul_self_eq_zero this
      simp [weilForm, hB0] <;> grind
  · constructor
    · intro h
      have := h (N - q - 1) (2 * g)
      have : g * ((N - q - 1) * (N - q - 1) - 4 * g * g * q) ≤ 0 := by
        simp [weilForm] at this; grind
      have := nonpos_of_mul hg this; grind
    · intro hB x y
      have h1 := sq_nonneg (2 * g * x - (N - q - 1) * y)
      have h2 := Lean.Grind.OrderedRing.mul_nonneg (a := 4 * g * g * q - (N - q - 1) * (N - q - 1)) (b := y * y)
        (by grind) (sq_nonneg y)
      have : g * weilForm q g N x y ≤ 0 := by simp [weilForm] at *; grind
      exact nonpos_of_mul hg this

/-- The bound is attained: an elliptic curve over `𝔽₄` with `9` points. -/
theorem weilHodge_boundary : WeilHodge (K := K) 4 1 9 :=
  (weilHodge_iff (by grind)).mpr (by grind)

/-- Data a hypothetical `Spec ℤ ×_{𝔽₁} Spec ℤ` would have to supply for Weil's argument:
a diagonal, a Frobenius graph, their intersection numbers, and the Hodge index on
their span with the rulings. **Hypotheses, not constructions.** -/
structure F1Square.Weil (S : F1Square K) where
  Δ : S.Cl
  Γ : S.Cl
  q : K
  g : K
  N : K
  g_nonneg : 0 ≤ g
  hgram : gram S.pair (fun i : Fin 4 => match i.val with
    | 0 => S.F₁ | 1 => S.F₂ | 2 => Δ | _ => Γ) = weilGram q g N
  hodge : WeilHodge q g N

/-- **Conditional theorem.** Weil data on an `F₁`-square give the RH-type bound. -/
theorem F1Square.Weil.bound {S : F1Square K} (W : S.Weil) :
    (W.N - W.q - 1) * (W.N - W.q - 1) ≤ 4 * W.g * W.g * W.q :=
  (weilHodge_iff W.g_nonneg).mp W.hodge

end SpecZNeg2
