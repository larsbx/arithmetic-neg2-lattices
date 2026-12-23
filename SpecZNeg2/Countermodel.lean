import SpecZNeg2.Realize
/-!
# Why the abstract `F1Square.hodge` cannot imply `WeilHodge`

`F1Square.hodge` only constrains families of classes that are **individually** orthogonal
to both rulings and declared `Indep`. Weil's argument needs the class
`D = xΔ + yΓ − (x + y)F₁ − (x + qy)F₂`, a **combination** of the four named classes.
Nothing in `F1Square` says such a class exists.

**Countermodel 1 (`fourSquare`): no span.** The classes are just the four named ones,
`Cl = Fin 4`, paired by `weilGram 4 1 10`. `Indep` holds of *every* family, which is
the strongest choice. None of the four classes is orthogonal to both rulings
(`no_orth`), so `hodge` concerns only the empty family and holds vacuously. Yet
`WeilHodge 4 1 10` fails: `weilVec 4 5 2 = (−7, −13, 5, 2)` is orthogonal to both
rulings and has `Q = 18 > 0`. Equivalently, `(10 − 4 − 1)² = 25 > 16 = 4·1²·4`.

**Countermodel 2 (`flatSquare`): span, but no independence.** All 4-vectors are
classes, with the bilinear pairing `xᵀGy` of the same matrix. Every law of
`F1Square.Linear` holds except `indep_one`. With `Indep := False`, `hodge` is again
vacuous and `WeilHodge` fails.

**Minimal interface.** So `F1Square.Linear` needs both ingredients: closure under
combinations with a bilinear symmetric pairing (`zero, add, smul, pair_*`), and
`indep_one` (a class of nonzero square is independent). With both,
`Linear.weilHodge` derives the span-level Hodge index, and `weil_realizable` shows
the result is sharp.

**What stays separate.**
- *Geometric realization*: classes `Δ, Γ_λ` on an actual `Spec ℤ ×_{𝔽₁} Spec ℤ`. These
  are not constructed anywhere; the interfaces are hypotheses.
- *Classical RH*: by Weil (1952), RH for ζ is equivalent to positivity of the full
  explicit-formula kernel. That equivalence is cited, not formalised, and nothing here
  bears on it.
-/
namespace SpecZNeg2

/-! ### Exact controls for the trial point `(q, g, N) = (4, 1, 10)`, `(x, y) = (5, 2)` -/

theorem weilVec_5_2 : weilVec (4 : Rat) 5 2 = fun i => match i.val with
    | 0 => -7 | 1 => -13 | 2 => 5 | _ => 2 := by
  funext i; simp only [weilVec]; split <;> grind

theorem weilVec_5_2_orth :
    app (weilGram (4 : Rat) 1 10) (weilVec 4 5 2) 0 = 0 ∧
    app (weilGram (4 : Rat) 1 10) (weilVec 4 5 2) 1 = 0 := weilVec_orth _ _ _ _ _

theorem Q_weilVec_5_2 : Q (weilGram (4 : Rat) 1 10) (weilVec 4 5 2) = 18 := by
  rw [Q_weilVec]; simp only [weilForm]; grind

theorem not_weilHodge_4_1_10 : ¬ WeilHodge (4 : Rat) 1 10 := fun h => by
  have := h _ weilVec_5_2_orth.1 weilVec_5_2_orth.2
  rw [Q_weilVec_5_2] at this; grind

/-- The same verdict through the closed form: `25 > 16`. -/
theorem bound_fails_4_1_10 : ¬ ((10 : Rat) - 4 - 1) * (10 - 4 - 1) ≤ 4 * 1 * 1 * 4 := by grind

/-! ### Countermodel 1: four named classes, no span -/

/-- No named class is orthogonal to both rulings. -/
theorem no_orth (c : Fin 4) :
    ¬ (weilGram (4 : Rat) 1 10 c 0 = 0 ∧ weilGram (4 : Rat) 1 10 c 1 = 0) := by
  match c with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [weilGram]

/-- **Countermodel 1.** -/
def fourSquare : F1Square Rat where
  Cl := Fin 4
  pair := weilGram 4 1 10
  F₁ := 0
  F₂ := 1
  Indep := fun _ => True
  hodge {n} e horth _ := by
    cases n with
    | zero => intro v ⟨i, _⟩; exact i.elim0
    | succ n => exact absurd (horth 0) (no_orth (e 0))

theorem fourSquare_gram :
    gram fourSquare.pair (fun i : Fin 4 => match i.val with
      | 0 => fourSquare.F₁ | 1 => fourSquare.F₂ | 2 => (2 : Fin 4) | _ => (3 : Fin 4)) =
    weilGram 4 1 10 := by
  funext i j; simp only [gram, fourSquare]
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ => rfl

/-- **`F1Square.hodge` does not imply `WeilHodge`.** There is an `F₁`-square over `ℚ`
with classes whose Gram matrix with the rulings is Weil's (for `g = 1 ≥ 0`), on
which the span-level Hodge index fails. -/
theorem hodge_not_imp_weilHodge :
    ¬ ∀ (S : F1Square Rat) (Δ Γ : S.Cl) (q g N : Rat), 0 ≤ g →
      gram S.pair (fun i : Fin 4 => match i.val with
        | 0 => S.F₁ | 1 => S.F₂ | 2 => Δ | _ => Γ) = weilGram q g N →
      WeilHodge q g N :=
  fun h => not_weilHodge_4_1_10 (h fourSquare (2 : Fin 4) (3 : Fin 4) 4 1 10 (by grind) fourSquare_gram)

/-! ### Countermodel 2: span and bilinearity, but no `indep_one` -/

/-- **Countermodel 2.** All 4-vectors, bilinear pairing, nothing independent. -/
def flatSquare : F1Square Rat where
  Cl := VecOver Rat 4
  pair := bil (weilGram 4 1 10)
  F₁ := unit 0
  F₂ := unit 1
  Indep := fun _ => False
  hodge _ _ h := h.elim

/-- Every law of `F1Square.Linear` except `indep_one` holds on `flatSquare`. -/
theorem flatSquare_laws :
    (∀ a b, flatSquare.pair a b = flatSquare.pair b a) ∧
    (∀ c, flatSquare.pair (fun _ => 0) c = 0) ∧
    (∀ a b c, flatSquare.pair (vadd a b) c = flatSquare.pair a c + flatSquare.pair b c) ∧
    (∀ r a c, flatSquare.pair (vsmul r a) c = r * flatSquare.pair a c) ∧
    flatSquare.pair flatSquare.F₁ flatSquare.F₁ = 0 ∧
    flatSquare.pair flatSquare.F₂ flatSquare.F₂ = 0 ∧
    flatSquare.pair flatSquare.F₁ flatSquare.F₂ = 1 :=
  have hG := weilGram_symm (4 : Rat) 1 10
  ⟨bil_symm hG, bil_zero _, bil_add _, bil_smul _,
    bil_basis hG 0 0, bil_basis hG 1 1, bil_basis hG 0 1⟩

theorem unit_named (i : Fin 4) :
    (match i.val with | 0 => (unit 0 : VecOver Rat 4) | 1 => unit 1 | 2 => unit 2 | _ => unit 3)
      = unit i := by
  match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl

theorem flatSquare_gram :
    gram flatSquare.pair (fun i : Fin 4 => match i.val with
      | 0 => flatSquare.F₁ | 1 => flatSquare.F₂ | 2 => (unit 2 : VecOver Rat 4) | _ => unit 3) =
    weilGram 4 1 10 := by
  funext i j; simp only [gram, flatSquare]
  rw [unit_named i, unit_named j]
  exact bil_basis (weilGram_symm 4 1 10) i j

/-- **`indep_one` cannot be dropped from `F1Square.Linear`.** At `g = 1`,
`Δ² = Γ² = 0` and `Δ·Γ = 10`, so `Δ + Γ` has square `20 ≠ 0`. `indep_one` would make
it independent, but here it is not, and `WeilHodge` fails. -/
theorem indep_one_needed :
    flatSquare.pair (vadd (unit 2) (unit 3)) (vadd (unit 2) (unit 3)) = 20 ∧
    ¬ flatSquare.Indep (fun _ : Fin 1 => vadd (unit 2) (unit 3)) ∧
    ¬ WeilHodge (4 : Rat) 1 10 := by
  have hG := weilGram_symm (4 : Rat) 1 10
  refine ⟨?_, fun h => h, not_weilHodge_4_1_10⟩
  show bil _ _ _ = _
  simp only [bil_add, bil_symm hG (unit 2) (vadd _ _), bil_symm hG (unit 3) (vadd _ _),
    bil_basis hG]
  simp [weilGram]; grind

end SpecZNeg2
