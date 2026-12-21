import SpecZNeg2.Kodaira
import SpecZNeg2.Multiplicative
import SpecZNeg2.Restrict
/-!
# Over `Spec ℤ`: what is proved, and what the `𝔽₁`-square must supply

**Proved (unconditional).** For a regular arithmetic surface `X → Spec ℤ`, the
(−2)-configuration in every closed fibre is negative definite
(`ArithSurface.vertical_negDef`). Also, in *any* intersection lattice, a negative
definite (−2)-configuration contains no affine sub-configuration among Ẽ₈, Ẽ₇, Ẽ₆,
D̃₄, Ã₂, Ã₁ or cycles `I_N` (`negDef_avoids_kodaira`, `negDef_avoids_cycle`).

**Hypothetical.** `F1Square` records the *interface* of `Spec ℤ ×_{𝔽₁} Spec ℤ`
this programme needs: a pairing, two rulings `F₁, F₂` (fibres of the two
projections, the analogues of `{pt} × C`, `C × {pt}`), and a Hodge index theorem
on their orthogonal complement. **Nothing here constructs it.** In Weil's proof for
`C × C` over `𝔽_q`, the classes fed to the Hodge index are graphs of powers of
Frobenius; over `Spec ℤ` that is exactly the missing input.
-/
namespace SpecZNeg2

/-- Reduction of a fibre of a regular minimal arithmetic surface at a prime. -/
inductive FibreType where
  | good
  /-- multiplicative, `I_{n+1}`, `n ≥ 2` -/
  | mult (n : Nat) (hn : 2 ≤ n)
  | additive (t : Kodaira)

def FibreType.rank : FibreType → Nat
  | .good => 0
  | .mult n _ => n
  | .additive t => t.rank

/-- The (−2)-configuration: the fibre minus its identity component. -/
def FibreType.config : (t : FibreType) → Mat t.rank
  | .good => fun i => i.elim0
  | .mult n _ => (cyc (n+1)).drop0
  | .additive t => t.config.toRat

theorem FibreType.config_negDef : (t : FibreType) → NegDef t.config
  | .good => fun _ ⟨i, _⟩ => i.elim0
  | .mult _ hn => path_negDef hn
  | .additive t => SpecZNeg2.config_negDef t

/-- Fibre data of an arithmetic surface over `Spec ℤ`. -/
structure ArithSurface where
  fibre : Nat → FibreType
  bad : List Nat
  good_off : ∀ p, p ∉ bad → fibre p = .good

/-- **Local half, proved.** At every prime the vertical (−2)-configuration is
negative definite: positivity forces finiteness fibre by fibre. -/
theorem ArithSurface.vertical_negDef (X : ArithSurface) (p : Nat) : NegDef (X.fibre p).config :=
  (X.fibre p).config_negDef

/-! ### Affine obstructions in an arbitrary intersection lattice -/

/-- A negative definite configuration dominates no Kodaira fibre. -/
theorem negDef_avoids_kodaira {n : Nat} {G : Mat n} (hG : NegDef G) (t : Kodaira)
    {φ : Fin (t.rank + 1) → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, t.fibre.toRat i j ≤ G (φ i) (φ j)) : False :=
  no_affine_sub hG hφ hdom (mult_nonneg t) (mult_nonzero t) (fibre_isotropic t)

/-- A negative definite configuration dominates no cycle of (−2)-curves. -/
theorem negDef_avoids_cycle {n N : Nat} {G : Mat n} (hG : NegDef G) (hN : 3 ≤ N)
    {φ : Fin N → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, cyc N i j ≤ G (φ i) (φ j)) : False := by
  refine no_affine_sub hG hφ hdom (δ := ones N) (fun i => Rat.le_of_lt (ones_pos N i))
    ⟨⟨0, by omega⟩, by simp [ones]⟩ ?_
  have : Q (cyc N) (ones N) = sum N (fun i => 1 * sum N (fun j => cyc N i j * ones N j)) :=
    sum_congr N fun i => by rw [← sum_mul_left]; exact sum_congr N fun j => by simp [ones]
  rw [this, sum_eq_zero N fun i => by rw [cyc_kernel hN i]; grind]

/-! ### The hypothetical `Spec ℤ ×_{𝔽₁} Spec ℤ` -/

/-- Gram matrix of a family of classes. -/
def gram {C : Type} (pair : C → C → Rat) {n : Nat} (e : Fin n → C) : Mat n :=
  fun i j => pair (e i) (e j)

/-- Interface of `Spec ℤ ×_{𝔽₁} Spec ℤ` required by the programme. Hypotheses, not
constructions. -/
structure F1Square where
  Cl : Type
  pair : Cl → Cl → Rat
  /-- the two rulings: fibres of the two projections to `Spec ℤ` -/
  F₁ : Cl
  F₂ : Cl
  /-- numerically independent finite families (left abstract) -/
  Indep : {n : Nat} → (Fin n → Cl) → Prop
  /-- **Hodge index** on the orthogonal complement of the rulings. -/
  hodge : ∀ {n : Nat} (e : Fin n → Cl), (∀ i, pair (e i) F₁ = 0 ∧ pair (e i) F₂ = 0) →
    Indep e → NegDef (gram pair e)

/-- (−2)-classes meeting transversally: the Gram matrix is an intersection matrix. -/
def IsMinusTwoConfig {C : Type} (pair : C → C → Rat) {n : Nat} (e : Fin n → C) : Prop :=
  (∀ i, pair (e i) (e i) = -2) ∧ ∀ i j, i ≠ j → 0 ≤ pair (e i) (e j)

/-- **Conditional theorem.** On a hypothetical `F₁`-square, every independent
(−2)-configuration orthogonal to both rulings is negative definite and therefore
contains no affine Kodaira sub-configuration. -/
theorem F1Square.avoids_kodaira (S : F1Square) {n : Nat} (e : Fin n → S.Cl)
    (horth : ∀ i, S.pair (e i) S.F₁ = 0 ∧ S.pair (e i) S.F₂ = 0) (hind : S.Indep e)
    (t : Kodaira) {φ : Fin (t.rank + 1) → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, t.fibre.toRat i j ≤ S.pair (e (φ i)) (e (φ j))) : False :=
  negDef_avoids_kodaira (S.hodge e horth hind) t hφ hdom

theorem F1Square.avoids_cycle (S : F1Square) {n N : Nat} (e : Fin n → S.Cl)
    (horth : ∀ i, S.pair (e i) S.F₁ = 0 ∧ S.pair (e i) S.F₂ = 0) (hind : S.Indep e)
    (hN : 3 ≤ N) {φ : Fin N → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, cyc N i j ≤ S.pair (e (φ i)) (e (φ j))) : False :=
  negDef_avoids_cycle (S.hodge e horth hind) hN hφ hdom

end SpecZNeg2
