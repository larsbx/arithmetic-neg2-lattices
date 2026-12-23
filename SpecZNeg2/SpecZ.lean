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

/-! ### Affine obstructions in an arbitrary intersection lattice

Over any ordered field `K` (core's `grind` classes; `Rat` and Mathlib's `ℝ` are
instances), since Arakelov-type pairings take real values. -/

section Over
universe u
variable {K : Type u} [Lean.Grind.CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- A negative definite configuration dominates no Kodaira fibre. -/
theorem negDef_avoids_kodaira {n : Nat} {G : MatOver K n} (hG : NegDef G) (t : Kodaira)
    {φ : Fin (t.rank + 1) → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, t.fibre.toK K i j ≤ G (φ i) (φ j)) : False :=
  no_affine_sub hG hφ hdom (mult_nonneg_over t) (mult_nonzero_over t) (fibre_isotropic_over t)

/-- A negative definite configuration dominates no cycle of (−2)-curves. -/
theorem negDef_avoids_cycle {n N : Nat} {G : MatOver K n} (hG : NegDef G) (hN : 3 ≤ N)
    {φ : Fin N → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, cycOver K N i j ≤ G (φ i) (φ j)) : False := by
  have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
  exact no_affine_sub hG hφ hdom (δ := onesOver K N)
    (fun _ => by simp only [onesOver]; exact Std.le_of_lt h01)
    ⟨⟨0, by omega⟩, fun h => by simp only [onesOver] at h; grind⟩ (cycOver_isotropic hN)

/-! ### The hypothetical `Spec ℤ ×_{𝔽₁} Spec ℤ` -/

/-- Gram matrix of a family of classes. -/
def gram {C : Type} (pair : C → C → K) {n : Nat} (e : Fin n → C) : MatOver K n :=
  fun i j => pair (e i) (e j)

variable (K) in
/-- Interface of `Spec ℤ ×_{𝔽₁} Spec ℤ` required by the programme, with pairing values in
an ordered field `K`. Hypotheses, not constructions. -/
structure F1Square where
  Cl : Type
  pair : Cl → Cl → K
  /-- the two rulings: fibres of the two projections to `Spec ℤ` -/
  F₁ : Cl
  F₂ : Cl
  /-- numerically independent finite families (left abstract) -/
  Indep : {n : Nat} → (Fin n → Cl) → Prop
  /-- **Hodge index** on the orthogonal complement of the rulings. -/
  hodge : ∀ {n : Nat} (e : Fin n → Cl), (∀ i, pair (e i) F₁ = 0 ∧ pair (e i) F₂ = 0) →
    Indep e → NegDef (gram pair e)

/-- (−2)-classes meeting transversally: the Gram matrix is an intersection matrix. -/
def IsMinusTwoConfig {C : Type} (pair : C → C → K) {n : Nat} (e : Fin n → C) : Prop :=
  (∀ i, pair (e i) (e i) = -2) ∧ ∀ i j, i ≠ j → 0 ≤ pair (e i) (e j)

/-- **Conditional theorem.** On a hypothetical `F₁`-square, every independent
(−2)-configuration orthogonal to both rulings is negative definite and therefore
contains no affine Kodaira sub-configuration. -/
theorem F1Square.avoids_kodaira (S : F1Square K) {n : Nat} (e : Fin n → S.Cl)
    (horth : ∀ i, S.pair (e i) S.F₁ = 0 ∧ S.pair (e i) S.F₂ = 0) (hind : S.Indep e)
    (t : Kodaira) {φ : Fin (t.rank + 1) → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, t.fibre.toK K i j ≤ S.pair (e (φ i)) (e (φ j))) : False :=
  negDef_avoids_kodaira (S.hodge e horth hind) t hφ hdom

theorem F1Square.avoids_cycle (S : F1Square K) {n N : Nat} (e : Fin n → S.Cl)
    (horth : ∀ i, S.pair (e i) S.F₁ = 0 ∧ S.pair (e i) S.F₂ = 0) (hind : S.Indep e)
    (hN : 3 ≤ N) {φ : Fin N → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, cycOver K N i j ≤ S.pair (e (φ i)) (e (φ j))) : False :=
  negDef_avoids_cycle (S.hodge e horth hind) hN hφ hdom

end Over

end SpecZNeg2
