import SpecZNeg2.SpecZ
/-!
# Bilinear intersection spaces

`BilinSpace K` is the minimal linear structure behind every `F₁`-square here: a
carrier with `zero`, `add` and `K`-scaling, and a symmetric pairing that is linear in
each argument. No vector-space axioms are imposed on the carrier itself. Only the
pairing has to see the linear structure, which is all that intersection numbers need.

`comb` forms `∑ vᵢ eᵢ`. `pair_comb` and `Q_gram_comb` say that pairing and the
quadratic form of a Gram matrix see combinations bilinearly. `F1Square.Linear`
(`F1Linear`) and `WeakF1` (`WeakHodge`) both build on this.
-/
namespace SpecZNeg2

universe u
variable (K : Type u) [Lean.Grind.CommRing K]

/-- A carrier with linear operations and a symmetric bilinear pairing. -/
structure BilinSpace where
  Cl : Type
  zero : Cl
  add : Cl → Cl → Cl
  smul : K → Cl → Cl
  pair : Cl → Cl → K
  pair_symm : ∀ a b, pair a b = pair b a
  pair_zero : ∀ c, pair zero c = 0
  pair_add : ∀ a b c, pair (add a b) c = pair a c + pair b c
  pair_smul : ∀ r a c, pair (smul r a) c = r * pair a c

namespace BilinSpace
variable {K} (B : BilinSpace K)

theorem pair_add_right (a b c : B.Cl) : B.pair c (B.add a b) = B.pair c a + B.pair c b := by
  rw [B.pair_symm, B.pair_add, B.pair_symm a, B.pair_symm b]

theorem pair_smul_right (r : K) (a c : B.Cl) : B.pair c (B.smul r a) = r * B.pair c a := by
  rw [B.pair_symm, B.pair_smul, B.pair_symm]

/-- `∑ vᵢ eᵢ`. -/
def comb : (n : Nat) → (Fin n → B.Cl) → VecOver K n → B.Cl
  | 0, _, _ => B.zero
  | n+1, e, v => B.add (comb n (fun i => e i.castSucc) (fun i => v i.castSucc))
      (B.smul (v (Fin.last n)) (e (Fin.last n)))

theorem pair_comb (n : Nat) (e : Fin n → B.Cl) (v : VecOver K n) (c : B.Cl) :
    B.pair (B.comb n e v) c = sum n (fun i => v i * B.pair (e i) c) := by
  induction n with
  | zero => simp [comb, B.pair_zero]
  | succ n ih => simp only [comb, B.pair_add, B.pair_smul, ih, sum_succ]

/-- `(G v)ᵢ = eᵢ · ∑ vⱼ eⱼ` for the Gram matrix `G` of `e`. -/
theorem app_gram (n : Nat) (e : Fin n → B.Cl) (v : VecOver K n) (i : Fin n) :
    app (gram B.pair e) v i = B.pair (B.comb n e v) (e i) := by
  rw [B.pair_comb]; unfold app gram
  exact sum_congr _ fun j => by rw [B.pair_symm]; grind

/-- The Gram form at `v` is the square of `∑ vᵢ eᵢ`. -/
theorem Q_gram_comb (n : Nat) (e : Fin n → B.Cl) (v : VecOver K n) :
    Q (gram B.pair e) v = B.pair (B.comb n e v) (B.comb n e v) := by
  rw [Q_eq_sum_app, B.pair_comb]
  exact sum_congr _ fun i => by rw [B.app_gram, B.pair_symm]

end BilinSpace
end SpecZNeg2
