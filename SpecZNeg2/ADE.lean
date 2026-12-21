import SpecZNeg2.Kodaira
import SpecZNeg2.Multiplicative
import SpecZNeg2.Dtilde
import SpecZNeg2.Restrict
/-!
# The ADE dichotomy at the lattice level

* `ADE.negDef`: every finite simply-laced Dynkin configuration `Aₙ (n ≥ 1)`,
  `Dₙ (n ≥ 4)`, `E₆, E₇, E₈` of (−2)-curves is negative definite.
* `Affine.isotropic`: every affine one `Ãₙ (n ≥ 1)`, `D̃ₙ (n ≥ 4)`, `Ẽ₆, Ẽ₇, Ẽ₈`
  carries a nonnegative, nonzero isotropic null root `δ`.
* `negDef_avoids_affine`: a negative definite configuration of (−2)-curves
  dominates **no** affine diagram on any subset of its components.

Each finite type arises as an affine fibre minus one component. That is exactly
how they appear over `Spec ℤ`, as Kodaira–Néron fibres minus the identity component.

The classification of (−2)-graphs is then closed by one purely combinatorial
lemma, not yet formalised: a connected simple graph containing no affine
subgraph is ADE (`ADE.Combinatorial`, stated below).
-/
namespace SpecZNeg2

inductive ADE where
  | A (n : Nat) (hn : 1 ≤ n)
  | D (n : Nat) (hn : 4 ≤ n)
  | E6 | E7 | E8

def ADE.rank : ADE → Nat
  | .A n _ => n
  | .D n _ => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8

/-- Intersection matrix of the configuration of type `t`, realised as an affine
fibre minus its identity component. -/
def ADE.config : (t : ADE) → Mat t.rank
  | .A 0 h => absurd h (by decide)
  | .A 1 _ => Kodaira.III.config.toRat
  | .A (n+2) _ => (cyc (n+3)).drop0
  | .D 0 h | .D 1 h | .D 2 h | .D 3 h => absurd h (by decide)
  | .D 4 _ => Kodaira.I0star.config.toRat
  | .D (n+5) _ => (dtilde (n+1)).drop0
  | .E6 => Kodaira.IVstar.config.toRat
  | .E7 => Kodaira.IIIstar.config.toRat
  | .E8 => Kodaira.IIstar.config.toRat

/-- **Every ADE configuration of (−2)-curves is negative definite.** -/
theorem ADE.negDef : (t : ADE) → NegDef t.config
  | .A 0 h => absurd h (by decide)
  | .A 1 _ => config_negDef .III
  | .A (n+2) _ => path_negDef (n := n+2) (by omega)
  | .D 0 h | .D 1 h | .D 2 h | .D 3 h => absurd h (by decide)
  | .D 4 _ => config_negDef .I0star
  | .D (n+5) _ => D_negDef (n := n+1) (by omega)
  | .E6 => config_negDef .IVstar
  | .E7 => config_negDef .IIIstar
  | .E8 => config_negDef .IIstar

/-! ### Affine diagrams -/

inductive Affine where
  | A (n : Nat) (hn : 1 ≤ n)
  | D (n : Nat) (hn : 4 ≤ n)
  | E6 | E7 | E8

/-- Number of vertices: one more than the rank. -/
def Affine.size : Affine → Nat
  | .A n _ => n + 1
  | .D n _ => n + 1
  | .E6 => 7
  | .E7 => 8
  | .E8 => 9

def Affine.mat : (t : Affine) → Mat t.size
  | .A 0 h => absurd h (by decide)
  | .A 1 _ => Kodaira.III.fibre.toRat
  | .A (n+2) _ => cyc (n+3)
  | .D 0 h | .D 1 h | .D 2 h | .D 3 h => absurd h (by decide)
  | .D 4 _ => Kodaira.I0star.fibre.toRat
  | .D (n+5) _ => dtilde (n+1)
  | .E6 => Kodaira.IVstar.fibre.toRat
  | .E7 => Kodaira.IIIstar.fibre.toRat
  | .E8 => Kodaira.IIstar.fibre.toRat

/-- The null root `δ` (fibre multiplicities). -/
def Affine.null : (t : Affine) → Vec t.size
  | .A 0 h => absurd h (by decide)
  | .A 1 _ => Kodaira.III.mult.toRat
  | .A (n+2) _ => ones (n+3)
  | .D 0 h | .D 1 h | .D 2 h | .D 3 h => absurd h (by decide)
  | .D 4 _ => Kodaira.I0star.mult.toRat
  | .D (n+5) _ => dMult (n+1)
  | .E6 => Kodaira.IVstar.mult.toRat
  | .E7 => Kodaira.IIIstar.mult.toRat
  | .E8 => Kodaira.IIstar.mult.toRat

theorem cyc_isotropic {N : Nat} (hN : 3 ≤ N) : Q (cyc N) (ones N) = 0 := by
  have : Q (cyc N) (ones N) = sum N (fun i => 1 * sum N (fun j => cyc N i j * ones N j)) :=
    sum_congr N fun i => by rw [← sum_mul_left]; exact sum_congr N fun j => by simp [ones]
  rw [this, sum_eq_zero N fun i => by rw [cyc_kernel hN i]; grind]

theorem Affine.null_nonneg : (t : Affine) → ∀ i, 0 ≤ t.null i
  | .A 0 h => absurd h (by decide)
  | .A 1 _ => mult_nonneg .III
  | .A (n+2) _ => fun i => Rat.le_of_lt (ones_pos _ i)
  | .D 0 h | .D 1 h | .D 2 h | .D 3 h => absurd h (by decide)
  | .D 4 _ => mult_nonneg .I0star
  | .D (n+5) _ => fun i => Rat.le_of_lt (dMult_pos _ i)
  | .E6 => mult_nonneg .IVstar
  | .E7 => mult_nonneg .IIIstar
  | .E8 => mult_nonneg .IIstar

theorem Affine.null_nonzero : (t : Affine) → NonZero t.null
  | .A 0 h => absurd h (by decide)
  | .A 1 _ => mult_nonzero .III
  | .A (n+2) _ => ⟨⟨0, by show 0 < n + 3; omega⟩, by
      show ones (n+3) ⟨0, by omega⟩ ≠ 0; simp [ones]⟩
  | .D 0 h | .D 1 h | .D 2 h | .D 3 h => absurd h (by decide)
  | .D 4 _ => mult_nonzero .I0star
  | .D (n+5) _ => ⟨⟨0, by show 0 < n + 6; omega⟩, fun h => by
      have h' : dMult (n+1) ⟨0, by omega⟩ = 0 := h
      have := dMult_pos (n+1) ⟨0, by omega⟩; rw [h'] at this; exact absurd this (by decide)⟩
  | .E6 => mult_nonzero .IVstar
  | .E7 => mult_nonzero .IIIstar
  | .E8 => mult_nonzero .IIstar

/-- **Every affine configuration is isotropic on its null root.** -/
theorem Affine.isotropic : (t : Affine) → Q t.mat t.null = 0
  | .A 0 h => absurd h (by decide)
  | .A 1 _ => fibre_isotropic .III
  | .A (n+2) _ => cyc_isotropic (N := n+3) (by omega)
  | .D 0 h | .D 1 h | .D 2 h | .D 3 h => absurd h (by decide)
  | .D 4 _ => fibre_isotropic .I0star
  | .D (n+5) _ => dtilde_isotropic (n := n+1) (by omega)
  | .E6 => fibre_isotropic .IVstar
  | .E7 => fibre_isotropic .IIIstar
  | .E8 => fibre_isotropic .IIstar

theorem Affine.not_negDef (t : Affine) : ¬ NegDef t.mat :=
  not_negDef_of_isotropic t.null_nonzero (by rw [t.isotropic]; decide)

/-- **Complete affine obstruction.** A negative definite configuration of
(−2)-curves contains, on no subset of its components, a configuration dominating
any affine simply-laced diagram. -/
theorem negDef_avoids_affine {n : Nat} {G : Mat n} (hG : NegDef G) (t : Affine)
    {φ : Fin t.size → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdom : ∀ i j, t.mat i j ≤ G (φ i) (φ j)) : False :=
  no_affine_sub hG hφ hdom t.null_nonneg t.null_nonzero t.isotropic

/-! ### The remaining combinatorial step (stated, not proved) -/

/-- Subgraph embedding of an affine diagram into a (−2)-graph. -/
def ContainsAffine {n : Nat} (G : Mat n) : Prop :=
  ∃ (t : Affine) (φ : Fin t.size → Fin n), (∀ a b, φ a = φ b → a = b) ∧
    ∀ i j, t.mat i j ≤ G (φ i) (φ j)

/-- Integral intersection numbers. -/
def Integral {n : Nat} (G : Mat n) : Prop := ∀ i j, ∃ z : Int, G i j = z

/-- **Open (pure graph theory).** Every connected, *integral* (−2)-configuration
with no affine sub-configuration is negative definite. Together with `ADE.negDef`
and `negDef_avoids_affine` this gives the classification of negative definite
(−2)-configurations.

Integrality is necessary: the path on three vertices with both edge weights
`19/10` dominates no affine diagram (no weight reaches `2`, there is no cycle, and
there is no branch vertex), yet `v = (2,3,2)` gives `vᵀGv = 58/5 > 0`
(`rational_path_not_negDef`). -/
def ADE.Combinatorial : Prop :=
  ∀ {n : Nat} (G : Mat n), Integral G → Symm G → (∀ i, G i i = -2) → OffDiagNonneg G →
    (∀ i j, Reach G i j) → ¬ ContainsAffine G → NegDef G

/-- The rational counterexample: integrality cannot be dropped. -/
theorem rational_path_not_negDef :
    ¬ NegDef (fun i j : Fin 3 =>
      if i = j then (-2 : Rat) else if i.val + j.val = 1 ∨ i.val + j.val = 3 then 19/10 else 0) := by
  refine not_negDef_of_isotropic (v := fun i => if i.val = 1 then 3 else 2) ⟨0, by simp⟩ ?_
  simp [Q, sum, Fin.last, Fin.castSucc]
  grind

/-- Under the combinatorial lemma: for a connected (−2)-configuration,
negative definite ⇔ no affine sub-configuration. -/
theorem negDef_iff_no_affine (hC : ADE.Combinatorial) {n : Nat} {G : Mat n}
    (hZ : Integral G) (hS : Symm G) (hd : ∀ i, G i i = -2) (hO : OffDiagNonneg G) (hconn : ∀ i j, Reach G i j) :
    NegDef G ↔ ¬ ContainsAffine G :=
  ⟨fun hG ⟨t, _, hφ, hdom⟩ => negDef_avoids_affine hG t hφ hdom,
   hC G hZ hS hd hO hconn⟩

end SpecZNeg2
