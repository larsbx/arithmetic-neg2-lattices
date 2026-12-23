import SpecZNeg2.Zariski
/-!
# Multiplicative reduction: Kodaira type `I_N`, all `N ≥ 3`

The fibre over `p` is a cycle of `N` (−2)-curves (dual graph `Ã_{N-1}`), all of
multiplicity `1`. Proved for every `N` at once:
* `cyc_negSemiDef` — Zariski;
* `cyc_not_negDef` — `δ = (1,…,1)` is isotropic;
* `path_negDef` — deleting the identity component leaves `A_{N-1}`, which is
  negative definite (strict Zariski + connectivity).
-/
namespace SpecZNeg2

/-- Adjacency in the `N`-cycle. -/
def cycAdj (N : Nat) (i j : Fin N) : Prop :=
  j.val = i.val + 1 ∨ i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = N) ∨ (j.val = 0 ∧ i.val + 1 = N)

instance (N : Nat) (i j : Fin N) : Decidable (cycAdj N i j) := by unfold cycAdj; infer_instance

universe u

/-- Intersection matrix of the `I_N` fibre, over any `grind` ring. -/
def cycOver (K : Type u) [Lean.Grind.CommRing K] (N : Nat) : MatOver K N :=
  fun i j => if i = j then -2 else if cycAdj N i j then 1 else 0

def onesOver (K : Type u) [Lean.Grind.CommRing K] (N : Nat) : VecOver K N := fun _ => 1

/-- The rational cycle and its null root. -/
abbrev cyc (N : Nat) : Mat N := cycOver Rat N
abbrev ones (N : Nat) : Vec N := onesOver Rat N

theorem ones_pos (N : Nat) (i : Fin N) : 0 < ones N i := by simp [ones, onesOver]; decide

theorem cyc_symm (N : Nat) : Symm (cyc N) := fun i j => by
  unfold cyc cycOver cycAdj
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    simp only [h, h', ite_false]
    by_cases ha : (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = N) ∨ (j.val = 0 ∧ i.val + 1 = N))
    · have hb : (i.val = j.val + 1 ∨ j.val = i.val + 1 ∨ (j.val = 0 ∧ i.val + 1 = N) ∨ (i.val = 0 ∧ j.val + 1 = N)) := by omega
      simp only [ha, hb, ite_true]
    · have hb : ¬ (i.val = j.val + 1 ∨ j.val = i.val + 1 ∨ (j.val = 0 ∧ i.val + 1 = N) ∨ (i.val = 0 ∧ j.val + 1 = N)) := by omega
      simp only [ha, hb, ite_false]

theorem cyc_offDiag (N : Nat) : OffDiagNonneg (cyc N) := fun i j h => by
  unfold cyc cycOver; simp only [h, ite_false]; split <;> decide

/-- Successor and predecessor on the cycle. -/
def nxt {N : Nat} (i : Fin N) : Fin N :=
  ⟨if i.val + 1 = N then 0 else i.val + 1, by have := i.isLt; split <;> omega⟩
def prv {N : Nat} (i : Fin N) : Fin N :=
  ⟨if i.val = 0 then N - 1 else i.val - 1, by have := i.isLt; split <;> omega⟩

section Over
variable {K : Type u} [Lean.Grind.CommRing K]

/-- Row `i` of `cycOver K N` is `-2 eᵢ + e_{nxt i} + e_{prv i}` (distinct for `N ≥ 3`). -/
theorem cycOver_row {N : Nat} (hN : 3 ≤ N) (i j : Fin N) :
    cycOver K N i j * onesOver K N j
      = (if j = i then -2 else 0) + (if j = nxt i then 1 else 0) + (if j = prv i then 1 else 0) := by
  have hi := i.isLt; have hj := j.isLt
  simp only [cycOver, cycAdj, onesOver, nxt, prv, Fin.ext_iff]
  grind

theorem cycOver_kernel {N : Nat} (hN : 3 ≤ N) : IsKernel (cycOver K N) (onesOver K N) := fun i => by
  rw [sum_congr N (cycOver_row hN i), sum_add, sum_add, sum_ite_eq, sum_ite_eq, sum_ite_eq]; grind

/-- `δ = (1,…,1)` is isotropic for the `N`-cycle. -/
theorem cycOver_isotropic {N : Nat} (hN : 3 ≤ N) : Q (cycOver K N) (onesOver K N) = 0 := by
  rw [Q_eq_sum_app, sum_eq_zero N fun i => by
    unfold app; rw [cycOver_kernel hN i]; grind]

end Over

theorem cyc_kernel {N : Nat} (hN : 3 ≤ N) : IsKernel (cyc N) (ones N) := cycOver_kernel hN

theorem cyc_negSemiDef {N : Nat} (hN : 3 ≤ N) : NegSemiDef (cyc N) :=
  zariski (cyc_symm N) (cyc_offDiag N) (ones_pos N) (cyc_kernel hN)

theorem cyc_not_negDef {N : Nat} (hN : 3 ≤ N) : ¬ NegDef (cyc N) :=
  not_negDef_of_isotropic (v := ones N) ⟨⟨0, by omega⟩, by simp [ones, onesOver]⟩
    (by rw [cycOver_isotropic hN]; exact Std.le_refl _)

theorem cyc_reach {N : Nat} (hN : 3 ≤ N) (j : Fin N) : Reach (cyc N) ⟨0, by omega⟩ j := by
  obtain ⟨k, hk⟩ := j
  induction k with
  | zero => exact .base
  | succ k ih =>
    refine .step (i := ⟨k, by omega⟩) (ih (by omega)) ?_
    have hne : ¬ (⟨k, by omega⟩ : Fin N) = ⟨k+1, hk⟩ := by simp [Fin.ext_iff]
    simp only [cyc, cycOver, hne, ite_false, cycAdj]
    simp only [true_or, ite_true]; decide

/-- **`A_n` is negative definite for every `n ≥ 2`**: the `I_{n+1}` fibre minus its
identity component. -/
theorem path_negDef {n : Nat} (hn : 2 ≤ n) : NegDef (cyc (n+1)).drop0 :=
  negDef_drop0 (m := ones (n+1)) (cyc_symm _) (cyc_offDiag _) (ones_pos _)
    (cyc_kernel (by omega)) (cyc_reach (by omega))

end SpecZNeg2
