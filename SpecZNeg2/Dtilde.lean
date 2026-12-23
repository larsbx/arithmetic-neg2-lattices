import SpecZNeg2.Graph
/-!
# Additive reduction `I_n*`, all `n ≥ 1`: the family `D̃_{n+4}`

Components on `Fin (n+5)`: `0 = a₀` (identity component), `1 = b₀`, the chain
`c₀ … cₙ` at `2 … n+2`, and `n+3 = a₁`, `n+4 = b₁`. Leaves `a₀, b₀` hang off `c₀`,
and leaves `a₁, b₁` hang off `cₙ`. The multiplicities are `1` on leaves and `2` on the chain.

Proved for every `n ≥ 1`:
* `dtilde_negSemiDef`: Zariski;
* `dtilde_not_negDef`: `δ` is isotropic, so the fibre sits on the λ = 2 boundary;
* `D_negDef`: deleting `a₀` leaves `D_{n+4}`, which is negative definite.
-/
namespace SpecZNeg2

/-- Directed edge relation on component indices. -/
def dEdge (n x y : Nat) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (2 ≤ x ∧ y = x + 1 ∧ y ≤ n + 2)
    ∨ (x = n + 2 ∧ y = n + 3) ∨ (x = n + 2 ∧ y = n + 4)

def dAdj (n : Nat) (i j : Fin (n+5)) : Prop := dEdge n i.val j.val ∨ dEdge n j.val i.val

instance (n : Nat) : DecidableRel (dAdj n) := fun i j => by unfold dAdj dEdge; infer_instance

/-- The `I_n*` fibre. -/
def dtilde (n : Nat) : Mat (n+5) := graphMat (dAdj n)

/-- Fibre multiplicities: `2` on the chain, `1` on the four leaves. -/
def dMult (n : Nat) : Vec (n+5) := fun i => if 2 ≤ i.val ∧ i.val ≤ n + 2 then 2 else 1

theorem dMult_pos (n : Nat) (i : Fin (n+5)) : 0 < dMult n i := by
  unfold dMult; split <;> decide

theorem dAdj_symm (n : Nat) : ∀ i j, dAdj n i j → dAdj n j i := fun _ _ h => h.symm

theorem dAdj_irrefl (n : Nat) : ∀ i, ¬ dAdj n i i := fun i h => by
  unfold dAdj dEdge at h; omega

set_option linter.unusedSimpArgs false

/-- Neighbour-list membership, decided on values. -/
macro "dnbr" : tactic => `(tactic| (intro j; obtain ⟨w, hw⟩ := j; unfold dAdj dEdge; dsimp only; simp only [List.mem_cons, List.not_mem_nil, Fin.mk.injEq, or_false, true_and, and_true]; constructor <;> intro h <;> omega))
/-- Duplicate-freeness of an explicit list, decided on values. -/
macro "dnodup" : tactic => `(tactic| ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Fin.mk.injEq, or_false, List.nodup_nil, and_true, true_and, not_or, not_false_eq_true]) <;> omega))
macro "dedge" : tactic => `(tactic| (unfold dAdj dEdge; dsimp only; omega))
macro "dne" : tactic => `(tactic| ((simp only [ne_eq, Fin.mk.injEq]) <;> omega))

/-- Neighbour sum from an explicit neighbour list. -/
theorem dNbr {n : Nat} {i : Fin (n+5)} (L : List (Fin (n+5))) (hnd : L.Nodup)
    (hL : ∀ j, dAdj n i j ↔ j ∈ L) :
    sum (n+5) (fun j => if dAdj n i j then dMult n j else 0)
      = (L.map (dMult n)).foldr (· + ·) 0 := by
  rw [← sum_mem_list (dMult n) L hnd]
  exact sum_congr _ fun j => by
    by_cases h : dAdj n i j
    · simp [h, (hL j).mp h]
    · have : j ∉ L := fun hm => h ((hL j).mpr hm)
      simp [h, this]

theorem dtilde_kernel {n : Nat} (hn : 1 ≤ n) : IsKernel (dtilde n) (dMult n) := by
  refine graphMat_kernel (dAdj_irrefl n) fun i => ?_
  obtain ⟨v, hv⟩ := i
  by_cases h0 : v = 0
  · subst h0
    rw [dNbr [⟨2, by omega⟩] (by dnodup) (by dnbr)]
    simp [dMult] <;> grind
  by_cases h1 : v = 1
  · subst h1
    rw [dNbr [⟨2, by omega⟩] (by dnodup) (by dnbr)]
    simp [dMult] <;> grind
  by_cases h2 : v = 2
  · subst h2
    rw [dNbr [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩] (by dnodup) (by dnbr)]
    simp [dMult]; grind
  by_cases hc : v ≤ n + 1
  · obtain ⟨k, rfl⟩ : ∃ k, v = k + 3 := ⟨v - 3, by omega⟩
    rw [dNbr [⟨k + 2, by omega⟩, ⟨k + 4, by omega⟩] (by dnodup) (by dnbr)]
    simp [dMult]; grind
  by_cases he : v = n + 2
  · subst he
    rw [dNbr [⟨n + 1, by omega⟩, ⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩] (by dnodup) (by dnbr)]
    simp [dMult]; grind
  · rw [dNbr [⟨n + 2, by omega⟩] (by dnodup) (by dnbr)]
    simp [dMult]; grind

theorem dtilde_reach_chain {n : Nat} (hn : 1 ≤ n) :
    ∀ k (hk : k ≤ n), Reach (dtilde n) ⟨0, by omega⟩ ⟨k + 2, by omega⟩
  | 0, _ => graph_reach_step .base (by dedge) (by dne)
  | k + 1, hk => graph_reach_step (dtilde_reach_chain hn k (by omega)) (by dedge) (by dne)

theorem dtilde_reach {n : Nat} (hn : 1 ≤ n) (j : Fin (n+5)) :
    Reach (dtilde n) ⟨0, by omega⟩ j := by
  obtain ⟨v, hv⟩ := j
  by_cases h0 : v = 0
  · subst h0; exact .base
  by_cases h1 : v = 1
  · subst h1; exact graph_reach_step (dtilde_reach_chain hn 0 (by omega)) (by dedge) (by dne)
  by_cases hc : v ≤ n + 2
  · have := dtilde_reach_chain hn (v - 2) (by omega)
    have e : (⟨v - 2 + 2, by omega⟩ : Fin (n+5)) = ⟨v, hv⟩ := by simp only [Fin.mk.injEq]; omega
    exact e ▸ this
  · exact graph_reach_step (dtilde_reach_chain hn n (Nat.le_refl n)) (by dedge) (by dne)

theorem dtilde_negSemiDef {n : Nat} (hn : 1 ≤ n) : NegSemiDef (dtilde n) :=
  zariski (graphMat_symm (dAdj_symm n)) graphMat_offDiag (dMult_pos n) (dtilde_kernel hn)

theorem dtilde_isotropic {n : Nat} (hn : 1 ≤ n) : Q (dtilde n) (dMult n) = 0 := by
  have : Q (dtilde n) (dMult n)
      = sum (n+5) (fun i => dMult n i * sum (n+5) (fun j => dtilde n i j * dMult n j)) :=
    sum_congr _ fun i => by rw [← sum_mul_left]; exact sum_congr _ fun j => by grind
  rw [this, sum_eq_zero _ fun i => by rw [dtilde_kernel hn i]; grind]

theorem dtilde_not_negDef {n : Nat} (hn : 1 ≤ n) : ¬ NegDef (dtilde n) :=
  not_negDef_of_isotropic (v := dMult n) ⟨⟨0, by omega⟩, fun h => by
      have := dMult_pos n ⟨0, by omega⟩; rw [h] at this; exact absurd this (by decide)⟩
    (by rw [dtilde_isotropic hn]; decide)

/-- **`D_{n+4}` is negative definite for every `n ≥ 1`.** -/
theorem D_negDef {n : Nat} (hn : 1 ≤ n) : NegDef (dtilde n).drop0 :=
  negDef_drop0 (graphMat_symm (dAdj_symm n)) graphMat_offDiag (dMult_pos n)
    (dtilde_kernel hn) (dtilde_reach hn)

end SpecZNeg2
