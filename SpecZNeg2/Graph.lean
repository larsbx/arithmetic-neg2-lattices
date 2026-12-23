import SpecZNeg2.Zariski
/-!
# (−2)-graphs

A simple graph on `Fin N` gives the intersection matrix of a configuration of
(−2)-curves meeting transversally: `-2` on the diagonal, `1` on edges.
Row sums are computed from explicit neighbour lists (`sum_mem_list`).
-/
namespace SpecZNeg2

/-- Intersection matrix of a simple (−2)-graph. -/
def graphMat {N : Nat} (adj : Fin N → Fin N → Prop) [DecidableRel adj] : Mat N :=
  fun i j => if i = j then -2 else if adj i j then 1 else 0

variable {N : Nat} {adj : Fin N → Fin N → Prop} [DecidableRel adj]

theorem graphMat_symm (hs : ∀ i j, adj i j → adj j i) : Symm (graphMat adj) := fun i j => by
  unfold graphMat
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun e => h e.symm
    simp only [h, h', ite_false]
    by_cases ha : adj i j
    · simp [ha, hs i j ha]
    · have : ¬ adj j i := fun e => ha (hs j i e)
      simp [ha, this]

theorem graphMat_offDiag : OffDiagNonneg (graphMat adj) := fun i j h => by
  unfold graphMat; simp only [h, ite_false]; split <;> decide

/-- Sum of `g` over the indices in a duplicate-free list. -/
theorem sum_mem_list (g : Fin N → Rat) :
    ∀ (L : List (Fin N)), L.Nodup →
      sum N (fun j => if j ∈ L then g j else 0) = (L.map g).foldr (· + ·) 0
  | [], _ => sum_eq_zero N fun _ => by simp
  | a :: L, hnd => by
    have ha : a ∉ L := (List.nodup_cons.mp hnd).1
    have split : ∀ j, (if j ∈ a :: L then g j else 0)
        = (if j = a then g a else 0) + (if j ∈ L then g j else 0) := fun j => by
      by_cases hj : j = a
      · subst hj; simp [ha] <;> grind
      · simp [hj] <;> grind
    rw [sum_congr N split, sum_add, sum_ite_eq, sum_mem_list g L (List.nodup_cons.mp hnd).2]
    simp

/-- Kernel criterion: `m` is a kernel vector iff every vertex's neighbours carry
total weight `2 mᵢ`. -/
theorem graphMat_kernel (hirr : ∀ i, ¬ adj i i) {m : Vec N}
    (h : ∀ i, sum N (fun j => if adj i j then m j else 0) = 2 * m i) :
    IsKernel (graphMat adj) m := fun i => by
  have pt : ∀ j, graphMat adj i j * m j
      = (if j = i then -2 * m i else 0) + (if adj i j then m j else 0) := fun j => by
    unfold graphMat
    by_cases hij : i = j
    · subst hij; simp [hirr i] <;> grind
    · have : ¬ j = i := fun e => hij e.symm
      simp only [hij, this, ite_false]; split <;> grind
  rw [sum_congr N pt, sum_add, sum_ite_eq, h i]; grind

/-- Reachability along edges of the graph. -/
theorem graph_reach_step {o i j : Fin N} (hr : Reach (graphMat adj) o i) (ha : adj i j) (hne : i ≠ j) :
    Reach (graphMat adj) o j :=
  .step hr (by unfold graphMat; simp only [hne, ite_false, ha, ite_true]; decide)

end SpecZNeg2
