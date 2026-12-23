import SpecZNeg2.Dichotomy
/-!
# Search primitives for `PseudoFibre.ContainsAffine`

`Setup` packages an integral (−2)-configuration whose off-diagonal entries are
`0` or `1` (the case of an entry `≥ 2`, which gives `Ã₁`, is handled separately),
together with a pseudo-fibre `u`.

* `nbrs i`: the support-neighbours of `i`, as a duplicate-free list; and
  `two_le`: `2 uᵢ ≤ ∑_{j ∈ nbrs i} uⱼ` on the support.
* `path_bound`: an injective path has at most `n` vertices (pigeonhole).
* `cycle`: a closed simple path of length `≥ 3` dominates `Ãₘ`.
* `nb`: a non-backtracking walk is either injective or contains a cycle.
-/
namespace SpecZNeg2

structure Setup (n : Nat) where
  G : Mat n
  u : Fin n → Nat
  symm : Symm G
  diag : ∀ i, G i i = -2
  e01 : ∀ i j, i ≠ j → G i j = 0 ∨ G i j = 1
  pf : ∀ i, u i ≠ 0 → 0 ≤ app G (toQ u) i

namespace Setup

variable {n : Nat} (σ : Setup n)

def U (i : Fin n) : Rat := toQ σ.u i

/-- Edges of the support graph. -/
def E (i j : Fin n) : Prop := i ≠ j ∧ σ.u i ≠ 0 ∧ σ.u j ≠ 0 ∧ σ.G i j = 1

def nbrs (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (j ≠ i ∧ σ.u j ≠ 0 ∧ σ.G i j = 1))

def lsum (L : List (Fin n)) : Rat := (L.map σ.U).foldr (· + ·) 0

variable {σ}

theorem mem_nbrs {i j : Fin n} : j ∈ σ.nbrs i ↔ j ≠ i ∧ σ.u j ≠ 0 ∧ σ.G i j = 1 := by
  simp [nbrs, List.mem_finRange]

theorem nbrs_nodup (i : Fin n) : (σ.nbrs i).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange n)

theorem E_symm {i j : Fin n} (h : σ.E i j) : σ.E j i :=
  ⟨fun e => h.1 e.symm, h.2.2.1, h.2.1, by rw [σ.symm]; exact h.2.2.2⟩

theorem E_of_mem {i j : Fin n} (hi : σ.u i ≠ 0) (h : j ∈ σ.nbrs i) : σ.E i j := by
  have := mem_nbrs.mp h; exact ⟨fun e => this.1 e.symm, hi, this.2.1, this.2.2⟩

theorem mem_of_E {i j : Fin n} (h : σ.E i j) : j ∈ σ.nbrs i :=
  mem_nbrs.mpr ⟨fun e => h.1 e.symm, h.2.2.1, h.2.2.2⟩

theorem U_pos {i : Fin n} (h : σ.u i ≠ 0) : 0 < σ.U i := by
  show 0 < ((σ.u i : Int) : Rat); exact Rat.intCast_pos.mpr (by omega)

theorem G_nonneg {i j : Fin n} (h : i ≠ j) : 0 ≤ σ.G i j := by
  rcases σ.e01 i j h with e | e <;> rw [e] <;> decide

theorem app_eq (i : Fin n) : app σ.G (toQ σ.u) i = -2 * σ.U i + σ.lsum (σ.nbrs i) := by
  unfold app lsum
  rw [← sum_mem_list σ.U (σ.nbrs i) (nbrs_nodup i),
    show (-2 * σ.U i) = sum n (fun j => if j = i then -2 * σ.U i else 0) from
      (sum_ite_eq n i _).symm, ← sum_add]
  refine sum_congr n fun j => ?_
  by_cases hji : j = i
  · subst hji
    have : j ∉ σ.nbrs j := fun h => (mem_nbrs.mp h).1 rfl
    rw [if_pos rfl, if_neg this, σ.diag]; simp only [U]; grind
  · rw [if_neg hji]
    by_cases hu : σ.u j = 0
    · have h0 : toQ σ.u j = 0 := by simp [toQ, hu]
      have : j ∉ σ.nbrs j ∧ j ∉ σ.nbrs i := ⟨fun h => (mem_nbrs.mp h).1 rfl,
        fun h => (mem_nbrs.mp h).2.1 hu⟩
      rw [if_neg this.2, h0]; grind
    · rcases σ.e01 i j (fun e => hji e.symm) with h | h
      · have : j ∉ σ.nbrs i := fun hm => by rw [(mem_nbrs.mp hm).2.2] at h; exact absurd h (by decide)
        rw [if_neg this, h]; grind
      · have : j ∈ σ.nbrs i := mem_nbrs.mpr ⟨hji, hu, h⟩
        rw [if_pos this, h]; simp only [U]; grind

/-- The pseudo-fibre inequality at a support vertex. -/
theorem two_le {i : Fin n} (h : σ.u i ≠ 0) : 2 * σ.U i ≤ σ.lsum (σ.nbrs i) := by
  have := σ.pf i h; rw [app_eq] at this; grind

theorem lsum_one (a : Fin n) : σ.lsum [a] = σ.U a := by simp [lsum] <;> grind
theorem lsum_two (a b : Fin n) : σ.lsum [a, b] = σ.U a + σ.U b := by simp [lsum] <;> grind
theorem lsum_three (a b c : Fin n) : σ.lsum [a, b, c] = σ.U a + σ.U b + σ.U c := by
  simp [lsum]; grind

/-! ### Pigeonhole -/

theorem path_bound (w : Nat → Fin n) (k : Nat)
    (inj : ∀ i j, i ≤ k → j ≤ k → w i = w j → i = j) : k + 1 ≤ n := by
  have hnd : ((List.range (k+1)).map w).Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ List.nodup_range
    intro a b ha hb hab he
    exact hab (inj a b (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) he)
  have := List.Nodup.length_le_of_subset hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_map, List.length_range, List.length_finRange] using this

/-! ### Cycles -/

/-- A closed simple path of length `L ≥ 3` dominates the affine cycle `Ã_{L-1}`. -/
theorem cycle (f : Nat → Fin n) (i0 L : Nat) (hL : 3 ≤ L)
    (inj : ∀ a b, a < L → b < L → f (i0 + a) = f (i0 + b) → a = b)
    (adj : ∀ a, a + 1 < L → σ.E (f (i0 + a)) (f (i0 + a + 1)))
    (close : σ.E (f (i0 + (L - 1))) (f i0)) : ContainsAffine σ.G := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 3 := ⟨L - 3, by omega⟩
  have dom : ∀ x y : Fin (m+3), cyc (m+3) x y ≤ σ.G (f (i0 + x.val)) (f (i0 + y.val)) := by
    intro x y
    unfold cyc cycOver
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, σ.diag]; decide
    · simp only [hxy, ite_false]
      have hne : f (i0 + x.val) ≠ f (i0 + y.val) :=
        fun h => hxy (Fin.ext (inj _ _ x.isLt y.isLt h))
      split
      · rename_i hc
        have hE : σ.E (f (i0 + x.val)) (f (i0 + y.val)) := by
          unfold cycAdj at hc
          rcases hc with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := adj x.val (by omega)
            rwa [show i0 + x.val + 1 = i0 + y.val by omega] at this
          · have := adj y.val (by omega)
            rw [show i0 + y.val + 1 = i0 + x.val by omega] at this; exact E_symm this
          · have := close
            rw [show i0 + (m + 3 - 1) = i0 + y.val by omega] at this
            rw [show i0 + x.val = i0 by omega]; exact E_symm this
          · have := close
            rw [show i0 + (m + 3 - 1) = i0 + x.val by omega] at this
            rw [show i0 + y.val = i0 by omega]; exact this
        rw [hE.2.2.2]; decide
      · exact G_nonneg hne
  exact ⟨.A (m+2) (by omega), fun x => f (i0 + x.val),
    fun a b h => Fin.ext (inj _ _ a.isLt b.isLt h), dom⟩

/-- **Non-backtracking walks.** Either injective, or a cycle is found. -/
theorem nb (f : Nat → Fin n) : ∀ m, (∀ i, i < m → σ.E (f i) (f (i+1))) →
    (∀ i, i + 2 ≤ m → f (i+2) ≠ f i) →
    ContainsAffine σ.G ∨ ∀ i j, i ≤ m → j ≤ m → f i = f j → i = j
  | 0, _, _ => Or.inr fun i j hi hj _ => by omega
  | m+1, hadj, hnb => by
    rcases nb f m (fun i hi => hadj i (by omega)) (fun i hi => hnb i (by omega)) with h | hinj
    · exact Or.inl h
    by_cases hrep : ∃ i, i ≤ m ∧ f (m+1) = f i
    · obtain ⟨i, hi, he⟩ := hrep
      left
      have hm : i ≠ m := fun e => (hadj m (by omega)).1 (by rw [he, e])
      have hm1 : i + 1 ≠ m := fun e =>
        hnb i (by omega) (by rw [show i + 2 = m + 1 by omega]; exact he)
      refine cycle f i (m + 1 - i) (by omega) ?_ ?_ ?_
      · intro a b ha hb hab; have := hinj (i+a) (i+b) (by omega) (by omega) hab; omega
      · intro a ha; exact hadj (i+a) (by omega)
      · rw [show i + (m + 1 - i - 1) = m by omega, ← he]; exact hadj m (by omega)
    · right
      intro i j hi hj hij
      by_cases hi' : i ≤ m <;> by_cases hj' : j ≤ m
      · exact hinj i j hi' hj' hij
      · exact absurd ⟨i, hi', by rw [show j = m + 1 by omega] at hij; exact hij.symm⟩ hrep
      · exact absurd ⟨j, hj', by rw [show i = m + 1 by omega] at hij; exact hij⟩ hrep
      · omega

/-! ### Embeddings of edge-list configurations -/

theorem dom_edges {s : Nat} (Ed : List (Nat × Nat)) (φ : Fin s → Fin n)
    (hinj : ∀ a b, φ a = φ b → a = b)
    (hent : ∀ x y : Fin s, x ≠ y → ofEdges s Ed x y = 0 ∨
      (ofEdges s Ed x y = 1 ∧ ((x.val, y.val) ∈ Ed ∨ (y.val, x.val) ∈ Ed)))
    (hedge : ∀ x y : Fin s, (x.val, y.val) ∈ Ed → σ.E (φ x) (φ y)) :
    ∀ x y, (ofEdges s Ed).toRat x y ≤ σ.G (φ x) (φ y) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp [IMat.toRat, ofEdges, σ.diag]
  · have hne : φ x ≠ φ y := fun h => hxy (hinj _ _ h)
    rcases hent x y hxy with h | ⟨h, hm⟩
    · simp only [IMat.toRat, h]; exact G_nonneg hne
    · have hE : σ.E (φ x) (φ y) := hm.elim (hedge x y) (fun h' => E_symm (hedge y x h'))
      simp only [IMat.toRat, h]; rw [hE.2.2.2]; decide

end Setup
end SpecZNeg2
