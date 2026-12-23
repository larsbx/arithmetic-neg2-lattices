import SpecZNeg2.Witness
/-!
# Classification by finite-type witnesses (second proof)

An independent proof of `PseudoFibre.ContainsAffine` (`WitnessProof.pseudoFibre_containsAffine`),
hence `ADE.Combinatorial` (`WitnessProof.ade_combinatorial`). `Classify` argues by
pseudo-fibre growth along the arms; this file instead writes down the dual witness
and applies the duality of `Witness`. Everything is stated for the actual
matrix-domination embeddings of `ContainsAffine`.

Fix a pseudo-fibre `u` on an integral (−2)-configuration `G` that dominates no
affine diagram, and work on its support `S = {u ≠ 0}` with edges `0 < Gᵢⱼ`.

* *Structural obstructions.* An entry `≥ 2` embeds `Ã₁`; a vertex with four
  neighbours embeds `D̃₄`; a closed walk embeds `Ãₘ` (`cycle`); two branch
  vertices joined by a path embed `D̃ₘ₊₄` (`two_branch`). So every edge is simple
  and `S` is a forest of degree `≤ 3` with at most one branch vertex per
  component.
* *Arms.* Walking away from a vertex along degree-2 vertices ends at a leaf or a
  branch vertex (`extend`, termination by pigeonhole).
* *Finite-type witness.* With one branch vertex `c` and three arms of lengths
  `p, q, r`, put `x(c) = 1` and `x = (p+1-j)/(p+1)` at depth `j` on an arm of
  length `p`. Then `Gx = 0` on the arms and `(Gx)(c) = 1 − ∑ 1/(p+1)`. Either the
  arms contain `Ẽ₆ = (2,2,2)`, `Ẽ₇ = (1,3,3)`, `Ẽ₈ = (1,2,5)`, or `(Gx)(c) < 0`.
  Without a branch vertex, `x = 𝟙_S` works.
* *Support restriction.* The witness lives on a set `T ⊆ S` closed under
  neighbours in `S`, and `closed_witness` is the duality
  `uᵀ(Gx) = xᵀ(Gu)` restricted to it.

No matrix-isomorphism transport is used: each affine diagram is embedded by an
explicit vertex map into `G`.
-/
namespace SpecZNeg2
namespace WitnessProof

/-- A pseudo-fibre on a configuration with no affine sub-configuration: the data
of a would-be counterexample. Everything below derives `False` from it. -/
structure Setup (n : Nat) where
  G : Mat n
  u : Fin n → Nat
  hZ : Integral G
  hS : Symm G
  hd : ∀ i, G i i = -2
  hO : OffDiagNonneg G
  hu : IsPseudoFibre G u
  hna : ¬ ContainsAffine G

namespace Setup

variable {n : Nat} (C : Setup n)

/-- Edges of the support graph. -/
def E (i j : Fin n) : Prop := i ≠ j ∧ C.u i ≠ 0 ∧ C.u j ≠ 0 ∧ 0 < C.G i j

instance : DecidableRel C.E := fun i j => by unfold E; infer_instance

variable {C}

theorem E_symm {i j : Fin n} (h : C.E i j) : C.E j i :=
  ⟨fun e => h.1 e.symm, h.2.2.1, h.2.1, by rw [C.hS]; exact h.2.2.2⟩

theorem E_ne {i j : Fin n} (h : C.E i j) : i ≠ j := h.1

theorem E_irrefl (i : Fin n) : ¬ C.E i i := fun h => h.1 rfl

variable (C)

/-! ### Embedding affine diagrams -/

/-- Domination check for a graph-like affine matrix. -/
theorem dom {k : Nat} {H : Mat k} {φ : Fin k → Fin n} (hφ : ∀ a b, φ a = φ b → a = b)
    (hdiag : ∀ i, H i i = -2) (hoff : ∀ i j, i ≠ j → H i j ≤ 0 ∨ H i j ≤ C.G (φ i) (φ j)) :
    ∀ i j, H i j ≤ C.G (φ i) (φ j) := by
  intro i j
  by_cases h : i = j
  · subst h; rw [hdiag, C.hd]; exact Rat.le_refl
  · have hne : φ i ≠ φ j := fun e => h (hφ _ _ e)
    rcases hoff i j h with h1 | h1
    · exact Rat.le_trans h1 (C.hO _ _ hne)
    · exact h1

/-- **`Ã₁`**: a double intersection is an affine sub-configuration. -/
theorem no_double {i j : Fin n} (hij : i ≠ j) (h2 : 2 ≤ C.G i j) : False := by
  let φ : Fin 2 → Fin n := fun a => if a.val = 0 then i else j
  have hφ : ∀ a b, φ a = φ b → a = b := fun a b h => by
    have := a.isLt; have := b.isLt
    apply Fin.ext; simp only [φ] at h
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp only [ha, hb, ite_true, ite_false] at h
    · omega
    · exact absurd h hij
    · exact absurd h.symm hij
    · omega
  have shape : ∀ a b : Fin (Kodaira.III.rank + 1), a ≠ b → Kodaira.III.fibre a b = 2 ∧ (a.val = 0 ∧ b.val = 1 ∨ a.val = 1 ∧ b.val = 0) := by
    decide
  refine C.hna ⟨.A 1 (by decide), φ, hφ, C.dom hφ (fun a => ?_) fun a b hab => Or.inr ?_⟩
  · have : ∀ a : Fin (Kodaira.III.rank + 1), Kodaira.III.fibre a a = -2 := by decide
    show ((Kodaira.III.fibre a a : Int) : Rat) = -2
    rw [this a]; rfl
  · obtain ⟨h1, h2'⟩ := shape a b hab
    show ((Kodaira.III.fibre a b : Int) : Rat) ≤ _
    rw [h1]
    rcases h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [φ, ha, hb, ite_true]; exact h2
    · simp only [φ, ha, hb, ite_true]; rw [C.hS]; exact h2

/-- Edges are simple: `Gᵢⱼ = 1` on every edge. -/
theorem G_eq_one {i j : Fin n} (h : C.E i j) : C.G i j = 1 := by
  obtain ⟨z, hz⟩ := C.hZ i j
  have hpos := h.2.2.2
  rw [hz] at hpos ⊢
  have h0 : (0 : Int) < z := Rat.intCast_lt_intCast.mp (by simpa using hpos)
  have h1 : z ≤ 1 := Classical.byContradiction fun hc => C.no_double h.1 (by
    rw [hz]; have := Rat.intCast_le_intCast.mpr (show (2 : Int) ≤ z by omega); simpa using this)
  have : z = 1 := by omega
  subst this; rfl

theorem one_le_G {i j : Fin n} (h : C.E i j) : 1 ≤ C.G i j := by
  rw [C.G_eq_one h]; exact Rat.le_refl

/-- Embedding an affine diagram given by an explicit list of vertex images. -/
theorem embed (t : Affine) (V : List (Fin n)) (d : Fin n) (hlen : V.length = t.size)
    (hnd : V.Nodup) (L : List (Nat × Nat)) (hdiag : ∀ a, t.mat a a = -2)
    (hshape : ∀ a b : Fin t.size, a ≠ b →
      t.mat a b ≤ 0 ∨ (t.mat a b ≤ 1 ∧ ((a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L)))
    (hL : ∀ e ∈ L, C.E (V.getD e.1 d) (V.getD e.2 d)) : False := by
  let φ : Fin t.size → Fin n := fun a => V.getD a.val d
  have hφ : ∀ a b, φ a = φ b → a = b := fun a b h => by
    simp only [φ, List.getD_eq_getElem?_getD] at h
    have ha : a.val < V.length := by rw [hlen]; exact a.isLt
    have hb : b.val < V.length := by rw [hlen]; exact b.isLt
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h
    simp only [Option.getD_some] at h
    exact Fin.ext (hnd.eq_of_getElem_eq ha hb h)
  refine C.hna ⟨t, φ, hφ, C.dom hφ hdiag fun a b hab => ?_⟩
  rcases hshape a b hab with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr (Rat.le_trans h1 ?_)
    rcases h2 with h2 | h2
    · exact C.one_le_G (hL _ h2)
    · rw [C.hS]; exact C.one_le_G (hL _ h2)

/-- **`D̃₄`**: no vertex has four neighbours. -/
theorem no_deg4 {i a b c d : Fin n} (ha : C.E i a) (hb : C.E i b) (hc : C.E i c) (hd : C.E i d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  refine C.embed (.D 4 (by decide)) [a, i, b, c, d] i rfl ?_ [(0,1), (1,2), (1,3), (1,4)] ?_ ?_ ?_
  · have := (E_ne ha); have := (E_ne hb); have := (E_ne hc); have := (E_ne hd)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false]
    grind
  · have : ∀ a : Fin (Kodaira.I0star.rank + 1), Kodaira.I0star.fibre a a = -2 := by decide
    intro a; show ((Kodaira.I0star.fibre a a : Int) : Rat) = -2; rw [this a]; rfl
  · have shape : ∀ a b : Fin (Kodaira.I0star.rank + 1), a ≠ b → Kodaira.I0star.fibre a b ≤ 0 ∨ (Kodaira.I0star.fibre a b ≤ 1 ∧
        ((a.val, b.val) ∈ [(0,1), (1,2), (1,3), (1,4)] ∨ (b.val, a.val) ∈ [(0,1), (1,2), (1,3), (1,4)])) := by
      decide
    intro a b hab
    rcases shape a b hab with h | ⟨h1, h2⟩
    · left; show ((Kodaira.I0star.fibre a b : Int) : Rat) ≤ 0
      have := Rat.intCast_le_intCast.mpr h; simpa using this
    · right; refine ⟨?_, h2⟩; show ((Kodaira.I0star.fibre a b : Int) : Rat) ≤ 1
      have := Rat.intCast_le_intCast.mpr h1; simpa using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨E_symm ha, hb, hc, hd⟩

/-! ### Neighbourhoods -/

/-- Neighbours of `i` in the support graph. -/
def nb (i : Fin n) : List (Fin n) := (List.finRange n).filter (fun j => decide (C.E i j))

theorem mem_nb {i j : Fin n} : j ∈ C.nb i ↔ C.E i j := by
  simp [nb, List.mem_filter, List.mem_finRange]

theorem nb_nodup (i : Fin n) : (C.nb i).Nodup :=
  (List.nodup_finRange n).sublist List.filter_sublist

/-- A vertex has at most three neighbours, listed exactly. -/
theorem nbhd (i : Fin n) :
    (∀ j, ¬ C.E i j) ∨ (∃ a, ∀ j, C.E i j ↔ j = a) ∨ (∃ a b, a ≠ b ∧ ∀ j, C.E i j ↔ j = a ∨ j = b)
    ∨ (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ j, C.E i j ↔ j = a ∨ j = b ∨ j = c) := by
  have hm : ∀ j, C.E i j ↔ j ∈ C.nb i := fun j => C.mem_nb.symm
  have hnd := C.nb_nodup i
  generalize C.nb i = L at hm hnd
  match L, hm, hnd with
  | [], hm, _ => exact Or.inl fun j h => by simpa using (hm j).mp h
  | [a], hm, _ => exact Or.inr (Or.inl ⟨a, fun j => by simpa using hm j⟩)
  | [a, b], hm, hnd =>
    exact Or.inr (Or.inr (Or.inl ⟨a, b, by simpa using hnd, fun j => by simpa using hm j⟩))
  | [a, b, c], hm, hnd =>
    refine Or.inr (Or.inr (Or.inr ⟨a, b, c, ?_⟩))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil] at hnd
    exact ⟨fun h => hnd.1 (Or.inl h), fun h => hnd.1 (Or.inr h), fun h => hnd.2.1 h,
      fun j => by simpa using hm j⟩
  | a :: b :: c :: d :: _, hm, hnd =>
    simp only [List.nodup_cons, List.mem_cons] at hnd
    exact (C.no_deg4 ((hm a).mpr (by simp)) ((hm b).mpr (by simp)) ((hm c).mpr (by simp))
      ((hm d).mpr (by simp)) (fun h => hnd.1 (Or.inl h)) (fun h => hnd.1 (Or.inr (Or.inl h)))
      (fun h => hnd.1 (Or.inr (Or.inr (Or.inl h)))) (fun h => hnd.2.1 (Or.inl h))
      (fun h => hnd.2.1 (Or.inr (Or.inl h))) (fun h => hnd.2.2.1 (Or.inl h))).elim

/-- Neighbourhood of a vertex seen from one of its neighbours `p`. -/
theorem nbhd_from {i p : Fin n} (hp : C.E i p) :
    (∀ j, C.E i j ↔ j = p) ∨ (∃ w, w ≠ p ∧ ∀ j, C.E i j ↔ j = p ∨ j = w)
    ∨ (∃ b₁ b₂, b₁ ≠ b₂ ∧ b₁ ≠ p ∧ b₂ ≠ p ∧ ∀ j, C.E i j ↔ j = p ∨ j = b₁ ∨ j = b₂) := by
  rcases C.nbhd i with h | ⟨a, h⟩ | ⟨a, b, hab, h⟩ | ⟨a, b, c, hab, hac, hbc, h⟩
  · exact absurd hp (h p)
  · have := (h p).mp hp; subst this; exact Or.inl h
  · rcases (h p).mp hp with rfl | rfl
    · exact Or.inr (Or.inl ⟨b, fun e => hab e.symm, h⟩)
    · exact Or.inr (Or.inl ⟨a, hab, fun j => by rw [h j]; exact Or.comm⟩)
  · refine Or.inr (Or.inr ?_)
    rcases (h p).mp hp with rfl | rfl | rfl
    · exact ⟨b, c, hbc, fun e => hab e.symm, fun e => hac e.symm, h⟩
    · exact ⟨a, c, hac, hab, fun e => hbc e.symm, fun j => by rw [h j]; grind⟩
    · exact ⟨a, b, hab, hac, hbc, fun j => by rw [h j]; grind⟩

/-! ### Support-restricted duality -/

/-- `(Gx)ᵢ` on the support, for `x` supported on the support. -/
theorem app_eq {x : Vec n} (hx : ∀ j, C.u j = 0 → x j = 0) {i : Fin n} (hi : C.u i ≠ 0) :
    app C.G x i = -2 * x i + sum n (fun j => if C.E i j then x j else 0) := by
  unfold app
  rw [sum_congr n (g := fun j => (if j = i then -2 * x i else 0) + (if C.E i j then x j else 0))
    fun j => ?_, sum_add, sum_ite_eq]
  by_cases hji : j = i
  · subst hji; simp [E_irrefl, C.hd] <;> grind
  · have hij : i ≠ j := fun e => hji e.symm
    simp only [hji, ite_false]
    by_cases huj : C.u j = 0
    · have : ¬ C.E i j := fun h => h.2.2.1 huj
      simp [this, hx j huj] <;> grind
    · by_cases hg : 0 < C.G i j
      · have hE : C.E i j := ⟨hij, hi, huj, hg⟩
        simp [hE, C.G_eq_one hE] <;> grind
      · have hE : ¬ C.E i j := fun h => hg h.2.2.2
        have : C.G i j = 0 := by have := C.hO i j hij; grind
        simp [hE, this] <;> grind

theorem nbsum {i : Fin n} (L : List (Fin n)) (hnd : L.Nodup) (h : ∀ j, C.E i j ↔ j ∈ L) (x : Vec n) :
    sum n (fun j => if C.E i j then x j else 0) = (L.map x).foldr (· + ·) 0 := by
  rw [← sum_mem_list x L hnd]
  exact sum_congr n fun j => by
    by_cases hj : C.E i j
    · simp [hj, (h j).mp hj]
    · have : j ∉ L := fun hm => hj ((h j).mpr hm)
      simp [hj, this]

/-- **Closed-set duality.** Let `T` be a set of support vertices closed under
support edges, and `x > 0` on `T`, `x = 0` off `T`, with `Gx ≤ 0` on `T`, strictly
somewhere. Then `u` is not a pseudo-fibre: `uᵀ(Gx) < 0 ≤ xᵀ(Gu)`. -/
theorem closed_witness {T : Fin n → Prop} {x : Vec n} (hTS : ∀ i, T i → C.u i ≠ 0)
    (hcl : ∀ i j, T i → C.E i j → T j) (hpos : ∀ i, T i → 0 < x i) (hzero : ∀ i, ¬ T i → x i = 0)
    (hle : ∀ i, T i → app C.G x i ≤ 0) {i₀ : Fin n} (hi₀ : T i₀) (hlt : app C.G x i₀ < 0) : False := by
  have hsym : sum n (fun i => toQ C.u i * app C.G x i) = sum n (fun i => x i * app C.G (toQ C.u) i) := by
    unfold app
    rw [sum_congr n fun i => (sum_mul_left n _ _).symm, sum_comm]
    refine sum_congr n fun j => ?_
    rw [← sum_mul_left]
    exact sum_congr n fun i => by rw [C.hS]; grind
  have hR : 0 ≤ sum n (fun i => x i * app C.G (toQ C.u) i) := sum_nonneg n fun i => by
    by_cases hT : T i
    · exact Rat.mul_nonneg (Rat.le_of_lt (hpos i hT)) (C.hu.2 i (hTS i hT))
    · rw [hzero i hT]; grind
  -- off `T`, `Gx` vanishes on the support
  have hoff : ∀ i, ¬ T i → C.u i ≠ 0 → app C.G x i = 0 := fun i hT hu => by
    have hx : ∀ j, C.u j = 0 → x j = 0 := fun j hj => hzero j fun h => hTS j h hj
    rw [C.app_eq hx hu, hzero i hT]
    rw [sum_eq_zero n fun j => by
      by_cases hE : C.E i j
      · have : ¬ T j := fun h => hT (hcl j i h (E_symm hE))
        simp [hE, hzero j this]
      · simp [hE]]
    grind
  have hterm : ∀ i, toQ C.u i * app C.G x i ≤ 0 := fun i => by
    by_cases hu : C.u i = 0
    · simp [toQ, hu]
    · by_cases hT : T i
      · have := Rat.mul_nonneg (toQ_nonneg C.u i) (a := toQ C.u i) (b := -app C.G x i)
          (by have := hle i hT; grind)
        grind
      · rw [hoff i hT hu]; grind
  have hL : sum n (fun i => toQ C.u i * app C.G x i) < 0 := by
    have hu0 : 0 < toQ C.u i₀ := by
      have := toQ_nonneg C.u i₀
      rcases (by grind : toQ C.u i₀ = 0 ∨ 0 < toQ C.u i₀) with h | h
      · exact absurd (toQ_eq_zero h) (hTS i₀ hi₀)
      · exact h
    have hneg := sum_pos_of n (f := fun i => -(toQ C.u i * app C.G x i))
      (fun i => by have := hterm i; grind) i₀
      (by have := Rat.mul_pos hu0 (a := toQ C.u i₀) (b := -app C.G x i₀) (by grind); grind)
    rw [show (fun i => -(toQ C.u i * app C.G x i)) = (fun i => (-1) * (toQ C.u i * app C.G x i)) from
      funext fun i => by grind, sum_mul_left] at hneg
    grind
  grind

/-! ### Paths -/

theorem pigeon : ∀ (N m : Nat) (w : Nat → Nat), (∀ i, i < m → w i < N) →
    (∀ i j, i < m → j < m → w i = w j → i = j) → m ≤ N := by
  intro N
  induction N with
  | zero => intro m w hw _; cases m with
    | zero => exact Nat.le_refl 0
    | succ m => have := hw 0 (by omega); omega
  | succ N ih =>
    intro m w hw hinj
    cases m with
    | zero => omega
    | succ m =>
      let w' : Nat → Nat := fun i => if w i = N then w m else w i
      have := ih m w' (fun i hi => by
          simp only [w']
          split
          · have := hw m (by omega)
            have : w m ≠ N := fun e => by have := hinj i m (by omega) (by omega) (by omega); omega
            omega
          · have := hw i (by omega); omega)
        (fun i j hi hj h => by
          simp only [w'] at h
          by_cases hwi : w i = N <;> by_cases hwj : w j = N <;> simp only [hwi, hwj, ite_true, ite_false] at h
          · exact hinj i j (by omega) (by omega) (by omega)
          · have := hinj j m (by omega) (by omega) h.symm; omega
          · have := hinj i m (by omega) (by omega) h; omega
          · exact hinj i j (by omega) (by omega) h)
      omega

/-- A walk `v 0, …, v m` without repeated vertices along support edges. -/
structure Walk {n : Nat} (C : Setup n) where
  m : Nat
  v : Nat → Fin n
  inj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j
  edge : ∀ i, i < m → C.E (v i) (v (i+1))

/-- An arm: a walk whose inner vertices have exactly their two walk-neighbours. -/
structure Arm {n : Nat} (C : Setup n) extends Walk C where
  inner : ∀ i, 0 < i → i < m → ∀ j, C.E (v i) j ↔ j = v (i-1) ∨ j = v (i+1)

variable {C} in
theorem Walk.m_lt (P : Walk C) : P.m < n := by
  have := pigeon n (P.m + 1) (fun i => (P.v i).val) (fun i _ => (P.v i).isLt)
    (fun i j hi hj h => P.inj i j (by omega) (by omega) (Fin.ext h))
  omega

/-- **`Ãₘ`**: a closed walk of length `≥ 3` is an affine sub-configuration. -/
theorem cycle (P : Walk C) (hm : 2 ≤ P.m) (close : C.E (P.v P.m) (P.v 0)) : False := by
  obtain ⟨m, v, inj, edge⟩ := P
  simp only at hm close
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let φ : Fin (k+3) → Fin n := fun i => v i.val
  have hφ : ∀ a b, φ a = φ b → a = b := fun a b h =>
    Fin.ext (inj _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) h)
  refine C.hna ⟨.A (k+2) (by omega), φ, hφ, C.dom hφ (fun (i : Fin (k+3)) => ?_)
    fun (i j : Fin (k+3)) hij => ?_⟩
  · show cyc (k+3) i i = -2; simp [cyc, cycOver]
  · show cyc (k+3) i j ≤ 0 ∨ cyc (k+3) i j ≤ C.G (φ i) (φ j)
    unfold cyc cycOver
    split
    · exact absurd ‹_› hij
    split
    · rename_i ha; right
      have hi := i.isLt; have hj := j.isLt
      unfold cycAdj at ha
      rcases ha with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := edge i.val (by omega); rw [show i.val + 1 = j.val by omega] at this
        exact C.one_le_G this
      · have := edge j.val (by omega); rw [show j.val + 1 = i.val by omega] at this
        exact C.one_le_G (E_symm this)
      · have e1 : φ i = v 0 := by simp [φ, h1]
        have e2 : φ j = v (k+2) := by simp only [φ]; congr 1; omega
        rw [e1, e2]; exact C.one_le_G (E_symm close)
      · have e1 : φ j = v 0 := by simp [φ, h1]
        have e2 : φ i = v (k+2) := by simp only [φ]; congr 1; omega
        rw [e1, e2]; exact C.one_le_G close
    · left; exact Rat.le_refl

variable {C} in
/-- Neighbours of an inner vertex of an arm are its walk-neighbours. -/
theorem Arm.nbr (P : Arm C) {i k : Nat} (hi : 0 < i) (him : i < P.m) (hk : k ≤ P.m)
    (h : C.E (P.v i) (P.v k)) : k + 1 = i ∨ k = i + 1 := by
  rcases (P.inner i hi him _).mp h with e | e
  · have := P.inj _ _ hk (by omega) e; omega
  · have := P.inj _ _ hk (by omega) e; omega

variable {C} in
/-- How an arm ends. -/
def Arm.Leaf (P : Arm C) : Prop := ∀ j, C.E (P.v P.m) j ↔ j = P.v (P.m - 1)
variable {C} in
def Arm.Branch (P : Arm C) : Prop := ∃ b₁ b₂, b₁ ≠ b₂ ∧ b₁ ≠ P.v (P.m - 1) ∧ b₂ ≠ P.v (P.m - 1) ∧
  ∀ j, C.E (P.v P.m) j ↔ j = P.v (P.m - 1) ∨ j = b₁ ∨ j = b₂

/-- **Walking an arm.** Continue through degree-2 vertices until a leaf or a
branch vertex; revisiting a vertex would close a cycle. -/
theorem extend : ∀ (k : Nat) (P : Arm C), n - P.m = k → 1 ≤ P.m →
    ∃ Q : Arm C, P.m ≤ Q.m ∧ (∀ i, i ≤ P.m → Q.v i = P.v i) ∧ (Q.Leaf ∨ Q.Branch) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro P hk hm
  have hp : C.E (P.v P.m) (P.v (P.m - 1)) := by
    have := P.edge (P.m - 1) (by omega); rw [show P.m - 1 + 1 = P.m by omega] at this
    exact E_symm this
  rcases C.nbhd_from hp with h | ⟨w, hwp, h⟩ | h
  · exact ⟨P, Nat.le_refl _, fun _ _ => rfl, Or.inl h⟩
  · by_cases hon : ∃ i, i ≤ P.m ∧ P.v i = w
    · obtain ⟨i, hi, rfl⟩ := hon
      have hE : C.E (P.v P.m) (P.v i) := (h _).mpr (Or.inr rfl)
      have him : i ≠ P.m := fun e => by subst e; exact E_irrefl _ hE
      have him1 : i ≠ P.m - 1 := fun e => hwp (by rw [e])
      by_cases hi0 : i = 0
      · subst hi0
        exact (C.cycle P.toWalk (by omega) hE).elim
      · have := P.nbr (Nat.pos_of_ne_zero hi0) (Nat.lt_of_le_of_ne hi him) (Nat.le_refl _) (E_symm hE)
        omega
    · have hw : ∀ i, i ≤ P.m → P.v i ≠ w := fun i hi e => hon ⟨i, hi, e⟩
      let v' : Nat → Fin n := fun i => if i = P.m + 1 then w else P.v i
      have hv' : ∀ i, i ≤ P.m → v' i = P.v i := fun i hi => by simp only [v']; split <;> omega
      let Q : Arm C :=
        { m := P.m + 1, v := v'
          inj := fun i j hi hj e => by
            simp only [v'] at e
            by_cases h1 : i = P.m + 1 <;> by_cases h2 : j = P.m + 1 <;>
              simp only [h1, h2, ite_true, ite_false] at e
            · omega
            · exact absurd e.symm (hw j (by omega))
            · exact absurd e (hw i (by omega))
            · exact P.inj i j (by omega) (by omega) e
          edge := fun i hi => by
            by_cases h1 : i = P.m
            · subst h1; rw [hv' _ (Nat.le_refl _)]
              simp only [v', ite_true]; exact (h w).mpr (Or.inr rfl)
            · rw [hv' i (by omega), hv' (i+1) (by omega)]; exact P.edge i (by omega)
          inner := fun i hi0 hi j => by
            by_cases h1 : i = P.m
            · subst h1
              rw [hv' _ (Nat.le_refl _), hv' _ (by omega), h j]
              simp only [v', ite_true]
            · rw [hv' i (by omega), hv' (i-1) (by omega), hv' (i+1) (by omega)]
              exact P.inner i hi0 (by omega) j }
      have hlt := Q.m_lt
      obtain ⟨R, hR1, hR2, hR3⟩ := ih (n - Q.m) (by simp only [Q] at hlt ⊢; omega) Q rfl (by simp [Q])
      exact ⟨R, by simp only [Q] at hR1; omega, fun i hi => by
        rw [hR2 i (by simp only [Q]; omega)]; exact hv' i hi, hR3⟩
  · exact ⟨P, Nat.le_refl _, fun _ _ => rfl, Or.inr h⟩

/-! ### Two branch vertices -/

variable {C} in
/-- A neighbour of the start, other than `v 1`, is off the arm (else a cycle). -/
theorem Arm.off_start (P : Arm C) {x : Fin n} (hx : C.E (P.v 0) x) (hx1 : x ≠ P.v 1) :
    ∀ k, k ≤ P.m → P.v k ≠ x := by
  intro k hk e; subst e
  have k0 : k ≠ 0 := fun h => by subst h; exact E_irrefl _ hx
  have k1 : k ≠ 1 := fun h => by subst h; exact hx1 rfl
  by_cases hkm : k = P.m
  · subst hkm; exact C.cycle P.toWalk (by omega) (E_symm hx)
  · have := P.nbr (by omega) (by omega) (Nat.zero_le _) (E_symm hx); omega

variable {C} in
/-- A neighbour of the end, other than `v (m-1)`, is off the arm (else a cycle). -/
theorem Arm.off_end (P : Arm C) (hm : 1 ≤ P.m) {x : Fin n} (hx : C.E (P.v P.m) x)
    (hx1 : x ≠ P.v (P.m - 1)) : ∀ k, k ≤ P.m → P.v k ≠ x := by
  intro k hk e; subst e
  have km : k ≠ P.m := fun h => by subst h; exact E_irrefl _ hx
  have km1 : k ≠ P.m - 1 := fun h => by subst h; exact hx1 rfl
  by_cases hk0 : k = 0
  · subst hk0; exact C.cycle P.toWalk (by omega) hx
  · have := P.nbr (by omega) (by omega) (Nat.le_refl _) (E_symm hx); omega

variable {C} in
/-- Closing an arm through one extra vertex is a cycle. -/
theorem Arm.close_via (P : Arm C) (hm : 1 ≤ P.m) {x : Fin n} (hoff : ∀ k, k ≤ P.m → P.v k ≠ x)
    (h1 : C.E (P.v P.m) x) (h2 : C.E x (P.v 0)) : False := by
  let v' : Nat → Fin n := fun i => if i = P.m + 1 then x else P.v i
  have hv' : ∀ i, i ≤ P.m → v' i = P.v i := fun i hi => by simp only [v']; split <;> omega
  refine C.cycle
    { m := P.m + 1, v := v'
      inj := fun i j hi hj e => by
        simp only [v'] at e
        by_cases h1 : i = P.m + 1 <;> by_cases h2 : j = P.m + 1 <;>
          simp only [h1, h2, ite_true, ite_false] at e
        · omega
        · exact absurd e.symm (hoff j (by omega))
        · exact absurd e (hoff i (by omega))
        · exact P.inj i j (by omega) (by omega) e
      edge := fun i hi => by
        by_cases h : i = P.m
        · subst h; rw [hv' _ (Nat.le_refl _)]; simp only [v', ite_true]; exact h1
        · rw [hv' i (by omega), hv' (i+1) (by omega)]; exact P.edge i (by omega) }
    (by show 2 ≤ P.m + 1; omega) ?_
  show C.E (v' (P.m + 1)) (v' 0)
  rw [hv' 0 (Nat.zero_le _)]; simp only [v', ite_true]; exact h2

/-- **`D̃ₘ₊₄`**: an arm between two branch vertices is an affine sub-configuration. -/
theorem two_branch (P : Arm C) (hm : 1 ≤ P.m) {a a' : Fin n} (haa : a ≠ a') (ha1 : a ≠ P.v 1)
    (ha1' : a' ≠ P.v 1) (hc : ∀ j, C.E (P.v 0) j ↔ j = P.v 1 ∨ j = a ∨ j = a')
    (hb : P.Branch) : False := by
  obtain ⟨b₁, b₂, hb12, hb1p, hb2p, hb⟩ := hb
  have Ea : C.E (P.v 0) a := (hc a).mpr (Or.inr (Or.inl rfl))
  have Ea' : C.E (P.v 0) a' := (hc a').mpr (Or.inr (Or.inr rfl))
  have Eb₁ : C.E (P.v P.m) b₁ := (hb b₁).mpr (Or.inr (Or.inl rfl))
  have Eb₂ : C.E (P.v P.m) b₂ := (hb b₂).mpr (Or.inr (Or.inr rfl))
  have oa := P.off_start Ea ha1
  have oa' := P.off_start Ea' ha1'
  have ob₁ := P.off_end hm Eb₁ hb1p
  have ob₂ := P.off_end hm Eb₂ hb2p
  have hab : ∀ x y, C.E (P.v 0) x → (∀ k, k ≤ P.m → P.v k ≠ x) → C.E (P.v P.m) y → x ≠ y :=
    fun x y hx ox hy e => by subst e; exact P.close_via hm ox hy (E_symm hx)
  have h11 := hab _ _ Ea oa Eb₁; have h12 := hab _ _ Ea oa Eb₂
  have h21 := hab _ _ Ea' oa' Eb₁; have h22 := hab _ _ Ea' oa' Eb₂
  -- the `D̃` layout: leaves `0, 1`, chain `2 … m+2`, leaves `m+3, m+4`
  obtain ⟨q, hq⟩ : ∃ q, P.m = q + 1 := ⟨P.m - 1, by omega⟩
  let ψ : Nat → Fin n := fun x =>
    if x = 0 then a else if x = 1 then a' else if x ≤ P.m + 2 then P.v (x - 2)
    else if x = P.m + 3 then b₁ else b₂
  have ψv : ∀ k, k ≤ P.m → ψ (k + 2) = P.v k := fun k hk => by
    simp [ψ, show k + 2 ≤ P.m + 2 by omega]
  have ψcases : ∀ x, x < P.m + 5 → (ψ x = a ∧ x = 0) ∨ (ψ x = a' ∧ x = 1)
      ∨ (∃ k, k ≤ P.m ∧ x = k + 2 ∧ ψ x = P.v k) ∨ (ψ x = b₁ ∧ x = P.m + 3) ∨ (ψ x = b₂ ∧ x = P.m + 4) :=
    fun x hx => by
      by_cases h0 : x = 0; · subst h0; exact Or.inl ⟨by simp [ψ], rfl⟩
      by_cases h1 : x = 1; · subst h1; exact Or.inr (Or.inl ⟨by simp [ψ], rfl⟩)
      by_cases h2 : x ≤ P.m + 2
      · refine Or.inr (Or.inr (Or.inl ⟨x - 2, by omega, by omega, ?_⟩))
        rw [show x = (x - 2) + 2 by omega, ψv _ (by omega)]; congr 1
      by_cases h3 : x = P.m + 3
      · subst h3; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [ψ], rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [ψ, h0, h1, h2, h3], by omega⟩)))
  have ψinj : ∀ x y, x < P.m + 5 → y < P.m + 5 → ψ x = ψ y → x = y := by
    intro x y hx hy e
    rcases ψcases x hx with ⟨ex, rfl⟩ | ⟨ex, rfl⟩ | ⟨k, hk, rfl, ex⟩ | ⟨ex, rfl⟩ | ⟨ex, rfl⟩ <;>
    rcases ψcases y hy with ⟨ey, rfl⟩ | ⟨ey, rfl⟩ | ⟨l, hl, rfl, ey⟩ | ⟨ey, rfl⟩ | ⟨ey, rfl⟩ <;>
    simp only [ex, ey] at e <;>
    first
    | rfl
    | (exfalso; exact haa e) | (exfalso; exact haa e.symm)
    | (exfalso; exact oa _ hk e) | (exfalso; exact oa _ hl e.symm)
    | (exfalso; exact oa' _ hk e) | (exfalso; exact oa' _ hl e.symm)
    | (exfalso; exact ob₁ _ hk e) | (exfalso; exact ob₁ _ hl e.symm)
    | (exfalso; exact ob₂ _ hk e) | (exfalso; exact ob₂ _ hl e.symm)
    | (exfalso; exact h11 e) | (exfalso; exact h11 e.symm) | (exfalso; exact h12 e)
    | (exfalso; exact h12 e.symm) | (exfalso; exact h21 e) | (exfalso; exact h21 e.symm)
    | (exfalso; exact h22 e) | (exfalso; exact h22 e.symm)
    | (exfalso; exact hb12 e) | (exfalso; exact hb12 e.symm)
    | (have := P.inj _ _ hk hl e; omega)
  have ψE : ∀ x y, dEdge (q + 1) x y → C.E (ψ x) (ψ y) := by
    intro x y h
    unfold dEdge at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ψv 0 (by omega)]; exact E_symm Ea
    · rw [ψv 0 (by omega)]; exact E_symm Ea'
    · obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
      rw [ψv k (by omega), show k + 2 + 1 = (k + 1) + 2 by omega, ψv (k+1) (by omega)]
      exact P.edge k (by omega)
    · rw [show q + 1 + 2 = P.m + 2 by omega, ψv _ (Nat.le_refl _)]
      rcases ψcases (q + 1 + 3) (by omega) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨e, _⟩ | ⟨_, h⟩ <;>
        first | omega | (rw [e]; exact Eb₁)
    · rw [show q + 1 + 2 = P.m + 2 by omega, ψv _ (Nat.le_refl _)]
      rcases ψcases (q + 1 + 4) (by omega) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨e, _⟩ <;>
        first | omega | (rw [e]; exact Eb₂)
  let φ : Fin (q + 6) → Fin n := fun j => ψ j.val
  have hφ : ∀ a b, φ a = φ b → a = b := fun a b e =>
    Fin.ext (ψinj _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) e)
  refine C.hna ⟨.D (q + 5) (by omega), φ, hφ, C.dom hφ (fun (i : Fin (q + 6)) => ?_)
    fun (i j : Fin (q + 6)) hij => ?_⟩
  · show dtilde (q + 1) i i = -2; simp [dtilde, graphMat]
  · show dtilde (q + 1) i j ≤ 0 ∨ dtilde (q + 1) i j ≤ C.G (φ i) (φ j)
    unfold dtilde graphMat
    split
    · exact absurd ‹_› hij
    split
    · rename_i hadj; right
      rcases hadj with h | h
      · exact C.one_le_G (ψE _ _ h)
      · rw [C.hS]; exact C.one_le_G (ψE _ _ h)
    · left; exact Rat.le_refl

/-! ### Leaf arms -/

variable {C} in
/-- Neighbours of a vertex of a leaf-ended arm are its walk-neighbours. -/
theorem Arm.leaf_nbr (P : Arm C) (hL : P.Leaf) {i : Nat} (hi : 1 ≤ i) (him : i ≤ P.m) {j : Fin n}
    (h : C.E (P.v i) j) : j = P.v (i - 1) ∨ (i < P.m ∧ j = P.v (i + 1)) := by
  by_cases hm : i = P.m
  · subst hm; exact Or.inl ((hL j).mp h)
  · rcases (P.inner i (by omega) (by omega) j).mp h with e | e
    · exact Or.inl e
    · exact Or.inr ⟨by omega, e⟩

variable {C} in
/-- Two leaf arms from the same vertex with different first steps are disjoint. -/
theorem Arm.disjoint (P Q : Arm C) (hL : P.Leaf) (h0 : P.v 0 = Q.v 0) (h1 : P.v 1 ≠ Q.v 1) :
    ∀ e, 1 ≤ e → e ≤ Q.m → ∀ d, 1 ≤ d → d ≤ P.m → Q.v e ≠ P.v d := by
  intro e
  induction e with
  | zero => intro h; omega
  | succ e ih =>
    intro _ he d hd hdm hq
    by_cases he0 : e = 0
    · subst he0
      have hE : C.E (P.v d) (P.v 0) := by rw [← hq, h0]; exact E_symm (Q.edge 0 (by omega))
      rcases P.leaf_nbr hL hd hdm hE with e1 | ⟨_, e1⟩
      · have := P.inj _ _ (Nat.zero_le _) (by omega) e1
        have hd1 : d = 1 := by omega
        subst hd1; exact h1 hq.symm
      · have := P.inj _ _ (Nat.zero_le _) (by omega) e1; omega
    · have hE : C.E (P.v d) (Q.v e) := by rw [← hq]; exact E_symm (Q.edge e (by omega))
      rcases P.leaf_nbr hL hd hdm hE with e1 | ⟨_, e1⟩
      · by_cases hd1 : d = 1
        · subst hd1
          have := Q.inj _ _ (by omega) (Nat.zero_le _) (e1.trans h0); omega
        · exact ih (by omega) (by omega) (d - 1) (by omega) (by omega) e1
      · exact ih (by omega) (by omega) (d + 1) (by omega) (by omega) e1

/-- Weight of the finite-type witness along an arm: `(m - i)/(m + 1)` at `v (i+1)`. -/
def armW (P : Arm C) : Vec n := fun j =>
  sum P.m (fun i => if P.v (i.val + 1) = j then ((P.m : Rat) - i.val) / ((P.m : Rat) + 1) else 0)

variable {C} in
theorem armW_on (P : Arm C) {e : Nat} (he : e < P.m) :
    C.armW P (P.v (e + 1)) = ((P.m : Rat) - e) / ((P.m : Rat) + 1) := by
  unfold armW
  rw [sum_congr P.m (g := fun i => if i = ⟨e, he⟩ then ((P.m : Rat) - e) / ((P.m : Rat) + 1) else 0)
    fun i => ?_, sum_ite_eq]
  by_cases h : i = ⟨e, he⟩
  · subst h; simp
  · have : P.v (i.val + 1) ≠ P.v (e + 1) := fun h' => h (Fin.ext (by
      have := P.inj _ _ (by have := i.isLt; omega) (Nat.succ_le_of_lt he) h'
      show i.val = e; omega))
    simp [h, this]

variable {C} in
theorem armW_off (P : Arm C) {j : Fin n} (h : ∀ d, 1 ≤ d → d ≤ P.m → P.v d ≠ j) : C.armW P j = 0 :=
  sum_eq_zero _ fun i => by
    have : P.v (i.val + 1) ≠ j := h _ (by omega) (by have := i.isLt; omega)
    simp [this]

theorem frac_pos {m d : Nat} (hd : d ≤ m) : 0 < ((m : Rat) + 1 - d) / ((m : Rat) + 1) := by
  have h1 : (d : Rat) ≤ m := Rat.natCast_le_natCast.mpr hd
  have h2 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  rw [Rat.lt_div_iff (by grind)]; grind

theorem frac_lt_one (r : Nat) : (r : Rat) / ((r : Rat) + 1) < 1 := by
  have h2 : (0 : Rat) ≤ r := Rat.natCast_nonneg
  rw [Rat.div_lt_iff (by grind)]; grind

theorem kdiag {k : Nat} (F : IMat k) (h : ∀ a, F a a = -2) : ∀ a, F.toRat a a = -2 := fun a => by
  show ((F a a : Int) : Rat) = -2; rw [h a]; rfl

theorem kshape {k : Nat} (F : IMat k) (L : List (Nat × Nat))
    (h : ∀ a b : Fin k, a ≠ b → F a b ≤ 0 ∨ (F a b ≤ 1 ∧ ((a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L))) :
    ∀ a b : Fin k, a ≠ b → F.toRat a b ≤ 0 ∨ (F.toRat a b ≤ 1 ∧ ((a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L)) :=
  fun a b hab => by
    rcases h a b hab with h | ⟨h1, h2⟩
    · left; show ((F a b : Int) : Rat) ≤ 0
      have := Rat.intCast_le_intCast.mpr h; simpa using this
    · right; refine ⟨?_, h2⟩; show ((F a b : Int) : Rat) ≤ 1
      have := Rat.intCast_le_intCast.mpr h1; simpa using this

/-- Three leaf arms around a centre of degree 3. -/
structure Star {n : Nat} (C : Setup n) where
  c : Fin n
  A : Fin 3 → Arm C
  h0 : ∀ k, (A k).v 0 = c
  hm : ∀ k, 1 ≤ (A k).m
  hL : ∀ k, (A k).Leaf
  hc : ∀ j, C.E c j ↔ ∃ k, j = (A k).v 1
  hd : ∀ k l, k ≠ l → (A k).v 1 ≠ (A l).v 1

/-- The permutation `0 ↦ a, 1 ↦ b, 2 ↦ c`. -/
def p3 (a b c : Fin 3) (k : Fin 3) : Fin 3 := if k = 0 then a else if k = 1 then b else c

namespace Star
variable {C} (X : Star C)

theorem Ec (k : Fin 3) : C.E X.c ((X.A k).v 1) := (X.hc _).mpr ⟨k, rfl⟩

/-- Vertices of a star: `(k, d) ↦ (A k).v d` is injective away from the centre. -/
theorem vne {k l : Fin 3} {d e : Nat} (hd : 1 ≤ d) (hdm : d ≤ (X.A k).m) (he : 1 ≤ e)
    (hem : e ≤ (X.A l).m) (hne : k ≠ l ∨ d ≠ e) : (X.A k).v d ≠ (X.A l).v e := by
  by_cases hkl : k = l
  · subst hkl
    intro h; have := (X.A k).inj _ _ hdm hem h
    rcases hne with h' | h'
    · exact h' rfl
    · exact h' this
  · exact fun h => (X.A k).disjoint (X.A l) (X.hL k) (by rw [X.h0, X.h0])
      (X.hd k l hkl) e he hem d hd hdm h.symm

theorem cne {k : Fin 3} {d : Nat} (hd : 1 ≤ d) (hdm : d ≤ (X.A k).m) : (X.A k).v d ≠ X.c := by
  intro h; rw [← X.h0 k] at h; have := (X.A k).inj _ _ hdm (Nat.zero_le _) h; omega

/-- The finite-type witness: `1` at the centre, `(m+1-d)/(m+1)` at depth `d` on an arm of length `m`. -/
def x : Vec n := fun j => (if j = X.c then 1 else 0) + sum 3 (fun l => C.armW (X.A l) j)

theorem x_val (k : Fin 3) {d : Nat} (hd : d ≤ (X.A k).m) :
    X.x ((X.A k).v d) = (((X.A k).m : Rat) + 1 - d) / (((X.A k).m : Rat) + 1) := by
  have hm1 : ((X.A k).m : Rat) + 1 ≠ 0 := by have : (0 : Rat) ≤ (X.A k).m := Rat.natCast_nonneg; grind
  unfold x
  cases d with
  | zero =>
    rw [X.h0 k, sum_eq_zero 3 fun l => armW_off _ fun d hd hdm => X.cne hd hdm]
    simp; have := Rat.mul_inv_cancel _ hm1; grind
  | succ e =>
    have hc : ¬ (X.A k).v (e + 1) = X.c := X.cne (by omega) hd
    rw [sum_congr 3 (g := fun l => if l = k then ((X.A k).m - e : Rat) / ((X.A k).m + 1) else 0) fun l => ?_,
      sum_ite_eq]
    · simp only [hc, ite_false]; simp; grind
    · by_cases hl : l = k
      · subst hl; simp [armW_on _ (show e < (X.A l).m by omega)]
      · simp only [hl, ite_false]
        exact armW_off _ fun d' hd' hdm' => X.vne hd' hdm' (by omega) hd (Or.inl hl)

/-- Support of the witness. -/
def T (j : Fin n) : Prop := ∃ k d, d ≤ (X.A k).m ∧ (X.A k).v d = j

theorem x_zero {j : Fin n} (hj : ¬ X.T j) : X.x j = 0 := by
  have hc : j ≠ X.c := fun h => hj ⟨0, 0, Nat.zero_le _, by rw [X.h0, h]⟩
  unfold x
  rw [sum_eq_zero 3 fun l => armW_off _ fun d _ hdm h => hj ⟨l, d, hdm, h⟩]
  simp [hc] <;> grind

/-- **Finite-type witness on a star.** If `∑ mₖ/(mₖ+1) < 2`, i.e. `∑ 1/(mₖ+1) > 1`,
the witness is strict at the centre and the pseudo-fibre cannot exist. -/
theorem T_supp {j : Fin n} (hj : X.T j) : C.u j ≠ 0 := by
  obtain ⟨k, d, hd, rfl⟩ := hj
  cases d with
  | zero => rw [X.h0]; exact (X.Ec k).2.1
  | succ e => exact ((X.A k).edge e (by omega)).2.2.1

theorem mem3 (j : Fin n) : (∃ k, j = (X.A k).v 1) ↔ j ∈ [(X.A 0).v 1, (X.A 1).v 1, (X.A 2).v 1] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, rfl⟩
    match k with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- **Finite-type witness on a star.** `Gx = 0` along the arms and
`(Gx)(c) = ∑ mₖ/(mₖ+1) − 2 = 1 − ∑ 1/(mₖ+1)`; if this is negative the
pseudo-fibre cannot exist. -/
theorem contra (hstrict : ((X.A 0).m : Rat) / ((X.A 0).m + 1) + ((X.A 1).m : Rat) / ((X.A 1).m + 1)
    + ((X.A 2).m : Rat) / ((X.A 2).m + 1) < 2) : False := by
  have hx : ∀ j, C.u j = 0 → X.x j = 0 := fun j hj => X.x_zero fun h => X.T_supp h hj
  have hcT : X.T X.c := ⟨0, 0, Nat.zero_le _, X.h0 0⟩
  have xc : X.x X.c = 1 := by
    rw [← X.h0 0, X.x_val 0 (Nat.zero_le _)]
    have : (0 : Rat) ≤ (X.A 0).m := Rat.natCast_nonneg
    have hm1 : ((X.A 0).m : Rat) + 1 ≠ 0 := by grind
    have := Rat.mul_inv_cancel _ hm1
    simp only [Rat.div_def]; push_cast; grind
  -- `Gx` at the centre
  have app_c : app C.G X.x X.c < 0 := by
    rw [C.app_eq hx (X.T_supp hcT), C.nbsum _ ?nd (fun j => by rw [X.hc j]; exact X.mem3 j), xc]
    · simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      rw [X.x_val 0 (X.hm 0), X.x_val 1 (X.hm 1), X.x_val 2 (X.hm 2)]
      push_cast; grind
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
      refine ⟨⟨X.hd 0 1 (by decide), X.hd 0 2 (by decide)⟩, ?_⟩
      simp [X.hd 1 2 (by decide)]
  -- `Gx` vanishes along each arm
  have app_arm : ∀ k e, e < (X.A k).m → app C.G X.x ((X.A k).v (e + 1)) = 0 := by
    intro k e he
    have hT : X.T ((X.A k).v (e + 1)) := ⟨k, e + 1, he, rfl⟩
    rw [C.app_eq hx (X.T_supp hT)]
    by_cases hleaf : e + 1 = (X.A k).m
    · rw [C.nbsum [(X.A k).v e] (by simp) (fun j => by
        have := X.hL k j; rw [← hleaf] at this; simpa using this)]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      rw [X.x_val k (by omega), X.x_val k (by omega)]
      have hM : ((X.A k).m : Rat) = e + 1 := by rw [← hleaf]; push_cast; rfl
      push_cast; rw [hM]; grind
    · have hne : (X.A k).v e ≠ (X.A k).v (e + 2) := fun h => by
        have := (X.A k).inj _ _ (by omega) (by omega) h; omega
      rw [C.nbsum [(X.A k).v e, (X.A k).v (e + 2)] (by simpa using hne) (fun j => by
        have := (X.A k).inner (e + 1) (by omega) (by omega) j; simpa using this)]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      rw [X.x_val k (by omega), X.x_val k (by omega), X.x_val k (by omega)]
      push_cast; grind
  refine C.closed_witness (T := X.T) (x := X.x) (fun i => X.T_supp) ?cl ?pos (fun i => X.x_zero) ?le hcT app_c
  case cl =>
    rintro i j ⟨k, d, hd, rfl⟩ hE
    cases d with
    | zero =>
      rw [X.h0] at hE; obtain ⟨l, rfl⟩ := (X.hc j).mp hE; exact ⟨l, 1, X.hm l, rfl⟩
    | succ e =>
      rcases (X.A k).leaf_nbr (X.hL k) (by omega) hd hE with h | ⟨_, h⟩
      · exact ⟨k, e, by omega, h.symm⟩
      · exact ⟨k, e + 2, by omega, h.symm⟩
  case pos =>
    rintro i ⟨k, d, hd, rfl⟩; rw [X.x_val k hd]; exact frac_pos hd
  case le =>
    rintro i ⟨k, d, hd, rfl⟩
    cases d with
    | zero => rw [X.h0]; exact Rat.le_of_lt app_c
    | succ e => rw [app_arm k e (by omega)]; exact Rat.le_refl

/-- Relabel the arms. -/
def perm (σ : Fin 3 → Fin 3) (hinj : ∀ a b, σ a = σ b → a = b) (hsurj : ∀ k, ∃ l, σ l = k) : Star C where
  c := X.c
  A := fun k => X.A (σ k)
  h0 := fun k => X.h0 _
  hm := fun k => X.hm _
  hL := fun k => X.hL _
  hc := fun j => by
    rw [X.hc j]
    exact ⟨fun ⟨k, h⟩ => by obtain ⟨l, rfl⟩ := hsurj k; exact ⟨l, h⟩, fun ⟨l, h⟩ => ⟨σ l, h⟩⟩
  hd := fun k l h => X.hd _ _ fun e => h (hinj _ _ e)

-- Close the nodup goals of an embedding.
set_option hygiene false in
macro "star_nodup" X:term : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  repeat' apply And.intro
  all_goals first
    | exact Star.vne $X (by omega) (by omega) (by omega) (by omega) (by decide)
    | exact Star.cne $X (by omega) (by omega)
    | exact fun h => Star.cne $X (by omega) (by omega) h.symm))

-- Close the edge goals of an embedding.
set_option hygiene false in
macro "star_edges" X:term : tactic => `(tactic| (
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  repeat' (rcases he with rfl | he)
  all_goals first
    | exact Star.Ec $X _
    | exact E_symm (Star.Ec $X _)
    | exact (Star.A $X _).edge _ (by omega)
    | exact E_symm ((Star.A $X _).edge _ (by omega))
    | (subst he; first
        | exact Star.Ec $X _
        | exact E_symm (Star.Ec $X _)
        | exact (Star.A $X _).edge _ (by omega)
        | exact E_symm ((Star.A $X _).edge _ (by omega)))))

theorem sorted (h01 : (X.A 0).m ≤ (X.A 1).m) (h12 : (X.A 1).m ≤ (X.A 2).m) : False := by
  have m0 := X.hm 0
  by_cases a2 : 2 ≤ (X.A 0).m
  · -- `Ẽ₆ = (2,2,2)`
    have := X.hm 1; have := X.hm 2
    exact C.embed .E6 [(X.A 0).v 2, (X.A 0).v 1, X.c, (X.A 1).v 1, (X.A 1).v 2, (X.A 2).v 1, (X.A 2).v 2]
      X.c rfl (by star_nodup X) [(0,1), (1,2), (2,3), (3,4), (2,5), (5,6)]
      (kdiag (k := Kodaira.IVstar.rank + 1) Kodaira.IVstar.fibre (by decide))
      (kshape (k := Kodaira.IVstar.rank + 1) Kodaira.IVstar.fibre _ (by decide)) (by star_edges X)
  have e0 : (X.A 0).m = 1 := by omega
  by_cases b1 : (X.A 1).m = 1
  · refine X.contra ?_
    have := frac_lt_one (X.A 2).m
    rw [e0, b1]; push_cast; grind
  by_cases b2 : (X.A 1).m = 2
  · by_cases c5 : 5 ≤ (X.A 2).m
    · -- `Ẽ₈ = (1,2,5)`
      exact C.embed .E8 [(X.A 2).v 5, (X.A 2).v 4, (X.A 2).v 3, (X.A 2).v 2, (X.A 2).v 1, X.c,
          (X.A 1).v 1, (X.A 1).v 2, (X.A 0).v 1]
        X.c rfl (by star_nodup X) [(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (5,8)]
        (kdiag (k := Kodaira.IIstar.rank + 1) Kodaira.IIstar.fibre (by decide))
        (kshape (k := Kodaira.IIstar.rank + 1) Kodaira.IIstar.fibre _ (by decide)) (by star_edges X)
    · refine X.contra ?_
      have : (X.A 2).m = 2 ∨ (X.A 2).m = 3 ∨ (X.A 2).m = 4 := by omega
      rw [e0, b2]
      rcases this with h | h | h <;> rw [h] <;> push_cast <;> grind
  · -- `Ẽ₇ = (1,3,3)`
    exact C.embed .E7 [(X.A 1).v 3, (X.A 1).v 2, (X.A 1).v 1, X.c, (X.A 2).v 1, (X.A 2).v 2,
        (X.A 2).v 3, (X.A 0).v 1]
      X.c rfl (by star_nodup X) [(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (3,7)]
      (kdiag (k := Kodaira.IIIstar.rank + 1) Kodaira.IIIstar.fibre (by decide))
      (kshape (k := Kodaira.IIIstar.rank + 1) Kodaira.IIIstar.fibre _ (by decide)) (by star_edges X)

include X in
/-- A star always yields a contradiction: sort the arms, then embed `Ẽ` or use the witness. -/
theorem elim : False := by
  have go : ∀ a b c : Fin 3, (∀ x y, p3 a b c x = p3 a b c y → x = y) → (∀ k, ∃ l, p3 a b c l = k) →
      (X.A a).m ≤ (X.A b).m → (X.A b).m ≤ (X.A c).m → False :=
    fun a b c hi hs h1 h2 => (X.perm (p3 a b c) hi hs).sorted h1 h2
  by_cases h01 : (X.A 0).m ≤ (X.A 1).m
  · by_cases h12 : (X.A 1).m ≤ (X.A 2).m
    · exact go 0 1 2 (by decide) (by decide) h01 h12
    · by_cases h02 : (X.A 0).m ≤ (X.A 2).m
      · exact go 0 2 1 (by decide) (by decide) h02 (by omega)
      · exact go 2 0 1 (by decide) (by decide) (by omega) h01
  · by_cases h02 : (X.A 0).m ≤ (X.A 2).m
    · exact go 1 0 2 (by decide) (by decide) (by omega) h02
    · by_cases h12 : (X.A 1).m ≤ (X.A 2).m
      · exact go 1 2 0 (by decide) (by decide) h12 (by omega)
      · exact go 2 1 0 (by decide) (by decide) (by omega) (by omega)

end Star

/-! ### Assembly -/

/-- Walk an arm from `c` through its neighbour `a`. -/
theorem arm_from {c a : Fin n} (hE : C.E c a) :
    ∃ Q : Arm C, 1 ≤ Q.m ∧ Q.v 0 = c ∧ Q.v 1 = a ∧ (Q.Leaf ∨ Q.Branch) := by
  let P : Arm C :=
    { m := 1, v := fun i => if i = 0 then c else a
      inj := fun i j hi hj e => by
        by_cases h1 : i = 0 <;> by_cases h2 : j = 0 <;> simp only [h1, h2, ite_true, ite_false] at e
        · omega
        · exact absurd e (E_ne hE)
        · exact absurd e.symm (E_ne hE)
        · omega
      edge := fun i hi => by
        have : i = 0 := by omega
        subst this; exact hE
      inner := fun i h1 h2 => by omega }
  obtain ⟨Q, hm, hv, hend⟩ := C.extend _ P rfl (Nat.le_refl _)
  exact ⟨Q, hm, hv 0 (by simp [P]), hv 1 (by simp [P]), hend⟩

include C in
/-- No pseudo-fibre survives the structural obstructions and the witnesses. -/
theorem elim : False := by
  by_cases hbr : ∃ c a₁ a₂ a₃, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      ∀ j, C.E c j ↔ j = a₁ ∨ j = a₂ ∨ j = a₃
  · -- one branch vertex: three arms, each ending at a leaf
    obtain ⟨c, a₁, a₂, a₃, h12, h13, h23, hc⟩ := hbr
    have E1 := (hc a₁).mpr (Or.inl rfl)
    have E2 := (hc a₂).mpr (Or.inr (Or.inl rfl))
    have E3 := (hc a₃).mpr (Or.inr (Or.inr rfl))
    have leaf : ∀ {a a' a''}, a ≠ a' → a ≠ a'' → a' ≠ a'' →
        (∀ j, C.E c j ↔ j = a ∨ j = a' ∨ j = a'') →
        ∃ Q : Arm C, 1 ≤ Q.m ∧ Q.v 0 = c ∧ Q.v 1 = a ∧ Q.Leaf := by
      intro a a' a'' h1 h2 h3 hc'
      obtain ⟨Q, hm, h0, h1', hend⟩ := C.arm_from ((hc' a).mpr (Or.inl rfl))
      refine ⟨Q, hm, h0, h1', hend.resolve_right fun hb => C.two_branch Q hm h3
        (by rw [h1']; exact fun e => h1 e.symm) (by rw [h1']; exact fun e => h2 e.symm)
        (fun j => by rw [h0, hc' j, h1']) hb⟩
    obtain ⟨Q₁, m₁, z₁, o₁, l₁⟩ := leaf h12 h13 h23 hc
    obtain ⟨Q₂, m₂, z₂, o₂, l₂⟩ := leaf (fun e => h12 e.symm) h23 h13 (fun j => by rw [hc j]; grind)
    obtain ⟨Q₃, m₃, z₃, o₃, l₃⟩ := leaf (fun e => h13 e.symm) (fun e => h23 e.symm) h12
      (fun j => by rw [hc j]; grind)
    let A : Fin 3 → Arm C := fun k => if k = 0 then Q₁ else if k = 1 then Q₂ else Q₃
    have Ak : ∀ P : Arm C → Prop, P Q₁ → P Q₂ → P Q₃ → ∀ k, P (A k) := fun P p1 p2 p3 k => by
      simp only [A]; split
      · exact p1
      · split
        · exact p2
        · exact p3
    have A1 : ∀ k, (A k).v 1 = if k = 0 then a₁ else if k = 1 then a₂ else a₃ := fun k => by
      simp only [A]; split
      · exact o₁
      · split
        · exact o₂
        · exact o₃
    refine Star.elim (C := C)
      { c := c, A := A
        h0 := Ak (fun Q => Q.v 0 = c) z₁ z₂ z₃
        hm := Ak (fun Q => 1 ≤ Q.m) m₁ m₂ m₃
        hL := Ak (fun Q => Q.Leaf) l₁ l₂ l₃
        hc := fun j => by
          rw [hc j]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, by rw [A1]; rfl⟩
            · exact ⟨1, by rw [A1]; rfl⟩
            · exact ⟨2, by rw [A1]; rfl⟩
          · rintro ⟨k, rfl⟩
            rw [A1]
            match k with
            | 0 => exact Or.inl rfl
            | 1 => exact Or.inr (Or.inl rfl)
            | 2 => exact Or.inr (Or.inr rfl)
        hd := fun k l hkl => by
          rw [A1, A1]
          match k, l with
          | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hkl
          | 0, 1 => exact h12
          | 0, 2 => exact h13
          | 1, 0 => exact fun e => h12 e.symm
          | 1, 2 => exact h23
          | 2, 0 => exact fun e => h13 e.symm
          | 2, 1 => exact fun e => h23 e.symm }
  · -- no branch vertex: `x = 𝟙_S`, strict at a vertex of degree `≤ 1`
    have deg : ∀ i, (∀ j, ¬ C.E i j) ∨ (∃ a, ∀ j, C.E i j ↔ j = a) ∨
        (∃ a b, a ≠ b ∧ ∀ j, C.E i j ↔ j = a ∨ j = b) := fun i => by
      rcases C.nbhd i with h | h | h | ⟨a, b, c, hab, hac, hbc, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd ⟨i, a, b, c, hab, hac, hbc, h⟩ hbr
    -- a support vertex of degree `≤ 1`
    obtain ⟨i₀, hi₀, hdeg⟩ : ∃ i₀, C.u i₀ ≠ 0 ∧ ((∀ j, ¬ C.E i₀ j) ∨ (∃ a, ∀ j, C.E i₀ j ↔ j = a)) := by
      obtain ⟨v, hv⟩ := C.hu.1
      rcases deg v with h | h | ⟨a, b, _, h⟩
      · exact ⟨v, hv, Or.inl h⟩
      · exact ⟨v, hv, Or.inr h⟩
      · obtain ⟨Q, hm, _, _, hend⟩ := C.arm_from ((h a).mpr (Or.inl rfl))
        rcases hend with hl | ⟨b₁, b₂, hb, hb1, hb2, hb'⟩
        · exact ⟨Q.v Q.m, (Q.edge (Q.m - 1) (by omega)).2.2.1 |> fun h => by
            rwa [show Q.m - 1 + 1 = Q.m by omega] at h, Or.inr ⟨_, hl⟩⟩
        · exact absurd ⟨Q.v Q.m, _, b₁, b₂, fun e => hb1 e.symm, fun e => hb2 e.symm, hb, hb'⟩ hbr
    let x : Vec n := fun j => if C.u j ≠ 0 then 1 else 0
    have hx : ∀ j, C.u j = 0 → x j = 0 := fun j h => by simp [x, h]
    have happ : ∀ i, C.u i ≠ 0 → app C.G x i =
        -2 + sum n (fun j => if C.E i j then 1 else 0) := fun i hi => by
      rw [C.app_eq hx hi]
      have : x i = 1 := by simp [x, hi]
      rw [this, sum_congr n fun j => show (if C.E i j then x j else 0) = (if C.E i j then 1 else 0) by
        by_cases h : C.E i j
        · simp [h, x, h.2.2.1]
        · simp [h]]
      grind
    have val : ∀ i, C.u i ≠ 0 → app C.G x i ≤ 0 ∧
        (((∀ j, ¬ C.E i j) ∨ (∃ a, ∀ j, C.E i j ↔ j = a)) → app C.G x i < 0) := fun i hi => by
      rw [happ i hi]
      rcases deg i with h | ⟨a, h⟩ | ⟨a, b, hab, h⟩
      · rw [C.nbsum [] (by simp) (by simpa using h)]; simp; grind
      · rw [C.nbsum [a] (by simp) (by simpa using h)]; simp; grind
      · rw [C.nbsum [a, b] (by simpa using hab) (by simpa using h)]
        refine ⟨by simp; grind, fun h' => ?_⟩
        have hEa := (h a).mpr (Or.inl rfl); have hEb := (h b).mpr (Or.inr rfl)
        rcases h' with h' | ⟨c, h'⟩
        · exact absurd hEa (h' a)
        · exact absurd (((h' a).mp hEa).trans ((h' b).mp hEb).symm) hab
    exact C.closed_witness (T := fun j => C.u j ≠ 0) (x := x) (fun _ h => h)
      (fun _ _ _ h => h.2.2.1) (fun i hi => by simp [x, hi]; decide) (fun i hi => by simp [x]; grind)
      (fun i hi => (val i hi).1) hi₀ ((val i₀ hi₀).2 hdeg)

end Setup

/-- **`PseudoFibre.ContainsAffine` holds.** Every pseudo-fibre on an integral
configuration of (−2)-curves contains an affine Kodaira configuration. -/
theorem pseudoFibre_containsAffine : PseudoFibre.ContainsAffine :=
  fun G hZ hS hd hO u hu => Classical.byContradiction fun hna =>
    Setup.elim ⟨G, u, hZ, hS, hd, hO, hu, hna⟩

/-- **`ADE.Combinatorial` holds.** -/
theorem ade_combinatorial : ADE.Combinatorial :=
  ADE.combinatorial_of_pseudoFibre pseudoFibre_containsAffine

/-- **Classification.** An integral (−2)-configuration is negative definite iff
it dominates no affine diagram. No connectivity is needed. -/
theorem negDef_iff_not_containsAffine {n : Nat} {G : Mat n} (hZ : Integral G) (hS : Symm G)
    (hd : ∀ i, G i i = -2) (hO : OffDiagNonneg G) : NegDef G ↔ ¬ ContainsAffine G :=
  ⟨fun hG ⟨t, _, hφ, hdom⟩ => negDef_avoids_affine hG t hφ hdom,
   fun hna => (negDef_iff_no_pseudoFibre hZ hS hd hO).mpr fun ⟨u, hu⟩ =>
     hna (pseudoFibre_containsAffine G hZ hS hd hO u hu)⟩

end WitnessProof
end SpecZNeg2
