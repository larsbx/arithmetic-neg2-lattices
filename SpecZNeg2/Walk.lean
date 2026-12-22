import SpecZNeg2.Search
/-!
# Walking the support graph

* `d4`: a support vertex with four support-neighbours dominates `D̃₄`.
* `walk`: starting from an edge, follow degree-2 vertices. Either a cycle (hence
  an affine `Ãₘ`) or `D̃₄` is found, or the walk stops at a leaf or at a vertex of
  degree exactly 3.
* `growth`: along an arm ending in a leaf, the pseudo-fibre grows at least
  linearly: `(p+1) u(w₁) ≤ p u(w₀)`.
* `findBranch`: a pseudo-fibre with no affine configuration has a vertex of
  degree exactly 3, because a leaf-to-leaf arm contradicts `growth`.
-/
namespace SpecZNeg2
namespace Setup

variable {n : Nat} {σ : Setup n}

/-- Close goals of the form `x = y` (after `Fin.ext`) given pairwise distinctness. -/
macro "distinct_close" : tactic => `(tactic|
  first | omega | contradiction | (have := Eq.symm ‹_ = _›; contradiction))

/-- A vertex with four distinct support-neighbours dominates `D̃₄`. -/
theorem d4 {v a b c d : Fin n} (hv : σ.u v ≠ 0)
    (ha : a ∈ σ.nbrs v) (hb : b ∈ σ.nbrs v) (hc : c ∈ σ.nbrs v) (hd : d ∈ σ.nbrs v)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ContainsAffine σ.G := by
  have hva : a ≠ v := (mem_nbrs.mp ha).1
  have hvb : b ≠ v := (mem_nbrs.mp hb).1
  have hvc : c ≠ v := (mem_nbrs.mp hc).1
  have hvd : d ≠ v := (mem_nbrs.mp hd).1
  let φ : Fin 5 → Fin n := fun x =>
    if x.val = 0 then a else if x.val = 1 then v else if x.val = 2 then b
    else if x.val = 3 then c else d
  have hinj : ∀ x y, φ x = φ y → x = y := by
    intro x y h; apply Fin.ext; have := x.isLt; have := y.isLt
    revert h; simp only [φ]
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      (try split) <;> (try split) <;> intro h <;> distinct_close
  have hedge : ∀ x y : Fin 5, (x.val, y.val) ∈ [(0,1),(1,2),(1,3),(1,4)] → σ.E (φ x) (φ y) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact E_symm (E_of_mem hv ha)
    · exact E_of_mem hv hb
    · exact E_of_mem hv hc
    · exact E_of_mem hv hd
  exact ⟨.D 4 (by decide), φ, hinj, dom_edges _ φ hinj (by decide) hedge⟩

/-! ### Paths -/

structure Path (σ : Setup n) where
  len : Nat
  w : Nat → Fin n
  inj : ∀ i j, i ≤ len → j ≤ len → w i = w j → i = j
  adj : ∀ i, i < len → σ.E (w i) (w (i+1))
  int : ∀ i, 1 ≤ i → i < len → 2 * σ.U (w i) ≤ σ.U (w (i-1)) + σ.U (w (i+1))

/-- The one-edge path `[b, a]`. -/
def Path.edge (b a : Fin n) (h : σ.E b a) : Path σ where
  len := 1
  w := fun i => if i = 0 then b else a
  inj := fun i j hi hj he => by
    by_cases h0 : i = 0 <;> by_cases h1 : j = 0
    · omega
    · simp only [h0, h1, ite_true, ite_false] at he; exact absurd he h.1
    · simp only [h0, h1, ite_true, ite_false] at he; exact absurd he.symm h.1
    · omega
  adj := fun i hi => by rw [show i = 0 by omega]; simpa using h
  int := fun i h1 h2 => by omega

/-- Extend a path by a fresh vertex. -/
def Path.ext (P : Path σ) (x : Fin n) (hnew : ∀ j, j ≤ P.len → P.w j ≠ x)
    (hE : σ.E (P.w P.len) x)
    (hint : 1 ≤ P.len → 2 * σ.U (P.w P.len) ≤ σ.U (P.w (P.len - 1)) + σ.U x) : Path σ where
  len := P.len + 1
  w := fun i => if i = P.len + 1 then x else P.w i
  inj := fun i j hi hj he => by
    by_cases h1 : i = P.len + 1 <;> by_cases h2 : j = P.len + 1 <;> simp only [h1, h2, ite_true, ite_false] at he
    · omega
    · exact absurd he.symm (hnew j (by omega))
    · exact absurd he (hnew i (by omega))
    · exact P.inj i j (by omega) (by omega) he
  adj := fun i hi => by
    by_cases h : i = P.len
    · subst h; simp only [show ¬ P.len = P.len + 1 by omega, ite_false, ite_true]; exact hE
    · simp only [show ¬ i = P.len + 1 by omega, show ¬ i + 1 = P.len + 1 by omega, ite_false]
      exact P.adj i (by omega)
  int := fun i h1 h2 => by
    by_cases h : i = P.len
    · subst h
      simp only [show ¬ P.len = P.len + 1 by omega, show ¬ P.len - 1 = P.len + 1 by omega,
        ite_false, ite_true]
      exact hint h1
    · simp only [show ¬ i = P.len + 1 by omega, show ¬ i - 1 = P.len + 1 by omega,
        show ¬ i + 1 = P.len + 1 by omega, ite_false]
      exact P.int i h1 (by omega)

theorem Path.ext_w_lt (P : Path σ) {x hnew hE hint} (i : Nat) (hi : i ≤ P.len) :
    (P.ext x hnew hE hint).w i = P.w i := by
  simp [Path.ext, show ¬ i = P.len + 1 by omega]

theorem Path.end_E (P : Path σ) (h : 1 ≤ P.len) : σ.E (P.w (P.len - 1)) (P.w P.len) := by
  have := P.adj (P.len - 1) (by omega); rwa [show P.len - 1 + 1 = P.len by omega] at this

/-! ### The walk -/

theorem two_choice {a b p : Fin n} (hab : a ≠ b) (hp : p ∈ [a, b]) :
    ∃ x, x ∈ [a, b] ∧ x ≠ p ∧ σ.U a + σ.U b = σ.U p + σ.U x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨b, by simp, fun e => hab e.symm, rfl⟩
  · exact ⟨a, by simp, hab, by grind⟩

/-- Ends of a walk: a leaf, or a vertex of degree exactly 3. -/
def Ends (P : Path σ) : Prop :=
  σ.nbrs (P.w P.len) = [P.w (P.len - 1)] ∨ ∃ x y z, σ.nbrs (P.w P.len) = [x, y, z]

theorem walk : ∀ fuel (P : Path σ), 1 ≤ P.len → n ≤ P.len + fuel →
    ContainsAffine σ.G ∨ ∃ P' : Path σ, 1 ≤ P'.len ∧ P'.w 0 = P.w 0 ∧ P'.w 1 = P.w 1 ∧ Ends P'
  | 0, P, _, hf => absurd (path_bound P.w P.len P.inj) (by omega)
  | fuel+1, P, h1, hf => by
    have hE := P.end_E h1
    have hv : σ.u (P.w P.len) ≠ 0 := hE.2.2.1
    have hprev : P.w (P.len - 1) ∈ σ.nbrs (P.w P.len) := mem_of_E (E_symm hE)
    have hnd := nbrs_nodup (σ := σ) (P.w P.len)
    have h2 := two_le (σ := σ) hv
    generalize hL : σ.nbrs (P.w P.len) = L at hprev hnd h2
    match L, hprev, hnd, h2 with
    | [], hp, _, _ => exact absurd hp List.not_mem_nil
    | [a], hp, _, _ =>
      right
      have : a = P.w (P.len - 1) := (List.mem_singleton.mp hp).symm
      exact ⟨P, h1, rfl, rfl, Or.inl (by rw [hL, this])⟩
    | [a, b], hp, hnd, h2 =>
      have hab : a ≠ b := by simp [List.nodup_cons] at hnd; exact hnd
      obtain ⟨x, hx, hxp, hsum⟩ := two_choice (σ := σ) hab hp
      have hxE : σ.E (P.w P.len) x := E_of_mem hv (by rw [hL]; exact hx)
      have hxint : 2 * σ.U (P.w P.len) ≤ σ.U (P.w (P.len - 1)) + σ.U x := by
        rw [lsum_two] at h2; grind
      by_cases hin : ∃ j, j ≤ P.len ∧ P.w j = x
      · left
        obtain ⟨j, hj, hjx⟩ := hin
        let f : Nat → Fin n := fun i => if i = P.len + 1 then x else P.w i
        have hf : ∀ i, i ≤ P.len → f i = P.w i := fun i hi => by
          simp [f, show ¬ i = P.len + 1 by omega]
        rcases nb (σ := σ) f (P.len + 1)
          (fun i hi => by
            by_cases h : i = P.len
            · subst h; rw [hf _ (by omega)]; simpa [f] using hxE
            · rw [hf _ (by omega), hf _ (by omega)]; exact P.adj i (by omega))
          (fun i hi => by
            by_cases h : i + 2 = P.len + 1
            · have e1 : f (i+2) = x := by simp [f, h]
              have e2 : f i = P.w (P.len - 1) := by rw [hf i (by omega), show i = P.len - 1 by omega]
              rw [e1, e2]; exact hxp
            · rw [hf _ (by omega), hf _ (by omega)]
              exact fun e => absurd (P.inj _ _ (by omega) (by omega) e) (by omega)) with h | hinj
        · exact h
        · exact absurd (hinj j (P.len + 1) (by omega) (Nat.le_refl _)
            (by rw [hf j hj]; simp [f]; exact hjx)) (by omega)
      · have hnew : ∀ j, j ≤ P.len → P.w j ≠ x := fun j hj e => hin ⟨j, hj, e⟩
        let P' := P.ext x hnew hxE (fun _ => hxint)
        rcases walk fuel P' (by show 1 ≤ P.len + 1; omega) (by show n ≤ P.len + 1 + fuel; omega)
          with h | ⟨Q, hQ1, hQ0, hQ1', hQe⟩
        · exact Or.inl h
        · right
          refine ⟨Q, hQ1, ?_, ?_, hQe⟩
          · rw [hQ0]; exact P.ext_w_lt 0 (by omega)
          · rw [hQ1']; exact P.ext_w_lt 1 h1
    | [a, b, c], _, _, _ => exact Or.inr ⟨P, h1, rfl, rfl, Or.inr ⟨a, b, c, hL⟩⟩
    | a :: b :: c :: d :: _, _, hnd, _ =>
      left
      have hmem : ∀ y, y ∈ a :: b :: c :: d :: _ → y ∈ σ.nbrs (P.w P.len) := fun y h => by rw [hL]; exact h
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact d4 hv (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) (hmem d (by simp))
        hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.2.1.1 hnd.2.1.2.1 hnd.2.2.1.1

/-! ### Growth along an arm -/

theorem growth (w : Nat → Fin n) (p : Nat) (hp : 1 ≤ p)
    (int : ∀ i, 1 ≤ i → i < p → 2 * σ.U (w i) ≤ σ.U (w (i-1)) + σ.U (w (i+1)))
    (leaf : 2 * σ.U (w p) ≤ σ.U (w (p-1))) :
    ((p : Rat) + 1) * σ.U (w 1) ≤ (p : Rat) * σ.U (w 0) := by
  have claim : ∀ m, m < p →
      ((m : Rat) + 2) * σ.U (w (p - m)) ≤ ((m : Rat) + 1) * σ.U (w (p - m - 1)) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.sub_zero]; grind
    | succ m ih =>
      intro hm
      have IH := ih (by omega)
      have ci := int (p - (m+1)) (by omega) (by omega)
      rw [show p - (m+1) + 1 = p - m by omega, show p - (m+1) - 1 = p - (m+1) - 1 from rfl] at ci
      rw [show p - m - 1 = p - (m+1) by omega] at IH
      have hm2 : (0 : Rat) ≤ (m : Rat) + 2 := by
        have := Rat.natCast_nonneg (a := m); grind
      have := Rat.mul_le_mul_of_nonneg_left ci hm2
      have e : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [e]
      grind
  have := claim (p - 1) (by omega)
  rw [show p - (p - 1) - 1 = 0 by omega, show p - (p - 1) = 1 by omega] at this
  have e : ((p - 1 : Nat) : Rat) = (p : Rat) - 1 := by
    have : p = (p - 1) + 1 := by omega
    conv => rhs; rw [this]
    simp [Rat.natCast_add]; grind
  rw [e] at this; grind

theorem end_leaf_ineq (P : Path σ) (h1 : 1 ≤ P.len)
    (hL : σ.nbrs (P.w P.len) = [P.w (P.len - 1)]) :
    2 * σ.U (P.w P.len) ≤ σ.U (P.w (P.len - 1)) := by
  have := two_le (σ := σ) (P.end_E h1).2.2.1; rw [hL, lsum_one] at this; exact this

theorem path_growth (P : Path σ) (h1 : 1 ≤ P.len)
    (hL : σ.nbrs (P.w P.len) = [P.w (P.len - 1)]) :
    ((P.len : Rat) + 1) * σ.U (P.w 1) ≤ (P.len : Rat) * σ.U (P.w 0) :=
  growth P.w P.len h1 P.int (end_leaf_ineq P h1 hL)

/-! ### Finding a vertex of degree 3 -/

def HasBranch (σ : Setup n) : Prop := ∃ b x y z, σ.u b ≠ 0 ∧ σ.nbrs b = [x, y, z]

theorem branch_of_end (P : Path σ) (h1 : 1 ≤ P.len) (h : ∃ x y z, σ.nbrs (P.w P.len) = [x, y, z]) :
    HasBranch σ :=
  let ⟨x, y, z, hL⟩ := h; ⟨P.w P.len, x, y, z, (P.end_E h1).2.2.1, hL⟩

theorem leafWalk {ℓ a : Fin n} (hℓ : σ.u ℓ ≠ 0) (hL : σ.nbrs ℓ = [a]) :
    ContainsAffine σ.G ∨ HasBranch σ := by
  have hE : σ.E ℓ a := E_of_mem hℓ (by rw [hL]; simp)
  rcases walk n (Path.edge ℓ a hE) (by show 1 ≤ 1; omega) (by show n ≤ 1 + n; omega)
    with h | ⟨P, h1, h0, h1', he⟩
  · exact Or.inl h
  rcases he with hleaf | hbr
  · exfalso
    have g := path_growth P h1 hleaf
    have e0 : P.w 0 = ℓ := by rw [h0]; rfl
    have e1 : P.w 1 = a := by rw [h1']; rfl
    rw [e0, e1] at g
    have hl := two_le (σ := σ) hℓ; rw [hL, lsum_one] at hl
    have hpos := U_pos (σ := σ) hℓ
    have hp0 : (0 : Rat) ≤ (P.len : Rat) := Rat.natCast_nonneg
    have m1 := Rat.mul_le_mul_of_nonneg_left hl (by grind : (0 : Rat) ≤ (P.len : Rat) + 1)
    have m2 := Rat.mul_nonneg hp0 (Rat.le_of_lt hpos)
    grind
  · exact Or.inr (branch_of_end P h1 hbr)

theorem findBranch {s : Fin n} (hs : σ.u s ≠ 0) : ContainsAffine σ.G ∨ HasBranch σ := by
  have h2 := two_le (σ := σ) hs
  have hnd := nbrs_nodup (σ := σ) s
  generalize hL : σ.nbrs s = L at h2 hnd
  match L, h2, hnd with
  | [], h2, _ => exfalso; have := U_pos (σ := σ) hs; simp [lsum] at h2; grind
  | [a], _, _ => exact leafWalk hs hL
  | [a, b], _, _ =>
    have hE : σ.E s a := E_of_mem hs (by rw [hL]; simp)
    rcases walk n (Path.edge s a hE) (by show 1 ≤ 1; omega) (by show n ≤ 1 + n; omega)
      with h | ⟨P, h1, _, _, he⟩
    · exact Or.inl h
    rcases he with hleaf | hbr
    · exact leafWalk (P.end_E h1).2.2.1 hleaf
    · exact Or.inr (branch_of_end P h1 hbr)
  | [a, b, c], _, _ => exact Or.inr ⟨s, a, b, c, hs, hL⟩
  | a :: b :: c :: d :: _, _, hnd =>
    left
    have hmem : ∀ y, y ∈ a :: b :: c :: d :: _ → y ∈ σ.nbrs s := fun y h => by rw [hL]; exact h
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact d4 hs (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp)) (hmem d (by simp))
      hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.2.1.1 hnd.2.1.2.1 hnd.2.2.1.1

end Setup
end SpecZNeg2
