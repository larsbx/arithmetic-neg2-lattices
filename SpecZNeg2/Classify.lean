import SpecZNeg2.Estar
/-!
# Every pseudo-fibre contains an affine configuration

This closes `PseudoFibre.ContainsAffine`, and with it `ADE.Combinatorial` and the
classification: an integral, connected (−2)-configuration is negative definite iff
it contains no affine Kodaira configuration.
-/
namespace SpecZNeg2
namespace Setup

variable {n : Nat} {σ : Setup n}

/-- Two arms with a common centre and different first steps are disjoint, or a
cycle is found. -/
theorem arms_disj (A B : Path σ) (hA : 1 ≤ A.len) (hB : 1 ≤ B.len)
    (h0 : A.w 0 = B.w 0) (h1 : A.w 1 ≠ B.w 1) : ContainsAffine σ.G ∨ Disj A B := by
  let g : Nat → Fin n := fun t => if t ≤ A.len then A.w (A.len - t) else B.w (t - A.len)
  have gA : ∀ t, t ≤ A.len → g t = A.w (A.len - t) := fun t h => by simp [g, h]
  have gB : ∀ t, A.len ≤ t → g t = B.w (t - A.len) := fun t h => by
    by_cases h' : t = A.len
    · subst h'; simp [g, h0]
    · simp [g, show ¬ t ≤ A.len by omega]
  rcases nb (σ := σ) g (A.len + B.len)
    (fun t ht => by
      by_cases h : t < A.len
      · rw [gA t (by omega), gA (t+1) (by omega)]
        have := A.adj (A.len - (t+1)) (by omega)
        rw [show A.len - (t+1) + 1 = A.len - t by omega] at this; exact E_symm this
      · rw [gB t (by omega), gB (t+1) (by omega), show t + 1 - A.len = t - A.len + 1 by omega]
        exact B.adj (t - A.len) (by omega))
    (fun t ht => by
      by_cases h : t + 2 ≤ A.len
      · rw [gA _ h, gA t (by omega)]
        exact fun e => absurd (A.inj _ _ (by omega) (by omega) e) (by omega)
      by_cases h' : A.len ≤ t
      · rw [gB _ (by omega), gB t h']
        exact fun e => absurd (B.inj _ _ (by omega) (by omega) e) (by omega)
      · rw [gB _ (by omega), gA t (by omega), show t + 2 - A.len = 1 by omega,
          show A.len - t = 1 by omega]
        exact fun e => h1 e.symm)
    with h | hinj
  · exact Or.inl h
  · right
    intro d d' hd hd' e
    have := hinj (A.len - d) (A.len + d') (by omega) (by omega)
      (by rw [gA _ (by omega), gB _ (by omega), show A.len - (A.len - d) = d by omega,
            show A.len + d' - A.len = d' by omega]; exact e)
    omega

/-- Arm lengths with `∑ 1/(p+1) > 1`, one of them `1`, are impossible. -/
theorem small_false {Ub Ua Ub' Uc : Rat} {pb pc : Nat} (hpos : 0 < Ub)
    (ga : 2 * Ua ≤ Ub) (gb : ((pb : Rat) + 1) * Ub' ≤ (pb : Rat) * Ub)
    (gc : ((pc : Rat) + 1) * Uc ≤ (pc : Rat) * Ub) (hs : 2 * Ub ≤ Ua + Ub' + Uc)
    (hc1 : 1 ≤ pc) (hb1 : 1 ≤ pb)
    (h : pb = 1 ∨ pc = 1 ∨ (pb = 2 ∧ pc ≤ 4) ∨ (pc = 2 ∧ pb ≤ 4)) : False := by
  have one : ∀ {Ub' Uc : Rat} {pb pc : Nat}, ((pb : Rat) + 1) * Ub' ≤ (pb : Rat) * Ub →
      ((pc : Rat) + 1) * Uc ≤ (pc : Rat) * Ub → 2 * Ub ≤ Ua + Ub' + Uc → pb = 1 → False := by
    intro Ub' Uc pb pc gb gc hs hp
    subst hp
    have gb' : 2 * Ub' ≤ Ub := by simp at gb; grind
    have hle : Ub ≤ Uc := by grind
    have hp0 : (0 : Rat) ≤ (pc : Rat) := Rat.natCast_nonneg
    have m := Rat.mul_le_mul_of_nonneg_left hle (by grind : (0 : Rat) ≤ (pc : Rat) + 1)
    grind
  rcases h with h | h | ⟨h2, h4⟩ | ⟨h2, h4⟩
  · exact one gb gc hs h
  · exact one gc gb (by grind) h
  · subst h2
    have gb' : 3 * Ub' ≤ 2 * Ub := by simp at gb; grind
    rcases (by omega : pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4) with rfl | rfl | rfl | rfl
    · exact one gc gb (by grind) rfl
    all_goals simp at gc; grind
  · subst h2
    have gc' : 3 * Uc ≤ 2 * Ub := by simp at gc; grind
    rcases (by omega : pb = 1 ∨ pb = 2 ∨ pb = 3 ∨ pb = 4) with rfl | rfl | rfl | rfl
    · exact one gb gc hs rfl
    all_goals simp at gb; grind

/-- Three disjoint leaf arms, the first of length 1. -/
theorem one_short (A B C : Path σ) (hAB0 : A.w 0 = B.w 0) (hAC0 : A.w 0 = C.w 0)
    (dAB : Disj A B) (dAC : Disj A C) (dBC : Disj B C)
    (hA : A.len = 1) (hB1 : 1 ≤ B.len) (hC1 : 1 ≤ C.len) (hpos : 0 < σ.U (A.w 0))
    (gA : ((A.len : Rat) + 1) * σ.U (A.w 1) ≤ (A.len : Rat) * σ.U (A.w 0))
    (gB : ((B.len : Rat) + 1) * σ.U (B.w 1) ≤ (B.len : Rat) * σ.U (B.w 0))
    (gC : ((C.len : Rat) + 1) * σ.U (C.w 1) ≤ (C.len : Rat) * σ.U (C.w 0))
    (hs : 2 * σ.U (A.w 0) ≤ σ.U (A.w 1) + σ.U (B.w 1) + σ.U (C.w 1)) : ContainsAffine σ.G := by
  by_cases h7 : 3 ≤ B.len ∧ 3 ≤ C.len
  · exact e7_found A B C hAB0 hAC0 dAB dAC dBC (by omega) h7.1 h7.2
  by_cases h8 : B.len = 2 ∧ 5 ≤ C.len
  · exact e8_found A B C hAB0 hAC0 dAB dAC dBC (by omega) (by omega) h8.2
  by_cases h8' : C.len = 2 ∧ 5 ≤ B.len
  · exact e8_found A C B hAC0 hAB0 dAC dAB dBC.symm (by omega) (by omega) h8'.2
  exfalso
  rw [hA] at gA
  have ga : 2 * σ.U (A.w 1) ≤ σ.U (A.w 0) := by simp at gA; grind
  rw [← hAB0] at gB; rw [← hAC0] at gC
  exact small_false hpos ga gB gC hs hC1 hB1 (by omega)

/-- A vertex of degree exactly 3 forces an affine configuration. -/
theorem branch_affine {b x0 x1 x2 : Fin n} (hb : σ.u b ≠ 0) (hL : σ.nbrs b = [x0, x1, x2]) :
    ContainsAffine σ.G := by
  have hnd : [x0, x1, x2].Nodup := hL ▸ nbrs_nodup b
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h01, h02⟩, h12, -⟩ := hnd
  have mem : ∀ y, y ∈ [x0, x1, x2] → y ∈ σ.nbrs b := fun y h => by rw [hL]; exact h
  have m0 := mem x0 (by simp); have m1 := mem x1 (by simp); have m2 := mem x2 (by simp)
  have armOf : ∀ {x y z : Fin n}, x ∈ σ.nbrs b → y ∈ σ.nbrs b → z ∈ σ.nbrs b →
      y ≠ z → y ≠ x → z ≠ x →
      ContainsAffine σ.G ∨ ∃ P : Path σ, 1 ≤ P.len ∧ P.w 0 = b ∧ P.w 1 = x ∧
        σ.nbrs (P.w P.len) = [P.w (P.len - 1)] := by
    intro x y z hx hy hz hyz hyx hzx
    rcases walk n (Path.edge b x (E_of_mem hb hx)) (by show 1 ≤ 1; omega)
      (by show n ≤ 1 + n; omega) with h | ⟨P, h1, h0, h1', he⟩
    · exact Or.inl h
    have e0 : P.w 0 = b := by rw [h0]; rfl
    have e1 : P.w 1 = x := by rw [h1']; rfl
    rcases he with hleaf | ⟨c1, c2, c3, hend⟩
    · exact Or.inr ⟨P, h1, e0, e1, hleaf⟩
    · exact Or.inl (dtilde_found P h1 (by rw [e0]; exact hy) (by rw [e0]; exact hz) hyz
        (by rw [e1]; exact hyx) (by rw [e1]; exact hzx) hend)
  rcases armOf m0 m1 m2 h12 (Ne.symm h01) (Ne.symm h02) with h | ⟨A, hA1, hA0, hAx, hAl⟩; · exact h
  rcases armOf m1 m0 m2 h02 h01 (Ne.symm h12) with h | ⟨B, hB1, hB0, hBx, hBl⟩; · exact h
  rcases armOf m2 m0 m1 h01 h02 h12 with h | ⟨C, hC1, hC0, hCx, hCl⟩; · exact h
  rcases arms_disj A B hA1 hB1 (by rw [hA0, hB0]) (by rw [hAx, hBx]; exact h01) with h | dAB; · exact h
  rcases arms_disj A C hA1 hC1 (by rw [hA0, hC0]) (by rw [hAx, hCx]; exact h02) with h | dAC; · exact h
  rcases arms_disj B C hB1 hC1 (by rw [hB0, hC0]) (by rw [hBx, hCx]; exact h12) with h | dBC; · exact h
  have gA := path_growth A hA1 hAl
  have gB := path_growth B hB1 hBl
  have gC := path_growth C hC1 hCl
  have hs := two_le (σ := σ) hb
  rw [hL, lsum_three] at hs
  have hpos := U_pos (σ := σ) hb
  have AB0 : A.w 0 = B.w 0 := by rw [hA0, hB0]
  have AC0 : A.w 0 = C.w 0 := by rw [hA0, hC0]
  have BC0 : B.w 0 = C.w 0 := by rw [hB0, hC0]
  by_cases h6 : 2 ≤ A.len ∧ 2 ≤ B.len ∧ 2 ≤ C.len
  · exact e6_found A B C AB0 AC0 dAB dAC dBC h6.1 h6.2.1 h6.2.2
  by_cases hA : A.len = 1
  · exact one_short A B C AB0 AC0 dAB dAC dBC hA hB1 hC1 (by rw [hA0]; exact hpos) gA gB gC
      (by rw [hA0, hAx, hBx, hCx]; exact hs)
  by_cases hB : B.len = 1
  · exact one_short B A C AB0.symm BC0 dAB.symm dBC dAC hB hA1 hC1 (by rw [hB0]; exact hpos)
      gB gA gC (by rw [hB0, hAx, hBx, hCx]; grind)
  · have hC : C.len = 1 := by omega
    exact one_short C A B AC0.symm BC0.symm dAC.symm dBC.symm dAB hC hA1 hB1
      (by rw [hC0]; exact hpos) gC gA gB (by rw [hC0, hAx, hBx, hCx]; grind)

end Setup

/-! ### The theorem -/

/-- An intersection number `≥ 2` dominates `Ã₁`. -/
theorem a1_found {n : Nat} {G : Mat n} (hS : Symm G) (hd : ∀ i, G i i = -2) {i j : Fin n}
    (hij : i ≠ j) (hg : 2 ≤ G i j) : ContainsAffine G := by
  let φ : Fin (Kodaira.III.rank + 1) → Fin n := fun x => if x.val = 0 then i else j
  have hinj : ∀ a b, φ a = φ b → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    have ha' : a < 2 := ha; have hb' : b < 2 := hb
    apply Fin.ext; show a = b
    simp only [φ] at h
    by_cases h0 : a = 0 <;> by_cases h1 : b = 0 <;> simp only [h0, h1, ite_true, ite_false] at h
    · omega
    · exact absurd h hij
    · exact absurd h.symm hij
    · omega
  have hent : ∀ x y : Fin (Kodaira.III.rank + 1),
      Kodaira.III.fibre x y = if x = y then -2 else 2 := by decide
  have dom : ∀ x y, (Kodaira.III.fibre).toRat x y ≤ G (φ x) (φ y) := by
    intro x y
    show ((Kodaira.III.fibre x y : Int) : Rat) ≤ G (φ x) (φ y)
    rw [hent x y]
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, hd]; decide
    · simp only [hxy, ite_false]
      obtain ⟨a, ha⟩ := x; obtain ⟨b, hb⟩ := y
      have ha' : a < 2 := ha; have hb' : b < 2 := hb
      have hab : a ≠ b := fun e => hxy (Fin.ext e)
      rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [φ]; simpa using hg
      · simp only [φ]; rw [hS]; simpa using hg
  exact ⟨.A 1 (by decide), φ, hinj, dom⟩

/-- **Every pseudo-fibre on an integral configuration of (−2)-curves contains an
affine Kodaira configuration.** -/
theorem pseudoFibre_containsAffine : PseudoFibre.ContainsAffine := by
  intro n G hZ hS hd hO u hu
  by_cases h2 : ∃ i j, i ≠ j ∧ 2 ≤ G i j
  · obtain ⟨i, j, hij, hg⟩ := h2
    exact a1_found hS hd hij hg
  · have e01 : ∀ i j, i ≠ j → G i j = 0 ∨ G i j = 1 := by
      intro i j hij
      obtain ⟨z, hz⟩ := hZ i j
      have h0 : 0 ≤ z := Rat.intCast_nonneg.mp (hz ▸ hO i j hij)
      have h1 : z < 2 := by
        have : G i j < 2 := by
          apply Classical.byContradiction; intro hn; exact h2 ⟨i, j, hij, by grind⟩
        rw [hz] at this
        exact Rat.intCast_lt_intCast.mp (by simpa using this)
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
      · left; rw [hz]; rfl
      · right; rw [hz]; rfl
    let σ : Setup n := ⟨G, u, hS, hd, e01, hu.2⟩
    obtain ⟨s, hs⟩ := hu.1
    rcases Setup.findBranch (σ := σ) hs with h | ⟨b, x, y, z, hb, hL⟩
    · exact h
    · exact Setup.branch_affine hb hL

/-- **ADE classification, combinatorial half (now unconditional).** -/
theorem ADE.combinatorial : ADE.Combinatorial :=
  ADE.combinatorial_of_pseudoFibre pseudoFibre_containsAffine

/-- **Classification of negative definite (−2)-configurations.** For an integral,
connected configuration of (−2)-curves with nonnegative intersections: negative
definite ⇔ no affine Kodaira configuration on any subset of the curves. -/
theorem negDef_iff_no_affine' {n : Nat} {G : Mat n} (hZ : Integral G) (hS : Symm G)
    (hd : ∀ i, G i i = -2) (hO : OffDiagNonneg G) (hconn : ∀ i j, Reach G i j) :
    NegDef G ↔ ¬ ContainsAffine G :=
  negDef_iff_no_affine ADE.combinatorial hZ hS hd hO hconn

/-- Without connectivity: an integral (−2)-configuration is negative definite iff
it contains no affine configuration. -/
theorem negDef_iff_no_affine_any {n : Nat} {G : Mat n} (hZ : Integral G) (hS : Symm G)
    (hd : ∀ i, G i i = -2) (hO : OffDiagNonneg G) :
    NegDef G ↔ ¬ ContainsAffine G := by
  constructor
  · rintro hG ⟨t, _, hφ, hdom⟩; exact negDef_avoids_affine hG t hφ hdom
  · intro hna
    apply (negDef_iff_no_pseudoFibre hZ hS hd hO).mpr
    rintro ⟨u, hu⟩
    exact hna (pseudoFibre_containsAffine G hZ hS hd hO u hu)

end SpecZNeg2
