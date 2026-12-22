import SpecZNeg2.Star
/-!
# Three leaf arms: `Ẽ₆`, `Ẽ₇`, `Ẽ₈`

`tstar` embeds any edge-list configuration whose vertices are labelled
`(arm, depth)` in three arms out of a common centre. The label table, the
edge/label compatibility and the entry pattern are all checked by `decide`.
-/
namespace SpecZNeg2
namespace Setup

variable {n : Nat} {σ : Setup n}

/-- Two arms from a common centre meet only at the centre. -/
def Disj (A B : Path σ) : Prop :=
  ∀ d d', d ≤ A.len → d' ≤ B.len → A.w d = B.w d' → d = 0 ∧ d' = 0

theorem Disj.symm {A B : Path σ} (h : Disj A B) : Disj B A :=
  fun d d' hd hd' e => have := h d' d hd' hd e.symm; ⟨this.2, this.1⟩

/-- Edge compatibility of labels `(arm, depth)`: centre to depth 1 of any arm,
or consecutive depths of one arm. -/
abbrev okLbl (l l' : Fin 3 × Nat) : Prop :=
  (l.2 = 0 ∧ l'.2 = 1) ∨ (l'.2 = 0 ∧ l.2 = 1) ∨ (l.1 = l'.1 ∧ (l'.2 = l.2 + 1 ∨ l.2 = l'.2 + 1))

theorem tstar (A B C : Path σ) (hAB0 : A.w 0 = B.w 0) (hAC0 : A.w 0 = C.w 0)
    (dAB : Disj A B) (dAC : Disj A C) (dBC : Disj B C)
    (rA rB rC : Nat) (hA : rA ≤ A.len) (hB : rB ≤ B.len) (hC : rC ≤ C.len)
    (s : Nat) (Ed : List (Nat × Nat)) (lbl : Fin s → Fin 3 × Nat)
    (hlbl : ∀ x, (lbl x).2 ≤ [rA, rB, rC].getD (lbl x).1.val 0)
    (hlinj : ∀ x y, (lbl x = lbl y ∨ ((lbl x).2 = 0 ∧ (lbl y).2 = 0)) → x = y)
    (hent : ∀ x y : Fin s, x ≠ y → ofEdges s Ed x y = 0 ∨
      (ofEdges s Ed x y = 1 ∧ ((x.val, y.val) ∈ Ed ∨ (y.val, x.val) ∈ Ed)))
    (hok : ∀ x y : Fin s, (x.val, y.val) ∈ Ed → okLbl (lbl x) (lbl y)) :
    ∃ φ : Fin s → Fin n, (∀ a b, φ a = φ b → a = b) ∧
      ∀ x y, (ofEdges s Ed).toRat x y ≤ σ.G (φ x) (φ y) := by
  let arms : Fin 3 → Path σ := fun a => if a.val = 0 then A else if a.val = 1 then B else C
  have hreq : ∀ a : Fin 3, [rA, rB, rC].getD a.val 0 ≤ (arms a).len := by
    intro ⟨a, ha⟩
    match a, ha with
    | 0, _ => exact hA
    | 1, _ => exact hB
    | 2, _ => exact hC
  have hcen : ∀ a : Fin 3, (arms a).w 0 = A.w 0 := by
    intro ⟨a, ha⟩
    match a, ha with
    | 0, _ => rfl
    | 1, _ => exact hAB0.symm
    | 2, _ => exact hAC0.symm
  have hdisj : ∀ a a' : Fin 3, a ≠ a' → Disj (arms a) (arms a') := by
    intro ⟨a, ha⟩ ⟨a', ha'⟩ hne
    match a, ha, a', ha' with
    | 0, _, 0, _ => exact absurd rfl hne
    | 0, _, 1, _ => exact dAB
    | 0, _, 2, _ => exact dAC
    | 1, _, 0, _ => exact dAB.symm
    | 1, _, 1, _ => exact absurd rfl hne
    | 1, _, 2, _ => exact dBC
    | 2, _, 0, _ => exact dAC.symm
    | 2, _, 1, _ => exact dBC.symm
    | 2, _, 2, _ => exact absurd rfl hne
  let T : Fin 3 × Nat → Fin n := fun l => (arms l.1).w l.2
  have valid : ∀ x, (lbl x).2 ≤ (arms (lbl x).1).len := fun x => Nat.le_trans (hlbl x) (hreq _)
  have Tinj : ∀ l l' : Fin 3 × Nat, l.2 ≤ (arms l.1).len → l'.2 ≤ (arms l'.1).len → T l = T l' →
      (l.2 = 0 ∧ l'.2 = 0) ∨ l = l' := by
    intro ⟨a, d⟩ ⟨a', d'⟩ hd hd' he
    by_cases haa : a = a'
    · subst haa; right
      have := (arms a).inj d d' hd hd' he
      rw [this]
    · exact Or.inl (hdisj a a' haa d d' hd hd' he)
  let φ : Fin s → Fin n := fun x => T (lbl x)
  have φinj : ∀ a b, φ a = φ b → a = b := fun a b h =>
    hlinj a b ((Tinj _ _ (valid a) (valid b) h).elim Or.inr Or.inl)
  have TE : ∀ l l' : Fin 3 × Nat, l.2 ≤ (arms l.1).len → l'.2 ≤ (arms l'.1).len →
      okLbl l l' → σ.E (T l) (T l') := by
    intro ⟨a, d⟩ ⟨a', d'⟩ hd hd' hok'
    have h' : (d = 0 ∧ d' = 1) ∨ (d' = 0 ∧ d = 1) ∨ (a = a' ∧ (d' = d + 1 ∨ d = d' + 1)) := hok'
    have hd2 : d ≤ (arms a).len := hd
    have hd2' : d' ≤ (arms a').len := hd'
    show σ.E ((arms a).w d) ((arms a').w d')
    rcases h' with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨ha, h2 | h2⟩
    · subst h0; subst h1; rw [hcen a, ← hcen a']; exact (arms a').adj 0 (by omega)
    · subst h0; subst h1; rw [hcen a', ← hcen a]; exact E_symm ((arms a).adj 0 (by omega))
    · subst ha; subst h2; exact (arms a).adj d (by omega)
    · subst ha; subst h2; exact E_symm ((arms a).adj d' (by omega))
  refine ⟨φ, φinj, dom_edges Ed φ φinj hent fun x y h => TE _ _ (valid x) (valid y) (hok x y h)⟩

theorem e6_found (A B C : Path σ) (hAB0 : A.w 0 = B.w 0) (hAC0 : A.w 0 = C.w 0)
    (dAB : Disj A B) (dAC : Disj A C) (dBC : Disj B C)
    (hA : 2 ≤ A.len) (hB : 2 ≤ B.len) (hC : 2 ≤ C.len) : ContainsAffine σ.G := by
  obtain ⟨φ, hinj, hdom⟩ := tstar A B C hAB0 hAC0 dAB dAC dBC 2 2 2 hA hB hC 7
    [(0,1), (1,2), (2,3), (3,4), (2,5), (5,6)]
    (fun x => ([(0,2), (0,1), (0,0), (1,1), (1,2), (2,1), (2,2)] : List (Fin 3 × Nat)).getD x.val (0,0))
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨.E6, φ, hinj, hdom⟩

theorem e7_found (A B C : Path σ) (hAB0 : A.w 0 = B.w 0) (hAC0 : A.w 0 = C.w 0)
    (dAB : Disj A B) (dAC : Disj A C) (dBC : Disj B C)
    (hA : 1 ≤ A.len) (hB : 3 ≤ B.len) (hC : 3 ≤ C.len) : ContainsAffine σ.G := by
  obtain ⟨φ, hinj, hdom⟩ := tstar A B C hAB0 hAC0 dAB dAC dBC 1 3 3 hA hB hC 8
    [(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (3,7)]
    (fun x => ([(1,3), (1,2), (1,1), (0,0), (2,1), (2,2), (2,3), (0,1)] : List (Fin 3 × Nat)).getD x.val (0,0))
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨.E7, φ, hinj, hdom⟩

theorem e8_found (A B C : Path σ) (hAB0 : A.w 0 = B.w 0) (hAC0 : A.w 0 = C.w 0)
    (dAB : Disj A B) (dAC : Disj A C) (dBC : Disj B C)
    (hA : 1 ≤ A.len) (hB : 2 ≤ B.len) (hC : 5 ≤ C.len) : ContainsAffine σ.G := by
  obtain ⟨φ, hinj, hdom⟩ := tstar A B C hAB0 hAC0 dAB dAC dBC 1 2 5 hA hB hC 9
    [(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (5,8)]
    (fun x => ([(2,5), (2,4), (2,3), (2,2), (2,1), (0,0), (1,1), (1,2), (0,1)] : List (Fin 3 × Nat)).getD x.val (0,0))
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨.E8, φ, hinj, hdom⟩

end Setup
end SpecZNeg2
