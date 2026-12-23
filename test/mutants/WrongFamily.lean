import SpecZNeg2
open SpecZNeg2
/-- One class `C` with `C² = 2`, orthogonal to the rulings. -/
def M1 (c : Rat) : MatOver Rat 3 := fun i j => match i.val, j.val with
  | 0, 0 => c | 1, 2 | 2, 1 => 1 | _, _ => 0

theorem M1_ruled (c : Rat) : Ruled (M1 c) where
  symm i j := by
    match i, j with
    | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩
    | ⟨1,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ => rfl
  h11 := rfl
  h22 := rfl
  h12 := rfl

/-- Mutant: a linear F₁-square realizing a class of positive square orthogonal to both rulings. -/
example : ∃ (S : F1Square Rat) (_ : S.Linear) (c : Fin 1 → S.Cl),
    gram S.pair (F1Square.Linear.fam c) = M1 2 :=
  (kernel_realizable (M1_ruled 2)).mpr fun v => by
    have := sq_nonneg (v 0); simp [Q, sum, proj, M1, ix, r1, r2]; grind
