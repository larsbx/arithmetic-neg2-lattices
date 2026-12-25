import SpecZNeg2.WeakHodge
/-!
# Realizing the interface: lattice models of `F1Square`

A symmetric matrix `G` with two rulings (`F₁² = F₂² = 0`, `F₁·F₂ = 1`) and the Hodge
index `D ⊥ F₁, F₂ ⇒ D² ≤ 0` gives a **linear `F₁`-square** (`latticeLinear`). Its
classes are coordinate vectors and its pairing is `xᵀGy`. It is an instance of
`WeakF1` (`WeakHodge`), which turns the weak Hodge index into the strict one on
numerically independent families via the radical.

Applied to Weil's Gram matrix (`weil_realizable`): for `g ≥ 0`, a linear `F₁`-square
contains classes `Δ, Γ` with Weil's intersection numbers **iff**
`(N − q − 1)² ≤ 4g²q`. So the interface imposes exactly the RH-type bound, nothing
weaker and nothing stronger. More generally (`kernel_realizable`), a ruled Gram matrix
of any finite family is realized iff its projected kernel is negative semidefinite:
the interface imposes exactly finite Weil positivity. Constructing such classes over
`Spec ℤ` is still open.
-/
namespace SpecZNeg2

variable {K : Type} [Lean.Grind.CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
variable {n : Nat}

/-! ### Bilinear form of a matrix -/

/-- `xᵀ G y`. -/
def bil (G : MatOver K n) (x y : VecOver K n) : K := sum n (fun i => x i * app G y i)

def vadd (x y : VecOver K n) : VecOver K n := fun k => x k + y k
def vsmul (r : K) (x : VecOver K n) : VecOver K n := fun k => r * x k
def unit (i : Fin n) : VecOver K n := fun k => if k = i then 1 else 0

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_add (G : MatOver K n) (x y z : VecOver K n) :
    bil G (vadd x y) z = bil G x z + bil G y z := by
  unfold bil vadd; rw [← sum_add]; exact sum_congr n fun i => by grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_smul (G : MatOver K n) (r : K) (x z : VecOver K n) :
    bil G (vsmul r x) z = r * bil G x z := by
  unfold bil vsmul; rw [← sum_mul_left]; exact sum_congr n fun i => by grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_zero (G : MatOver K n) (z : VecOver K n) : bil G (fun _ => 0) z = 0 :=
  sum_eq_zero n fun _ => by simp

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_symm {G : MatOver K n} (hG : Symm G) (x y : VecOver K n) : bil G x y = bil G y x := by
  unfold bil app
  simp only [← sum_mul_left]
  rw [sum_comm]
  exact sum_congr n fun j => sum_congr n fun i => by rw [hG i j]; grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_self (G : MatOver K n) (x : VecOver K n) : bil G x x = Q G x :=
  (Q_eq_sum_app G x).symm

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem app_basis (G : MatOver K n) (j i : Fin n) : app G (unit j) i = G i j := by
  unfold app unit
  rw [← sum_ite_eq n j (G i j)]
  exact sum_congr n fun k => by by_cases h : k = j <;> simp [h]

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_basis_right {G : MatOver K n} (hG : Symm G) (x : VecOver K n) (j : Fin n) :
    bil G x (unit j) = app G x j := by
  unfold bil; simp only [app_basis]; unfold app
  exact sum_congr n fun i => by rw [hG i j]; grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_basis {G : MatOver K n} (hG : Symm G) (i j : Fin n) :
    bil G (unit i) (unit j) = G i j := by
  rw [bil_basis_right hG, app_basis, hG]

/-! ### Lattice models -/

section Model
variable {G : MatOver K n} (hG : Symm G) {i₁ i₂ : Fin n}

/-- Hodge index for a matrix with rulings at `i₁, i₂`. -/
def MatHodge (G : MatOver K n) (i₁ i₂ : Fin n) : Prop :=
  ∀ v : VecOver K n, bil G v (unit i₁) = 0 → bil G v (unit i₂) = 0 → bil G v v ≤ 0

/-- The coordinate lattice as a weak-Hodge space. -/
def latticeWeak (h11 : G i₁ i₁ = 0) (h22 : G i₂ i₂ = 0) (h12 : G i₁ i₂ = 1)
    (H : MatHodge G i₁ i₂) : WeakF1 K where
  Cl := VecOver K n
  zero := fun _ => 0
  add := vadd
  smul := vsmul
  pair := bil G
  pair_symm := bil_symm hG
  pair_zero := bil_zero G
  pair_add := bil_add G
  pair_smul := bil_smul G
  F₁ := unit i₁
  F₂ := unit i₂
  F11 := (bil_basis hG i₁ i₁).trans h11
  F22 := (bil_basis hG i₂ i₂).trans h22
  F12 := (bil_basis hG i₁ i₂).trans h12
  hodge := H

/-- **A lattice model of `F1Square`.** -/
abbrev latticeSquare (h11 : G i₁ i₁ = 0) (h22 : G i₂ i₂ = 0) (h12 : G i₁ i₂ = 1)
    (H : MatHodge G i₁ i₂) : F1Square K :=
  (latticeWeak hG h11 h22 h12 H).toF1Square

/-- **The lattice model is a linear `F₁`-square.** -/
abbrev latticeLinear (h11 : G i₁ i₁ = 0) (h22 : G i₂ i₂ = 0) (h12 : G i₁ i₂ = 1)
    (H : MatHodge G i₁ i₂) : (latticeSquare hG h11 h22 h12 H).Linear :=
  (latticeWeak hG h11 h22 h12 H).toLinear

end Model

/-! ### Weil's matrix -/

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem weilGram_symm (q g N : K) : Symm (weilGram q g N) := by
  intro i j; unfold weilGram
  match i, j with
  | ⟨0,_⟩, ⟨0,_⟩ | ⟨0,_⟩, ⟨1,_⟩ | ⟨0,_⟩, ⟨2,_⟩ | ⟨0,_⟩, ⟨3,_⟩
  | ⟨1,_⟩, ⟨0,_⟩ | ⟨1,_⟩, ⟨1,_⟩ | ⟨1,_⟩, ⟨2,_⟩ | ⟨1,_⟩, ⟨3,_⟩
  | ⟨2,_⟩, ⟨0,_⟩ | ⟨2,_⟩, ⟨1,_⟩ | ⟨2,_⟩, ⟨2,_⟩ | ⟨2,_⟩, ⟨3,_⟩
  | ⟨3,_⟩, ⟨0,_⟩ | ⟨3,_⟩, ⟨1,_⟩ | ⟨3,_⟩, ⟨2,_⟩ | ⟨3,_⟩, ⟨3,_⟩ => rfl

omit [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem weil_matHodge {q g N : K} (h : WeilHodge q g N) : MatHodge (weilGram q g N) 0 1 := by
  intro v h1 h2
  rw [bil_basis_right (weilGram_symm q g N)] at h1 h2
  rw [bil_self]; exact h v h1 h2

/-- The lattice model on Weil's matrix, given the bound. -/
def weilSquare {q g N : K} (h : WeilHodge q g N) : F1Square K :=
  latticeSquare (weilGram_symm q g N) (i₁ := 0) (i₂ := 1) rfl rfl rfl (weil_matHodge h)

/-- **Realizability.** For `g ≥ 0`: some linear `F₁`-square contains classes `Δ, Γ` with
Weil's intersection numbers **iff** `(N − q − 1)² ≤ 4g²q`. -/
theorem weil_realizable {q g N : K} (hg : 0 ≤ g) :
    (∃ (S : F1Square K) (_ : S.Linear) (Δ Γ : S.Cl),
      S.pair Δ S.F₁ = 1 ∧ S.pair Δ S.F₂ = 1 ∧ S.pair Γ S.F₁ = q ∧ S.pair Γ S.F₂ = 1 ∧
      S.pair Δ Δ = 2 - 2 * g ∧ S.pair Γ Γ = q * (2 - 2 * g) ∧ S.pair Δ Γ = N) ↔
    (N - q - 1) * (N - q - 1) ≤ 4 * g * g * q := by
  constructor
  · rintro ⟨S, L, Δ, Γ, h1, h2, h3, h4, h5, h6, h7⟩
    exact L.weil_bound hg h1 h2 h3 h4 h5 h6 h7
  · intro hb
    have hW := (weilHodge_iff hg).mpr hb
    have hG := weilGram_symm q g N
    refine ⟨weilSquare hW, latticeLinear hG rfl rfl rfl (weil_matHodge hW),
      unit 2, unit 3, ?_⟩
    simp only [weilSquare, latticeSquare, WeakF1.toF1Square, latticeWeak, bil_basis hG]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Frobenius families: realizable iff the projected kernel is semidefinite -/

section Family
variable {k : Nat}

omit [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem span_matHodge {M : MatOver K (k+2)} (hM : Ruled M) (h : SpanHodge M) :
    MatHodge M (r1 k) (r2 k) := by
  intro v h1 h2
  rw [bil_basis_right hM.symm] at h1 h2
  rw [bil_self]; exact h v h1 h2

/-- The lattice model on a ruled matrix with semidefinite projected kernel. -/
def kernelSquare {M : MatOver K (k+2)} (hM : Ruled M) (h : NegSemiDef (proj M)) : F1Square K :=
  latticeSquare hM.symm hM.h11 hM.h22 hM.h12 (span_matHodge hM ((spanHodge_iff hM).mpr h))

/-- Its linear structure. -/
def kernelLinear {M : MatOver K (k+2)} (hM : Ruled M) (h : NegSemiDef (proj M)) :
    (kernelSquare hM h).Linear :=
  latticeLinear hM.symm hM.h11 hM.h22 hM.h12 (span_matHodge hM ((spanHodge_iff hM).mpr h))

theorem kernelSquare_fam {M : MatOver K (k+2)} (hM : Ruled M) (h : NegSemiDef (proj M))
    (i : Fin (k+2)) :
    F1Square.Linear.fam (S := kernelSquare hM h) (fun j => (unit (ix j) : VecOver K (k+2))) i
      = unit i := by
  simp only [F1Square.Linear.fam, kernelSquare, latticeSquare, WeakF1.toF1Square, latticeWeak]
  split
  · next hi => congr 1
  · split
    · next _ hi => congr 1; exact Fin.ext (by simp [r1]; omega)
    · next h1 h2 => congr 1; exact Fin.ext (by simp [r2]; omega)

/-- **Finite Weil positivity is exactly what the interface imposes.** A ruled Gram
matrix `M` (classes first, then `F₁, F₂`) is the Gram matrix of classes `C₁, …, C_k`
together with the rulings in some linear `F₁`-square **iff** its projected kernel
`Cᵢ·Cⱼ − (Cᵢ·F₁)(Cⱼ·F₂) − (Cᵢ·F₂)(Cⱼ·F₁)` is negative semidefinite. -/
theorem kernel_realizable {M : MatOver K (k+2)} (hM : Ruled M) :
    (∃ (S : F1Square K) (_ : S.Linear) (c : Fin k → S.Cl),
      gram S.pair (F1Square.Linear.fam c) = M) ↔ NegSemiDef (proj M) := by
  constructor
  · rintro ⟨S, L, c, rfl⟩; exact L.kernel_negSemiDef c
  · intro h
    refine ⟨kernelSquare hM h, kernelLinear hM h, fun j => unit (ix j), ?_⟩
    funext i j
    simp only [gram, kernelSquare_fam]
    exact bil_basis hM.symm i j

end Family

end SpecZNeg2
