import SpecZNeg2.F1Linear
/-!
# Realizing the interface: lattice models of `F1Square`

A symmetric matrix `G` with two rulings (`F₁² = F₂² = 0`, `F₁·F₂ = 1`) and the Hodge
index `D ⊥ F₁, F₂ ⇒ D² ≤ 0` gives a **linear `F₁`-square** (`latticeLinear`). Its
classes are coordinate vectors and its pairing is `xᵀGy`. Independence means
*numerical* independence: no nontrivial combination pairs to zero with every class.

The core interface asks for a **strict** Hodge index on independent families, but the
input is only `≤ 0`. The bridge is `radical`: if `D ⊥ F₁, F₂` and `D² = 0`, then
`D` pairs to zero with every class.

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

/-- `∑ᵢ vᵢ eᵢ`. -/
def lin {m : Nat} (e : Fin m → VecOver K n) (v : VecOver K m) : VecOver K n :=
  fun k => sum m (fun i => v i * e i k)

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem bil_lin {m : Nat} (G : MatOver K n) (e : Fin m → VecOver K n) (v : VecOver K m)
    (z : VecOver K n) : bil G (lin e v) z = sum m (fun i => v i * bil G (e i) z) := by
  unfold bil lin
  rw [sum_congr n (g := fun k => sum m (fun i => v i * e i k * app G z k))
      fun k => (sum_mul_right m _ _).symm,
    sum_congr m (g := fun i => sum n (fun k => v i * (e i k * app G z k)))
      fun i => (sum_mul_left n _ _).symm, sum_comm]
  exact sum_congr m fun i => sum_congr n fun k => by grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
/-- The Gram matrix of a family, evaluated at `v`, is the square of `∑ vᵢ eᵢ`. -/
theorem Q_gram_bil {G : MatOver K n} (hG : Symm G) {m : Nat} (e : Fin m → VecOver K n)
    (v : VecOver K m) : Q (gram (bil G) e) v = bil G (lin e v) (lin e v) := by
  rw [bil_lin, Q_eq_sum_app]
  refine sum_congr m fun i => ?_
  rw [bil_symm hG, bil_lin]; unfold app gram
  congr 1; exact sum_congr m fun j => by rw [bil_symm hG (e j)]; grind

/-! ### The radical -/

section Model
variable {G : MatOver K n} (hG : Symm G) {i₁ i₂ : Fin n}

/-- Hodge index for a matrix with rulings at `i₁, i₂`. -/
def MatHodge (G : MatOver K n) (i₁ i₂ : Fin n) : Prop :=
  ∀ v : VecOver K n, bil G v (unit i₁) = 0 → bil G v (unit i₂) = 0 → bil G v v ≤ 0

include hG in
/-- **Radical.** Under the Hodge index, a null class orthogonal to both rulings pairs to
zero with every class. -/
theorem radical (h11 : G i₁ i₁ = 0) (h22 : G i₂ i₂ = 0) (h12 : G i₁ i₂ = 1)
    (H : MatHodge G i₁ i₂) {D : VecOver K n} (h1 : bil G D (unit i₁) = 0)
    (h2 : bil G D (unit i₂) = 0) (h0 : bil G D D = 0) (C : VecOver K n) : bil G D C = 0 := by
  have b11 := bil_basis hG i₁ i₁; have b22 := bil_basis hG i₂ i₂
  have b12 := bil_basis hG i₁ i₂; have b21 := bil_basis hG i₂ i₁
  rw [hG] at b21
  -- `w = C − (C·F₂) F₁ − (C·F₁) F₂` is orthogonal to both rulings
  let a₁ := bil G C (unit i₁); let a₂ := bil G C (unit i₂)
  let w := vadd C (vadd (vsmul (-a₂) (unit i₁)) (vsmul (-a₁) (unit i₂)))
  have hw1 : bil G w (unit i₁) = 0 := by simp only [w, bil_add, bil_smul]; grind
  have hw2 : bil G w (unit i₂) = 0 := by simp only [w, bil_add, bil_smul]; grind
  have hDw : bil G D w = bil G D C := by
    rw [bil_symm hG]; simp only [w, bil_add, bil_smul]
    rw [bil_symm hG (unit i₁), bil_symm hG (unit i₂), h1, h2, bil_symm hG]; grind
  rw [← hDw]
  -- `u = (1 − c) D + b w` gives `b² (2 − c) ≤ 0` with `c = w² ≤ 0`
  obtain ⟨b, hbd⟩ : ∃ b, bil G D w = b := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, bil G w w = c := ⟨_, rfl⟩
  have hc : c ≤ 0 := hcd ▸ H w hw1 hw2
  let u := vadd (vsmul (1 - c) D) (vsmul b w)
  have hu1 : bil G u (unit i₁) = 0 := by simp only [u, bil_add, bil_smul, h1, hw1]; grind
  have hu2 : bil G u (unit i₂) = 0 := by simp only [u, bil_add, bil_smul, h2, hw2]; grind
  have hu := H u hu1 hu2
  have hwD : bil G w D = b := (bil_symm hG w D).trans hbd
  have eD : bil G u D = b * b := by simp only [u, bil_add, bil_smul, h0, hwD]; grind
  have eW : bil G u w = (1 - c) * b + b * c := by simp only [u, bil_add, bil_smul, hbd, hcd]
  have e : bil G u u = b * b * (2 - c) := by
    have : bil G u u = (1 - c) * bil G D u + b * bil G w u := by
      simp only [u, bil_add, bil_smul]
    rw [this, bil_symm hG D, bil_symm hG w, eD, eW]; grind
  have hb := sq_nonneg b
  have : b * b = 0 := by
    rcases Std.le_total (a := b * b) (b := 0) with h | h
    · exact Std.le_antisymm h hb
    · have h2c : 0 < 2 - c := by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
      rcases Std.le_iff_lt_or_eq.mp h with hp | hp
      · have := Lean.Grind.OrderedRing.mul_pos hp h2c; grind
      · exact hp.symm
  exact hbd ▸ eq_zero_of_mul_self_eq_zero this

/-- Numerical independence. -/
def NumIndep (G : MatOver K n) {m : Nat} (e : Fin m → VecOver K n) : Prop :=
  ∀ v : VecOver K m, NonZero v → ∃ C, bil G (lin e v) C ≠ 0

include hG in
/-- **A lattice model of `F1Square`.** -/
def latticeSquare (h11 : G i₁ i₁ = 0) (h22 : G i₂ i₂ = 0) (h12 : G i₁ i₂ = 1)
    (H : MatHodge G i₁ i₂) : F1Square K where
  Cl := VecOver K n
  pair := bil G
  F₁ := unit i₁
  F₂ := unit i₂
  Indep := NumIndep G
  hodge e horth hind v hv := by
    rw [Q_gram_bil hG]
    have h1 : bil G (lin e v) (unit i₁) = 0 := by
      rw [bil_lin]; exact sum_eq_zero _ fun i => by rw [(horth i).1]; simp
    have h2 : bil G (lin e v) (unit i₂) = 0 := by
      rw [bil_lin]; exact sum_eq_zero _ fun i => by rw [(horth i).2]; simp
    rcases Std.le_iff_lt_or_eq.mp (H _ h1 h2) with h | h
    · exact h
    · obtain ⟨C, hC⟩ := hind v hv
      exact absurd (radical hG h11 h22 h12 H h1 h2 h C) hC

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem lin_one (D : VecOver K n) (v : VecOver K 1) : lin (fun _ : Fin 1 => D) v = vsmul (v 0) D := by
  funext k; simp [lin, vsmul, sum]

theorem mul_ne_zero' {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have tri : ∀ x : K, x ≠ 0 → x < 0 ∨ 0 < x := fun x hx => by
    rcases Std.le_total (a := x) (b := 0) with h | h
    · exact .inl (Std.lt_of_le_of_ne h hx)
    · exact .inr (Std.lt_of_le_of_ne h (Ne.symm hx))
  rcases tri a ha with ha | ha <;> rcases tri b hb with hb | hb
  · have := Lean.Grind.OrderedRing.mul_pos_of_neg_of_neg ha hb; grind
  · have := Lean.Grind.OrderedRing.mul_pos (a := -a) (b := b) (by grind) hb; grind
  · have := Lean.Grind.OrderedRing.mul_pos (a := a) (b := -b) ha (by grind); grind
  · have := Lean.Grind.OrderedRing.mul_pos ha hb; grind

include hG in
/-- **The lattice model is a linear `F₁`-square.** -/
def latticeLinear (h11 : G i₁ i₁ = 0) (h22 : G i₂ i₂ = 0) (h12 : G i₁ i₂ = 1)
    (H : MatHodge G i₁ i₂) : (latticeSquare hG h11 h22 h12 H).Linear where
  zero := fun _ => 0
  add := vadd
  smul := vsmul
  pair_symm := bil_symm hG
  pair_zero := bil_zero G
  pair_add := bil_add G
  pair_smul := bil_smul G
  F11 := (bil_basis hG i₁ i₁).trans h11
  F22 := (bil_basis hG i₂ i₂).trans h22
  F12 := (bil_basis hG i₁ i₂).trans h12
  indep_one (D : VecOver K n) hD v hv := ⟨D, by
    show bil G (lin (fun _ : Fin 1 => D) v) D ≠ 0
    obtain ⟨i, hi⟩ := hv
    rw [lin_one, bil_smul]
    exact mul_ne_zero' (by rwa [Subsingleton.elim i 0] at hi) hD⟩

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
    simp only [weilSquare, latticeSquare, bil_basis hG]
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
  simp only [F1Square.Linear.fam, kernelSquare, latticeSquare]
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
