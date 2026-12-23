import SpecZNeg2.Weil
import SpecZNeg2.Dichotomy
/-!
# Linear `F₁`-squares and the Frobenius kernel

**Kernel theorem (pure algebra).** Let `M` be the Gram matrix of classes
`C₁, …, C_k, F₁, F₂`, where `F₁` and `F₂` are rulings with `F₁² = F₂² = 0` and
`F₁·F₂ = 1`. Projecting each class away from the rulings,
`C ↦ C − (C·F₂)F₁ − (C·F₁)F₂`, gives the **projected kernel**
`K i j = Cᵢ·Cⱼ − (Cᵢ·F₁)(Cⱼ·F₂) − (Cᵢ·F₂)(Cⱼ·F₁)`.
`spanHodge_iff` proves that the Hodge index on the span (`Q ≤ 0` on vectors
orthogonal to both rulings) holds **iff** `K` is negative semidefinite.

Take the classes to be `Δ` and the Frobenius graphs `Γ_{λ₁}, …, Γ_{λ_k}`. Then `K`
is a finite section of the explicit-formula kernel, and "every such `K` is
semidefinite" is Weil's positivity criterion: by Weil (1952) it is equivalent to RH
for ζ. That equivalence is analysis and is not formalised here.

**Linear interface.** `F1Square.Linear` adds to an `F1Square` the structure Weil's
argument uses: sums and rational multiples of classes, a bilinear symmetric pairing,
the ruling numerics, and "a class with nonzero square is independent". From
`F1Square.hodge` it derives:
* the span-level Hodge index for every finite family (`Linear.kernel_negSemiDef`)
* `WeilHodge` for any `Δ` and `Γ` with Weil's numerics (`Linear.weilHodge`), which
  closes the gap left by `F1Square.Weil`, whose `hodge` field becomes a consequence

All of this is conditional on the `F1Square` hypotheses and constructs nothing.
-/
namespace SpecZNeg2

universe u
variable {K : Type u} [Lean.Grind.CommRing K]

section Kernel
variable {k : Nat}

/-- Index layout in `Fin (k+2)`: the classes come first, then `F₁` and `F₂`. -/
abbrev ix (j : Fin k) : Fin (k+2) := j.castSucc.castSucc
abbrev r1 (k : Nat) : Fin (k+2) := (Fin.last k).castSucc
abbrev r2 (k : Nat) : Fin (k+2) := Fin.last (k+1)

theorem sum_split2 (f : Fin (k+2) → K) :
    sum (k+2) f = sum k (fun j => f (ix j)) + f (r1 k) + f (r2 k) := by
  simp only [sum_succ, ix, r1, r2]

/-- The two rulings sit at the last two indices, with `F₁² = F₂² = 0` and `F₁·F₂ = 1`. -/
structure Ruled (M : MatOver K (k+2)) : Prop where
  symm : Symm M
  h11 : M (r1 k) (r1 k) = 0
  h22 : M (r2 k) (r2 k) = 0
  h12 : M (r1 k) (r2 k) = 1

/-- The projected kernel `Cᵢ'·Cⱼ'`. -/
def proj (M : MatOver K (k+2)) : MatOver K k := fun i j =>
  M (ix i) (ix j) - M (ix i) (r1 k) * M (ix j) (r2 k) - M (ix i) (r2 k) * M (ix j) (r1 k)

theorem app_split (M : MatOver K (k+2)) (v : VecOver K (k+2)) (i : Fin (k+2)) :
    app M v i = sum k (fun l => M i (ix l) * v (ix l)) + M i (r1 k) * v (r1 k)
      + M i (r2 k) * v (r2 k) := by
  unfold app; rw [sum_split2]

/-- On vectors orthogonal to the rulings, `Q M v` is the projected kernel's form. -/
theorem Q_orth {M : MatOver K (k+2)} (hM : Ruled M) {v : VecOver K (k+2)}
    (h1 : app M v (r1 k) = 0) (h2 : app M v (r2 k) = 0) :
    Q M v = Q (proj M) (fun j => v (ix j)) := by
  have e1 := app_split M v (r1 k); have e2 := app_split M v (r2 k)
  rw [hM.h11, hM.h12] at e1; rw [hM.h22, hM.symm (r2 k) (r1 k), hM.h12] at e2
  -- `v F₂ = −∑ (C_l·F₁) w_l` and `v F₁ = −∑ (C_l·F₂) w_l`
  have hb : v (r2 k) = -sum k (fun l => M (ix l) (r1 k) * v (ix l)) := by
    rw [sum_congr k (g := fun l => M (r1 k) (ix l) * v (ix l)) fun l => by
      rw [hM.symm]]; grind
  have ha : v (r1 k) = -sum k (fun l => M (ix l) (r2 k) * v (ix l)) := by
    rw [sum_congr k (g := fun l => M (r2 k) (ix l) * v (ix l)) fun l => by
      rw [hM.symm]]; grind
  rw [Q_eq_sum_app, Q_eq_sum_app, sum_split2, h1, h2]
  have : ∀ j, app M v (ix j) = app (proj M) (fun l => v (ix l)) j := fun j => by
    rw [app_split M v (ix j), ha, hb, sum_neg_mul_add]; unfold app proj
    exact sum_congr k fun l => by grind
  simp only [this]; grind
where
  sum_neg_mul_add (k : Nat) {a b c : Fin k → K} {x y : K} :
      sum k a + x * -sum k b + y * -sum k c = sum k (fun l => a l - x * b l - y * c l) := by
    rw [sum_sub, sum_sub, sum_mul_left, sum_mul_left]; grind

/-- Extend `w : VecOver K k` by values `a` at `F₁` and `b` at `F₂`. -/
def ext2 (w : VecOver K k) (a b : K) : VecOver K (k+2) := fun i =>
  if h : i.val < k then w ⟨i.val, h⟩ else if i.val = k then a else b

omit [Lean.Grind.CommRing K] in
@[simp] theorem ext2_ix (w : VecOver K k) (a b : K) (j : Fin k) : ext2 w a b (ix j) = w j := by
  simp [ext2, ix]
omit [Lean.Grind.CommRing K] in
@[simp] theorem ext2_r1 (w : VecOver K k) (a b : K) : ext2 w a b (r1 k) = a := by simp [ext2, r1]
omit [Lean.Grind.CommRing K] in
@[simp] theorem ext2_r2 (w : VecOver K k) (a b : K) : ext2 w a b (r2 k) = b := by
  simp [ext2, r2]; intro h; omega

variable [LE K]

/-- Hodge index on the span: `Q ≤ 0` on vectors orthogonal to both rulings. -/
def SpanHodge (M : MatOver K (k+2)) : Prop :=
  ∀ v, app M v (r1 k) = 0 → app M v (r2 k) = 0 → Q M v ≤ 0

/-- **Kernel theorem.** Hodge index on the span ⇔ the projected kernel is semidefinite. -/
theorem spanHodge_iff {M : MatOver K (k+2)} (hM : Ruled M) : SpanHodge M ↔ NegSemiDef (proj M) := by
  constructor
  · intro h w
    let v := ext2 w (-sum k (fun l => M (ix l) (r2 k) * w l))
      (-sum k (fun l => M (ix l) (r1 k) * w l))
    have h1 : app M v (r1 k) = 0 := by
      rw [app_split, hM.h11, hM.h12]; simp only [v, ext2_ix, ext2_r2]
      rw [sum_congr k (g := fun l => M (ix l) (r1 k) * w l) fun l => by rw [hM.symm]]; grind
    have h2 : app M v (r2 k) = 0 := by
      rw [app_split, hM.h22, hM.symm (r2 k) (r1 k), hM.h12]; simp only [v, ext2_ix, ext2_r1]
      rw [sum_congr k (g := fun l => M (ix l) (r2 k) * w l) fun l => by rw [hM.symm]]; grind
    have := h v h1 h2; rw [Q_orth hM h1 h2] at this
    simpa [v] using this
  · intro h v h1 h2; rw [Q_orth hM h1 h2]; exact h _

end Kernel

/-! ### Linear `F₁`-squares -/

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- An `F1Square` with the linear structure Weil's argument uses. **Hypotheses.** -/
structure F1Square.Linear (S : F1Square K) where
  zero : S.Cl
  add : S.Cl → S.Cl → S.Cl
  smul : K → S.Cl → S.Cl
  pair_symm : ∀ a b, S.pair a b = S.pair b a
  pair_zero : ∀ c, S.pair zero c = 0
  pair_add : ∀ a b c, S.pair (add a b) c = S.pair a c + S.pair b c
  pair_smul : ∀ r a c, S.pair (smul r a) c = r * S.pair a c
  F11 : S.pair S.F₁ S.F₁ = 0
  F22 : S.pair S.F₂ S.F₂ = 0
  F12 : S.pair S.F₁ S.F₂ = 1
  /-- a class with nonzero square is numerically independent -/
  indep_one : ∀ D, S.pair D D ≠ 0 → S.Indep (fun _ : Fin 1 => D)

namespace F1Square.Linear
variable {S : F1Square K}

/-- A finite family `C₁, …, C_k` followed by the rulings. -/
def fam {k : Nat} (c : Fin k → S.Cl) : Fin (k+2) → S.Cl := fun i =>
  if h : i.val < k then c ⟨i.val, h⟩ else if i.val = k then S.F₁ else S.F₂

omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
@[simp] theorem fam_r1 {k : Nat} (c : Fin k → S.Cl) : fam c (r1 k) = S.F₁ := by simp [fam, r1]
omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
@[simp] theorem fam_r2 {k : Nat} (c : Fin k → S.Cl) : fam c (r2 k) = S.F₂ := by
  simp [fam, r2]; intro h; omega
omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
@[simp] theorem fam_ix {k : Nat} (c : Fin k → S.Cl) (j : Fin k) : fam c (ix j) = c j := by
  simp [fam, ix]

variable (L : S.Linear)
include L


/-- `∑ vᵢ eᵢ`. -/
def comb : (n : Nat) → (Fin n → S.Cl) → VecOver K n → S.Cl
  | 0, _, _ => L.zero
  | n+1, e, v => L.add (comb n (fun i => e i.castSucc) (fun i => v i.castSucc))
      (L.smul (v (Fin.last n)) (e (Fin.last n)))

omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem pair_comb (n : Nat) (e : Fin n → S.Cl) (v : VecOver K n) (c : S.Cl) :
    S.pair (L.comb n e v) c = sum n (fun i => v i * S.pair (e i) c) := by
  induction n with
  | zero => simp [comb, L.pair_zero]
  | succ n ih => simp only [comb, L.pair_add, L.pair_smul, ih, sum_succ]

/-- `F1Square.hodge` on one class: `D ⊥ F₁, F₂ ⇒ D² ≤ 0`. -/
theorem sq_nonpos {D : S.Cl} (h1 : S.pair D S.F₁ = 0) (h2 : S.pair D S.F₂ = 0) :
    S.pair D D ≤ 0 := by
  by_cases h : S.pair D D = 0
  · grind
  · have := S.hodge (fun _ : Fin 1 => D) (fun _ => ⟨h1, h2⟩) (L.indep_one D h)
      (fun _ => 1) ⟨0, one_ne_zero'⟩
    simp [Q, gram] at this; grind

omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem ruled {k : Nat} (c : Fin k → S.Cl) : Ruled (gram S.pair (fam c)) where
  symm i j := L.pair_symm _ _
  h11 := by simp [gram, L.F11]
  h22 := by simp [gram, L.F22]
  h12 := by simp [gram, L.F12]

/-- **Span-level Hodge index**, derived from `F1Square.hodge`. -/
theorem spanHodge {k : Nat} (c : Fin k → S.Cl) : SpanHodge (gram S.pair (fam c)) := by
  intro v h1 h2
  let D := L.comb (k+2) (fam c) v
  have happ : ∀ i, app (gram S.pair (fam c)) v i = S.pair D (fam c i) := fun i => by
    rw [L.pair_comb]; unfold app gram
    exact sum_congr _ fun j => by rw [L.pair_symm]; grind
  have hQ : Q (gram S.pair (fam c)) v = S.pair D D := by
    rw [Q_eq_sum_app, L.pair_comb]
    exact sum_congr _ fun i => by rw [happ, L.pair_symm]
  rw [happ, fam_r1] at h1; rw [happ, fam_r2] at h2
  rw [hQ]; exact L.sq_nonpos h1 h2

/-- **Frobenius kernel.** For any classes (e.g. `Δ, Γ_{λ₁}, …, Γ_{λ_k}`), the projected
kernel is negative semidefinite: the finite form of Weil positivity. -/
theorem kernel_negSemiDef {k : Nat} (c : Fin k → S.Cl) : NegSemiDef (proj (gram S.pair (fam c))) :=
  (spanHodge_iff (L.ruled c)).mp (L.spanHodge c)

/-- **Weil's step, unconditional on `F1Square.Weil`.** On a linear `F₁`-square, any `Δ`
and `Γ` with Weil's intersection numbers satisfy `WeilHodge`, hence the RH-type bound. -/
theorem weilHodge {Δ Γ : S.Cl} {q g N : K}
    (hΔ1 : S.pair Δ S.F₁ = 1) (hΔ2 : S.pair Δ S.F₂ = 1)
    (hΓ1 : S.pair Γ S.F₁ = q) (hΓ2 : S.pair Γ S.F₂ = 1)
    (hΔΔ : S.pair Δ Δ = 2 - 2 * g) (hΓΓ : S.pair Γ Γ = q * (2 - 2 * g)) (hΔΓ : S.pair Δ Γ = N) :
    WeilHodge q g N := by
  rw [weilHodge_iff_form]; intro x y
  have hK := L.kernel_negSemiDef (k := 2) (fun i => if i.val = 0 then Δ else Γ)
    (fun i => if i.val = 0 then x else y)
  have hΓΔ : S.pair Γ Δ = N := by rw [L.pair_symm]; exact hΔΓ
  simp [Q, sum, proj, gram, fam_ix, hΔ1, hΔ2, hΓ1, hΓ2, hΔΔ, hΓΓ, hΔΓ, hΓΔ] at hK
  simp only [weilForm]; grind

theorem weil_bound {Δ Γ : S.Cl} {q g N : K} (hg : 0 ≤ g)
    (hΔ1 : S.pair Δ S.F₁ = 1) (hΔ2 : S.pair Δ S.F₂ = 1)
    (hΓ1 : S.pair Γ S.F₁ = q) (hΓ2 : S.pair Γ S.F₂ = 1)
    (hΔΔ : S.pair Δ Δ = 2 - 2 * g) (hΓΓ : S.pair Γ Γ = q * (2 - 2 * g)) (hΔΓ : S.pair Δ Γ = N) :
    (N - q - 1) * (N - q - 1) ≤ 4 * g * g * q :=
  (weilHodge_iff hg).mp (L.weilHodge hΔ1 hΔ2 hΓ1 hΓ2 hΔΔ hΓΓ hΔΓ)

end F1Square.Linear
end SpecZNeg2
