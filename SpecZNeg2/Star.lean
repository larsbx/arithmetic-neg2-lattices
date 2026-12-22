import SpecZNeg2.Walk
/-!
# Branch analysis: `D̃ₙ` and `Ẽ₆, Ẽ₇, Ẽ₈`

Let `b` have support-degree exactly 3. Walk out along each of its three edges.
* If some walk stops at another vertex of degree 3, the walk together with the
  remaining edges at both ends dominates `D̃_{k+4}` (`dtilde_found`). Every
  possible coincidence among these vertices produces a cycle instead.
* Otherwise all three walks stop at leaves. The three arms are pairwise disjoint
  (else a cycle), the pseudo-fibre grows linearly along each (`path_growth`), and
  the inequality at `b` forces `∑ 1/(pₐ+1) ≤ 1`. That is exactly the condition
  for the arms to contain `Ẽ₆`, `Ẽ₇` or `Ẽ₈` (`tstar`).
-/
namespace SpecZNeg2
namespace Setup

variable {n : Nat} {σ : Setup n}

theorem three_choice {c1 c2 c3 p : Fin n} (hnd : [c1, c2, c3].Nodup) (hp : p ∈ [c1, c2, c3]) :
    ∃ c d, c ∈ [c1, c2, c3] ∧ d ∈ [c1, c2, c3] ∧ c ≠ d ∧ c ≠ p ∧ d ≠ p := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨c2, c3, by simp, by simp, hnd.2.1, fun e => hnd.1.1 e.symm, fun e => hnd.1.2 e.symm⟩
  · exact ⟨c1, c3, by simp, by simp, hnd.1.2, hnd.1.1, fun e => hnd.2.1 e.symm⟩
  · exact ⟨c1, c2, by simp, by simp, hnd.1.1, hnd.1.2, hnd.2.1⟩

/-! ### `D̃`: a walk between two vertices of degree 3 -/

/-- The walk `y, w₀, …, w_len, c`. -/
def ext3 (y : Fin n) (P : Path σ) (c : Fin n) : Nat → Fin n :=
  fun j => if j = 0 then y else if j ≤ P.len + 1 then P.w (j - 1) else c

theorem ext3_sep {y c : Fin n} (P : Path σ) (h1 : 1 ≤ P.len)
    (hy : y ∈ σ.nbrs (P.w 0)) (hy1 : y ≠ P.w 1)
    (hc : c ∈ σ.nbrs (P.w P.len)) (hcp : c ≠ P.w (P.len - 1)) :
    ContainsAffine σ.G ∨ ((∀ i, i ≤ P.len → y ≠ P.w i) ∧ (∀ i, i ≤ P.len → c ≠ P.w i) ∧ y ≠ c) := by
  have f0 : ext3 y P c 0 = y := by simp [ext3]
  have fm : ∀ j, 1 ≤ j → j ≤ P.len + 1 → ext3 y P c j = P.w (j - 1) := fun j h h' => by
    simp [ext3, show ¬ j = 0 by omega, h']
  have fe : ext3 y P c (P.len + 2) = c := by simp [ext3]
  have hb : σ.u (P.w 0) ≠ 0 := (P.adj 0 (by omega)).2.1
  have hv : σ.u (P.w P.len) ≠ 0 := (P.end_E h1).2.2.1
  rcases nb (σ := σ) (ext3 y P c) (P.len + 2)
    (fun i hi => by
      by_cases h0 : i = 0
      · subst h0; rw [f0, fm 1 (by omega) (by omega)]; exact E_symm (E_of_mem hb hy)
      by_cases he : i = P.len + 1
      · subst he; rw [fm _ (by omega) (Nat.le_refl _), fe]; exact E_of_mem hv hc
      · rw [fm i (by omega) (by omega), fm (i+1) (by omega) (by omega),
          show i + 1 - 1 = i - 1 + 1 by omega]
        exact P.adj (i - 1) (by omega))
    (fun i hi => by
      by_cases h0 : i = 0
      · subst h0; rw [f0, fm 2 (by omega) (by omega)]; exact fun e => hy1 e.symm
      by_cases he : i = P.len
      · subst he; rw [fe, fm _ (by omega) (by omega)]; exact hcp
      · rw [fm i (by omega) (by omega), fm (i+2) (by omega) (by omega)]
        exact fun e => absurd (P.inj _ _ (by omega) (by omega) e) (by omega))
    with h | hinj
  · exact Or.inl h
  · refine Or.inr ⟨fun i hi e => ?_, fun i hi e => ?_, fun e => ?_⟩
    · have := hinj 0 (i+1) (by omega) (by omega)
        (by rw [f0, fm (i+1) (by omega) (by omega)]; simpa using e)
      omega
    · have := hinj (P.len + 2) (i+1) (Nat.le_refl _) (by omega)
        (by rw [fe, fm (i+1) (by omega) (by omega)]; simpa using e)
      omega
    · have := hinj 0 (P.len + 2) (by omega) (Nat.le_refl _) (by rw [f0, fe]; exact e)
      omega

macro "dt_close" : tactic => `(tactic| first
  | omega
  | contradiction
  | (have := Eq.symm ‹_ = _›; contradiction)
  | (exact absurd ‹_ = _› (by assumption))
  | (rename_i he; exact absurd he (‹∀ i, i ≤ _ → _ ≠ _› _ (by omega)))
  | (rename_i he; exact absurd he.symm (‹∀ i, i ≤ _ → _ ≠ _› _ (by omega))))

theorem dtilde_found (P : Path σ) (h1 : 1 ≤ P.len) {y z : Fin n}
    (hy : y ∈ σ.nbrs (P.w 0)) (hz : z ∈ σ.nbrs (P.w 0)) (hyz : y ≠ z)
    (hy1 : y ≠ P.w 1) (hz1 : z ≠ P.w 1)
    {c1 c2 c3 : Fin n} (hend : σ.nbrs (P.w P.len) = [c1, c2, c3]) : ContainsAffine σ.G := by
  have hv : σ.u (P.w P.len) ≠ 0 := (P.end_E h1).2.2.1
  have hb : σ.u (P.w 0) ≠ 0 := (P.adj 0 (by omega)).2.1
  have hprev : P.w (P.len - 1) ∈ [c1, c2, c3] := by rw [← hend]; exact mem_of_E (E_symm (P.end_E h1))
  have hnd : [c1, c2, c3].Nodup := by rw [← hend]; exact nbrs_nodup _
  obtain ⟨c, d, hc, hd, hcd, hcp, hdp⟩ := three_choice hnd hprev
  rw [← hend] at hc hd
  rcases ext3_sep P h1 hy hy1 hc hcp with h | ⟨hyP, hcP, hyc⟩; · exact h
  rcases ext3_sep P h1 hy hy1 hd hdp with h | ⟨-, hdP, hyd⟩; · exact h
  rcases ext3_sep P h1 hz hz1 hc hcp with h | ⟨hzP, -, hzc⟩; · exact h
  rcases ext3_sep P h1 hz hz1 hd hdp with h | ⟨-, -, hzd⟩; · exact h
  obtain ⟨k, hk⟩ : ∃ k, P.len = k + 1 := ⟨P.len - 1, by omega⟩
  let g : Nat → Fin n := fun v =>
    if v = 0 then y else if v = 1 then z else if v ≤ P.len + 2 then P.w (v - 2)
    else if v = P.len + 3 then c else d
  have region : ∀ v, v ≤ P.len + 4 →
      (v = 0 ∧ g v = y) ∨ (v = 1 ∧ g v = z) ∨ (2 ≤ v ∧ v ≤ P.len + 2 ∧ g v = P.w (v - 2)) ∨
      (v = P.len + 3 ∧ g v = c) ∨ (v = P.len + 4 ∧ g v = d) := by
    intro v hv
    by_cases h0 : v = 0; · exact Or.inl ⟨h0, by simp [g, h0]⟩
    by_cases h1' : v = 1; · exact Or.inr (Or.inl ⟨h1', by simp [g, h1']⟩)
    by_cases h2 : v ≤ P.len + 2
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2, by simp [g, h0, h1', h2]⟩))
    by_cases h3 : v = P.len + 3
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by simp [g, h0, h1', h2, h3]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by simp [g, h0, h1', h2, h3]⟩)))
  have ginj : ∀ a b, a ≤ P.len + 4 → b ≤ P.len + 4 → g a = g b → a = b := by
    intro a b ha hb' he
    rcases region a ha with ⟨ha', ea⟩ | ⟨ha', ea⟩ | ⟨ha1, ha2, ea⟩ | ⟨ha', ea⟩ | ⟨ha', ea⟩ <;>
    rcases region b hb' with ⟨hb'', eb⟩ | ⟨hb'', eb⟩ | ⟨hb1, hb2, eb⟩ | ⟨hb'', eb⟩ | ⟨hb'', eb⟩ <;>
    rw [ea, eb] at he <;>
    first
      | omega
      | contradiction
      | exact absurd he.symm ‹_›
      | exact absurd he (hyP _ (by omega))
      | exact absurd he.symm (hyP _ (by omega))
      | exact absurd he (hzP _ (by omega))
      | exact absurd he.symm (hzP _ (by omega))
      | exact absurd he (hcP _ (by omega))
      | exact absurd he.symm (hcP _ (by omega))
      | exact absurd he (hdP _ (by omega))
      | exact absurd he.symm (hdP _ (by omega))
      | (have := P.inj _ _ (by omega) (by omega) he; omega)
  have gE : ∀ a b, dEdge (k+1) a b → σ.E (g a) (g b) := by
    intro a b h
    unfold dEdge at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, rfl, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 : g 0 = y := by simp [g]
      have e2 : g 2 = P.w 0 := by simp [g, show (2:Nat) ≤ P.len + 2 by omega]
      rw [e1, e2]; exact E_symm (E_of_mem hb hy)
    · have e1 : g 1 = z := by simp [g]
      have e2 : g 2 = P.w 0 := by simp [g, show (2:Nat) ≤ P.len + 2 by omega]
      rw [e1, e2]; exact E_symm (E_of_mem hb hz)
    · rcases region a (by omega) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, ea⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
      rcases region (a+1) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, eb⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
      rw [ea, eb, show a + 1 - 2 = a - 2 + 1 by omega]; exact P.adj (a - 2) (by omega)
    · rcases region (k+1+2) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, ea⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
      rcases region (k+1+3) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, eb⟩ | ⟨_, _⟩ <;> try omega
      rw [ea, eb, show k + 1 + 2 - 2 = P.len by omega]; exact E_of_mem hv hc
    · rcases region (k+1+2) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, ea⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
      rcases region (k+1+4) (by omega) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, eb⟩ <;> try omega
      rw [ea, eb, show k + 1 + 2 - 2 = P.len by omega]; exact E_of_mem hv hd
  have dom : ∀ a b : Fin (k+1+5), dtilde (k+1) a b ≤ σ.G (g a.val) (g b.val) := by
    intro a b
    unfold dtilde graphMat
    by_cases hab : a = b
    · subst hab; simp only [ite_true, σ.diag]; decide
    · simp only [hab, ite_false]
      have hne : g a.val ≠ g b.val := fun h =>
        hab (Fin.ext (ginj _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) h))
      split
      · rename_i hadj
        have hE : σ.E (g a.val) (g b.val) := by
          rcases hadj with h | h
          · exact gE _ _ h
          · exact E_symm (gE _ _ h)
        rw [hE.2.2.2]; decide
      · exact G_nonneg hne
  exact ⟨.D (k+5) (by omega), fun a => g a.val,
    fun a b h => Fin.ext (ginj _ _ (by have : a.val < k + 6 := a.isLt; omega)
      (by have : b.val < k + 6 := b.isLt; omega) h), dom⟩

end Setup
end SpecZNeg2
