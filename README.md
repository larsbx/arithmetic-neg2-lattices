# arithmetic-neg2-lattices

## SpecZNeg2 — negative-definite (−2)-configurations over Spec ℤ

Lean 4.36, **core only** (no Mathlib). Every theorem below is kernel-checked;
axioms are exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorry`,
no `native_decide`. Concrete checks run by `decide` on integer data.

**Coefficients.** The (−2)-lattice classification works over `Rat`. The interface
layer works over any ordered field `K`, as core's `grind` sees one:
`Lean.Grind.CommRing`/`Field`, `Std.IsLinearOrder` and `Lean.Grind.OrderedRing`. That
layer is `F1Square K`, `Weil`, `F1Linear`, and what they use from `Sum`, `Form`,
`Restrict`, the integer casts in `Cert`, the null roots in `Kodaira` and the cycles in
`Multiplicative`. `Rat` and Mathlib's `ℝ` are instances. `ℝ` is needed because
Arakelov intersection numbers (`log p`, Green's functions) are real; see
[arakelov-hodge-index](https://github.com/larsbx/arakelov-hodge-index).

## Status

| Layer | Statement | Status |
|---|---|---|
| `Zariski` | `zariski`: symmetric, off-diag ≥ 0, `M m = 0`, `m > 0` ⇒ `vᵀMv ≤ 0` | proved, all `n` |
| | `zariski_eq`: `vᵀMv = 0` ⇒ `vᵢ/mᵢ = vⱼ/mⱼ` on every edge | proved |
| | `negDef_drop0`: connected fibre minus one component is negative **definite** | proved |
| `Multiplicative` | `I_N` (cycle, `Ã_{N−1}`): semidefinite, not definite | proved, all `N ≥ 3` |
| | `path_negDef`: `A_n` negative definite | proved, all `n ≥ 2` |
| `Kodaira` | II\*, III\*, IV\*, I₀\*, IV, III: Zariski + isotropic `δ` | proved (`decide`) |
| | deleting identity component ⇒ E₈, E₇, E₆, D₄, A₂, A₁ negative definite | proved (integral LDLᵀ certs) |
| `Restrict` | definiteness passes to sub-configurations; no affine sub-configuration | proved |
| `Graph` | (−2)-graphs: kernel criterion via neighbour lists | proved |
| `Dtilde` | `I_n*` (D̃_{n+4}): semidefinite, isotropic, not definite | proved, all `n ≥ 1` |
| | `D_negDef`: `D_{n+4}` negative definite | proved, all `n ≥ 1` |
| `ADE` | `ADE.negDef`: **every** Aₙ, Dₙ, E₆, E₇, E₈ is negative definite | proved |
| | `Affine.isotropic`: **every** Ãₙ, D̃ₙ, Ẽ₆, Ẽ₇, Ẽ₈ has a nonnegative isotropic null root | proved |
| | `negDef_avoids_affine`: a definite (−2)-configuration dominates no affine diagram | proved |
| | `ADE.Combinatorial`: integral, connected, affine-free ⇒ definite | proved (`ADE.combinatorial`, in `Classify`) |
| | `negDef_iff_no_affine`: definite ⇔ affine-free | proved, unconditional as `negDef_iff_no_affine'` |
| | `rational_path_not_negDef`: integrality cannot be dropped | proved (non-definiteness half) |
| `Dichotomy` | `negDef_iff_no_pseudoFibre`: integral (−2)-config is definite ⇔ it carries no effective `u ≠ 0` with `u·Cᵢ ≥ 0` on its support | proved, no classification |
| | `ADE.combinatorial_of_pseudoFibre`: `ADE.Combinatorial` follows from `PseudoFibre.ContainsAffine` | proved |
| | `PseudoFibre.ContainsAffine`: every pseudo-fibre contains an affine configuration | proved (`pseudoFibre_containsAffine`) |
| `Witness` | `negDef_of_witness`: `x > 0`, `Gx ≤ 0`, strict somewhere, connected ⇒ definite | proved |
| | `witness_excludes_pseudoFibre`: a witness and a full-support pseudo-fibre cannot coexist | proved |
| `Search` | support graph of a pseudo-fibre; `nb`: a non-backtracking walk is injective or contains a cycle (Ãₘ) | proved |
| `Walk` | walks along degree-2 vertices; `growth`: `(p+1)u(w₁) ≤ p·u(w₀)` along a leaf arm; `findBranch` | proved |
| `Star` | `dtilde_found`: a walk between two degree-3 vertices dominates D̃ₖ₊₄ | proved |
| `Estar` | `tstar`: three disjoint arms embed Ẽ₆/Ẽ₇/Ẽ₈ (label tables checked by `decide`) | proved |
| `Classify` | `pseudoFibre_containsAffine`; **`negDef_iff_no_affine_any`**: an integral (−2)-configuration is negative definite ⇔ it contains no affine Kodaira configuration | proved |
| `ClassifyWitness` | `WitnessProof.pseudoFibre_containsAffine`: second proof via the dual witness — centre `1`, depth `j` on an arm of length `p` gets `(p+1−j)/(p+1)`, so `Gx = 0` on arms and `(Gx)(c) = 1 − ∑ 1/(p+1)`; otherwise Ẽ₆/Ẽ₇/Ẽ₈ embed | proved |
| | `WitnessProof.Setup.closed_witness`: witness on a support subset closed under support edges excludes the pseudo-fibre | proved |
| | `WitnessProof.negDef_iff_not_containsAffine`: definite ⇔ affine-free, no connectivity | proved |
| `SpecZ` | `ArithSurface.vertical_negDef`: every fibre's (−2)-configuration is definite | proved |
| | `F1Square K`: interface of `Spec ℤ ×_{𝔽₁} Spec ℤ` (pairing in an ordered field `K`, rulings, Hodge index) | **hypothesis** |
| | `F1Square.avoids_kodaira/avoids_cycle`: orthogonal (−2)-configs contain no affine diagram | proved *conditional on* `F1Square.hodge` |
| `Weil` | `weilHodge_iff`: for `g ≥ 0`, Hodge index on `⟨F₁, F₂, Δ, Γ⟩` (Weil's Gram matrix) ⇔ `(N − q − 1)² ≤ 4g²q`; pure algebra, attained at `(q, g, N) = (4, 1, 9)` | proved |
| | `F1Square.Weil`: diagonal, Frobenius graph and span-level Hodge index on an `F₁`-square | **hypothesis** |
| | `F1Square.Weil.bound`: the RH-type bound | proved *conditional on* `F1Square.Weil` |
| `F1Linear` | `spanHodge_iff`: for a Gram matrix of classes plus rulings (`F₁² = F₂² = 0`, `F₁·F₂ = 1`), Hodge index on the span ⇔ the projected kernel `Cᵢ·Cⱼ − (Cᵢ·F₁)(Cⱼ·F₂) − (Cᵢ·F₂)(Cⱼ·F₁)` is negative semidefinite; pure algebra | proved |
| | `F1Square.Linear`: sums, `K`-multiples, bilinear symmetric pairing, ruling numerics, nonzero-square classes independent | **hypothesis** |
| | `Linear.kernel_negSemiDef`: for any classes, e.g. `Δ, Γ_{λ₁}, …, Γ_{λ_k}`, the projected kernel is semidefinite (finite Weil positivity) | proved *conditional on* `F1Square.hodge` + `Linear` |
| | `Linear.weilHodge`, `Linear.weil_bound`: any `Δ, Γ` with Weil's numerics give `WeilHodge` and `(N − q − 1)² ≤ 4g²q` | proved *conditional on* `F1Square.hodge` + `Linear` |
| `Realize` | `latticeSquare`, `latticeLinear`: a symmetric matrix with two rulings and `D ⊥ F₁, F₂ ⇒ D² ≤ 0` is a linear `F₁`-square (numerical independence; strictness via `radical`) | proved |
| | `weil_realizable`: for `g ≥ 0`, some linear `F₁`-square has classes `Δ, Γ` with Weil's numerics **iff** `(N − q − 1)² ≤ 4g²q`. The interface imposes exactly the bound | proved |
| | `kernel_realizable`: a ruled Gram matrix of classes `C₁, …, C_k` is realized in some linear `F₁`-square **iff** its projected Frobenius kernel is negative semidefinite. The interface imposes exactly finite Weil positivity | proved |
| `Countermodel` | `hodge_not_imp_weilHodge`: abstract `F1Square.hodge` does **not** imply `WeilHodge`. Four named classes with `weilGram 4 1 10`: none is orthogonal to both rulings, so `hodge` is vacuous, yet `weilVec 4 5 2` has `Q = 18` | proved |
| | `indep_one_needed`: closure under combinations and a bilinear pairing are not enough either. Without `indep_one`, `WeilHodge 4 1 10` still fails | proved |

## Open, in order
1. ~~`I_n*` for all `n`~~ done (`Dtilde`).
2. ~~`ADE.Combinatorial`~~ done (`Classify`): the lattice-level ADE classification is
   complete. Proof: a pseudo-fibre's support either has an entry ≥ 2 (Ã₁), a vertex
   of degree ≥ 4 (D̃₄), or a cycle (Ãₘ); or a degree-3 vertex whose three arms
   either reach another degree-3 vertex (D̃) or end in leaves. Pseudo-fibre growth
   along leaf arms then forces `∑ 1/(p+1) ≤ 1`, which gives Ẽ₆/Ẽ₇/Ẽ₈.
3. ~~A test instance of `F1Square` from an Arakelov surface~~ done in the Mathlib side
   repository [arakelov-hodge-index](https://github.com/larsbx/arakelov-hodge-index):
   `ArakelovData.toF1Square : F1Square ℝ` (Faltings–Hriljac and `ĥ ≥ 0` as hypotheses;
   `ℙ¹_ℤ` and its blow-ups unconditional).
4. The missing input: classes playing the role of graphs of Frobenius. `Weil` fixes what
   they must satisfy: `F1Square.Weil`'s Gram matrix and span-level Hodge index give the
   bound (`F1Square.Weil.bound`); conversely the bound is exactly that Hodge index.
   With the linear structure of `F1Square.Linear`, `hodge` implies it (`Linear.weilHodge`),
   and for any finite family of Frobenius graphs it gives a semidefinite projected kernel.
   By Weil's criterion (1952, not formalised here) semidefiniteness of the full
   explicit-formula kernel is RH for ζ. Conversely `weil_realizable` shows the
   interface is consistent with any `(q, g, N)` obeying the bound, so it rules out
   nothing more; `kernel_realizable` says the same for any finite family of classes:
   realizable iff the projected kernel is semidefinite. What is missing is the classes themselves.

## Build / test
```
lake build        # Lean 4.36.0, no dependencies
./test/run.sh     # axiom audit, no-sorry check, mutants must be rejected
python3 gen/certs.py SpecZNeg2/Kodaira.lean   # regenerate certificates
```
