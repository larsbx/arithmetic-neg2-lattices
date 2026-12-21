# arithmetic-neg2-lattices

## SpecZNeg2 — negative-definite (−2)-configurations over Spec ℤ

Lean 4.36, **core only** (no Mathlib). Every theorem below is kernel-checked;
axioms are exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorry`,
no `native_decide`. Concrete checks run by `decide` on integer data.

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
| | `ADE.Combinatorial`: integral, connected, affine-free ⇒ definite | **open** (pure graph theory) |
| | `negDef_iff_no_affine`: definite ⇔ affine-free | proved *conditional on* `ADE.Combinatorial` |
| | `rational_path_not_negDef`: integrality cannot be dropped | proved (non-definiteness half) |
| `SpecZ` | `ArithSurface.vertical_negDef`: every fibre's (−2)-configuration is definite | proved |
| | `F1Square`: interface of `Spec ℤ ×_{𝔽₁} Spec ℤ` (pairing, rulings, Hodge index) | **hypothesis** |
| | `F1Square.avoids_kodaira/avoids_cycle`: orthogonal (−2)-configs contain no affine diagram | proved *conditional on* `F1Square.hodge` |

## Open, in order
1. ~~`I_n*` for all `n`~~ done (`Dtilde`).
2. `ADE.Combinatorial`: entries ≥ 2 give Ã₁; a cycle gives Ãₙ; degree ≥ 4 gives D̃₄;
   two branch vertices give D̃ₙ; a single branch with arms `(p,q,r)`,
   `1/(p+1)+1/(q+1)+1/(r+1) ≤ 1`, contains Ẽ₆/Ẽ₇/Ẽ₈; otherwise ADE.
   Needs permutation invariance of `NegDef` (follows from `Q_push`).
3. Test instance of `F1Square`: an Arakelov surface (Faltings–Hriljac Hodge index).
4. The missing input: classes playing the role of graphs of Frobenius.

## Build / test
```
lake build        # Lean 4.36.0, no dependencies
./test/run.sh     # axiom audit, no-sorry check, mutants must be rejected
python3 gen/certs.py SpecZNeg2/Kodaira.lean   # regenerate certificates
```
