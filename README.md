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
| `SpecZ` | `ArithSurface.vertical_negDef`: every fibre's (−2)-configuration is definite | proved |
| | `F1Square`: interface of `Spec ℤ ×_{𝔽₁} Spec ℤ` (pairing, rulings, Hodge index) | **hypothesis** |
| | `F1Square.avoids_kodaira/avoids_cycle`: orthogonal (−2)-configs contain no affine diagram | proved *conditional on* `F1Square.hodge` |

## Open, in order
1. `I_n*` for all `n` (D̃_{n+4}): general family, via `negDef_drop0`.
2. Combinatorial half of ADE: every connected graph that is not ADE contains an affine
   sub-diagram. With `Restrict`, this yields the full classification.
3. Test instance of `F1Square`: an Arakelov surface (Faltings–Hriljac Hodge index).
4. The missing input: classes playing the role of graphs of Frobenius.

## Build / test
```
lake build        # Lean 4.36.0, no dependencies
./test/run.sh     # axiom audit, no-sorry check, mutants must be rejected
python3 gen/certs.py SpecZNeg2/Kodaira.lean   # regenerate certificates
```
