# Proof ladder

**Snapshot 2026-12-24.** `main` is at `00aaefc` (#11). The Mathlib side repository
[arakelov-hodge-index](https://github.com/larsbx/arakelov-hodge-index) is at `4477f4e`
(#2) and pins this repository at `9e38cfe` (#8).

Every obligation has one of four kinds, and the kinds are kept apart:

| kind | meaning | where |
|---|---|---|
| **L** | formal, core Lean 4.36 only | this repository |
| **M** | formal, Mathlib | arakelov-hodge-index, or a new side repository |
| **C** | classical theorem, cited; formalising it is optional | stated as a named hypothesis when used |
| **G** | geometric realization, an open research problem | not a formal target; the interfaces say what it must deliver |

Nothing on this ladder proves RH, and nothing here constructs
`Spec ℤ ×_{𝔽₁} Spec ℤ`. Each rung is either unconditional or conditional on named
hypotheses.

## Climbed rungs

| rung | result | kind | status | PRs |
|---|---|---|---|---|
| R1 | Integral (−2)-lattices: Zariski, Kodaira fibres, `ADE.negDef`, `negDef_iff_no_affine_any` (two independent proofs) | L | unconditional | #3, #4, #5 |
| R2 | `F1Square K` over any ordered field; orthogonal (−2)-configurations avoid affine diagrams | L | conditional on `F1Square.hodge` | #8 |
| R3 | `weilHodge_iff`: Hodge index on `⟨F₁, F₂, Δ, Γ⟩` ⇔ `(N − q − 1)² ≤ 4g²q` | L | unconditional algebra | #6 |
| R4 | `F1Square.Linear`, `spanHodge_iff`, `Linear.kernel_negSemiDef`, `Linear.weilHodge` | L | conditional on `hodge` + `Linear` | #7 |
| R5 | Sharpness and necessity: `weil_realizable`, `kernel_realizable` (realizable ⇔ projected kernel semidefinite); `hodge_not_imp_weilHodge`, `indep_one_needed` | L | unconditional | #9, #10, #11 |
| R6 | Arakelov test instance: `ArakelovData.toF1Square : F1Square ℝ`, `toLinear`; `ℙ¹_ℤ` and blow-ups | M | Faltings–Hriljac and `ĥ ≥ 0` are hypotheses; the genus-0 instances are unconditional | side #1, #2 |

R5 closes the interface question. For any finite family of classes, the interface
imposes **exactly** finite Weil positivity. Dropping the linear structure or
`indep_one` loses even that.

## Next obligations, in order

### N1 · Re-pin the side repository (M, small)
Move arakelov-hodge-index from `9e38cfe` to the current `main`, so it sees
`Realize`, `Countermodel` and `kernel_realizable`. **Acceptance:** `lake build` and
`./test/run.sh` stay green there.

### N2 · One constructor for weak-Hodge models (L, then M) — core half done
**Core (done):** `Bilin.lean` adds `BilinSpace K`, the minimal bilinear intersection-space
interface, and `WeakHodge.lean` adds `WeakF1 K` with `radical`, `toF1Square` and
`toLinear`. `latticeSquare` and `latticeLinear` are now instances, and
`F1Square.Linear.comb` is `BilinSpace.comb`. The constructor is named
`WeakF1.toF1Square` rather than `F1Square.ofWeakHodge`. **Remaining (M):** the side
repository's half, below.

The step "non-strict Hodge index ⇒ strict Hodge index on numerically independent
families, via the radical" is proved twice:
- `radical` and `latticeSquare` here, on coordinate vectors;
- `ArakelovData.radical` and `toF1Square` in the side repository, on a Mathlib module.

**Acceptance:** `latticeSquare` (done) and the Arakelov `toF1Square` are one-line uses
of `WeakF1.toF1Square`, and the side repository's `radical` is deleted.

### N3 · Weil's criterion as a named hypothesis, with the conditional implication (M + C)
In a Mathlib side repository:
- Define a test-function class and Weil's explicit-formula functional `W`.
- State `WeilCriterion : RiemannHypothesis ↔ ∀ f, 0 ≤ W (f ⋆ f̃)` as a **hypothesis**
  (C; Weil 1952), using Mathlib's `RiemannHypothesis`.
- Prove: if a linear `F1Square ℝ` carries classes `Γ_f` whose projected kernel is
  `−W(fᵢ ⋆ f̃ⱼ)` for every finite family, then `WeilCriterion → RiemannHypothesis`.

The finite-to-full step is the content: positivity on every finite family is
positivity of the functional. **Acceptance:** the statement typechecks against
Mathlib, the implication is proved, and `WeilCriterion` and the realization
hypothesis appear in `#print axioms` only as hypotheses, never as axioms.

### N4 · Formalise Weil's criterion (C → M, optional)
This needs the explicit formula and zeros of ζ in Mathlib. It is large and out of
scope unless requested. Until then, N3's hypothesis is the interface.

### N5 · Arakelov genus ≥ 1 (M, tracking only)
Faltings–Hriljac and `ĥ ≥ 0` stay hypotheses of `ArakelovData` until Mathlib has
Néron–Tate heights. No action is planned.

### N6 · The classes themselves (G, open)
This means constructing `Δ` and `Γ_λ` on a genuine `Spec ℤ ×_{𝔽₁} Spec ℤ`, for
example via Connes–Consani. Any construction must deliver:
- a linear structure;
- `indep_one` (`indep_one_needed`);
- a semidefinite projected kernel (`kernel_realizable`).

With N3, such a construction plus Weil's criterion gives RH. Without the
construction, the ladder stops at R5.

## Rules for updating this file

- Add a rung only for merged work, and cite the PR.
- Change an obligation's kind only when its proof route changes.
- Historical snapshots are kept below this line with their dates, not edited in place.
