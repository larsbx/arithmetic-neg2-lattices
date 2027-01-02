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
| R7 | One weak-Hodge constructor: `BilinSpace`, `WeakF1`; the lattice and Arakelov models are instances (N2) | L + M | unconditional | #13, side #5 |
| R8 | Weil's criterion as a hypothesis: `riemannHypothesis_of_weak_realization` (one-way bridge) and `realization_iff_RH : WeilCriterion → (Realization ↔ RiemannHypothesis)`, with formal-conjectures' statement verbatim; `B(f,g) = K(f ⋆ ǧ)` bilinear and symmetric on `T` | M + C | conditional on `WeilCriterion` (a hypothesis); the classes are not constructed (N6) | side #7, #6 |
| R9 | Weil's criterion proved (ported palomar proof): `WeilF1.weilCriterion`, so `realization_iff_riemannHypothesis : Realization ↔ RiemannHypothesis` holds with no hypothesis | M | unconditional; third-party proof, kernel-checked | side #8 |

R5 closes the interface question. For any finite family of classes, the interface
imposes **exactly** finite Weil positivity. Dropping the linear structure or
`indep_one` loses even that.

## Next obligations, in order

### N1 · Re-pin the side repository (M, small) — done
arakelov-hodge-index was moved off `9e38cfe` in side #4, so it sees `Realize`,
`Countermodel` and `kernel_realizable`. Side #5 carries the current pin, core `705d563`.
`lake build` and `./test/run.sh` are green there.

### N2 · One constructor for weak-Hodge models (L + M) — done
`BilinSpace K` (`Bilin.lean`) is the minimal bilinear intersection-space interface.
`WeakF1 K` (`WeakHodge.lean`) adds rulings and the weak Hodge index, and proves
`radical`, `toF1Square` and `toLinear` once. Both models are now one-line instances:
- `latticeSquare` and `latticeLinear` here (#13);
- `ArakelovData.toF1Square = toWeak.toF1Square` in the side repository, which pins
  core `705d563` and no longer has its own `radical` (side #5).

### N3 · Weil's criterion as a named hypothesis: realization ⇔ RH (M + C) — done (side #7, #6)
Side #7 (merged) proves the one-way bridge: a projected realization plus its own
`WeilCriterion` (complex test functions in log coordinates) gives RH
(`riemannHypothesis_of_weak_realization`). The target below is an **equivalence**. It lives in
arakelov-hodge-index (`WeilEquivalence.lean`, side #6, merged), with no new repository or dependency.
- `T`: smooth, compactly supported `g : ℝ → ℝ` with `∫ g e^{x/2} = ∫ g e^{-x/2} = 0`.
- `ǧ x = g (-x)` and `K h = weilArchimedean h + Σ_p weilNonArchimedean p h`. These are the
  definitions of google-deepmind/formal-conjectures, `RiemannHypothesisEquivalents`.
- `WeilCriterion`: that file's `weil_positivity_criterion` statement, word for word, as a
  named `Prop` **hypothesis** (C; Weil 1952).
- `Realization`: a linear `F1Square ℝ` with classes `Γ_g` (`g ∈ T`), `Γ_g ⊥ F₁, F₂` and
  `Γ_f · Γ_g = K(f ⋆ ǧ)`.

To prove:
- **(a)** `Realization → ∀ g ∈ T, K(g ⋆ ǧ) ≤ 0`;
- **(b)** the converse, through a `WeakF1 ℝ` on `T × ℝ²`;
- **(c)** `WeilCriterion → (Realization ↔ RiemannHypothesis)`.

**Correction.** An earlier version of this entry said the finite-to-full step was the
content. It is not. For (a) one class is enough (`Linear.sq_nonpos`), because `K(g ⋆ ǧ)`
is already the square of the single class `Γ_g`. The work is in (b): `K(f ⋆ ǧ)` must be
shown **bilinear and symmetric** on `T`. That needs the Archimedean integral to converge,
the prime sums to be finite, and `K` to see only the even part of `f ⋆ ǧ`.

**Acceptance:** `lake build` and `test/run.sh` pass, with only the three standard axioms
and no `sorry`. `WeilCriterion` appears only as a hypothesis, and a wrong-sign mutant is
rejected.

### N4 · Formalise Weil's criterion (C → M) — done (side #8)
arakelov-hodge-index `WeilProof/` holds the 67 proof modules of
[QuantQJ/palomar-weil-criterion](https://github.com/QuantQJ/palomar-weil-criterion) at `1c9ff2d`
(Apache-2.0). They are ported from Lean and Mathlib `v4.35.0` to `v4.36.0` with two Mathlib lemma
renames (`integral_finset_sum` → `integral_finsetSum`, `continuous_finset_sum` →
`continuous_finsetSum`) and no other change (`WeilProof/PORTING.md`).
- `WeilF1.weilCriterion : WeilCriterion` is `FleetWeilCriterion.weil_positivity_criterion`; the
  two statements are formal-conjectures' text verbatim.
- `WeilF1.realization_iff_riemannHypothesis : Realization ↔ RiemannHypothesis` has no hypothesis.
- `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`. The mutant
  `WrongCriterionSign` is rejected.

**Trust.** The port is about 17.8k lines of third-party proof. The Lean kernel checks it, but
it has not been reviewed by hand here.

**Scope.** The criterion of side #7 (`ArakelovHodge.Weil.WeilCriterion`, over complex test
functions) is a different statement and stays a hypothesis there. Nothing here proves RH or
constructs a realization (N6).

### N5 · Arakelov genus ≥ 1 (M, tracking only)
Faltings–Hriljac and `ĥ ≥ 0` stay hypotheses of `ArakelovData` until Mathlib has
Néron–Tate heights. No action is planned.

### N6 · The classes themselves (G, open)
This means constructing `Δ` and `Γ_λ` on a genuine `Spec ℤ ×_{𝔽₁} Spec ℤ`, for
example via Connes–Consani. Any construction must deliver:
- a linear structure;
- `indep_one` (`indep_one_needed`);
- a semidefinite projected kernel (`kernel_realizable`).

With N3 and N4, such a construction gives RH: `Realization ↔ RiemannHypothesis` is a
theorem. Without the construction, the ladder stops at R9.

## Rules for updating this file

- Add a rung only for merged work, and cite the PR.
- Change an obligation's kind only when its proof route changes.
- Historical snapshots are kept below this line with their dates, not edited in place.
