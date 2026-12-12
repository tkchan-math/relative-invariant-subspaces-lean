# Relative invariant subspaces

Private Lean 4 companion to Tsz-Kin Chan’s *A Negative Answer to the Relative Invariant Subspace Problem for Type II and III Factors*.

**Research status.** Theorem 1.1 remains partial. The current target is to verify the original mathematical implications of the paper using established input results. Proposition 3.2 is proved directly. Lemmas 2.1, 3.3, 4.2, 4.3, 5.1 and Propositions 2.2, 3.4, 4.1, 6.1 have proofs in explicit models with documented outside inputs. The other five entries have component proofs only. See the [reference ledger](REFERENCES.md) for the exact distinction between a machine-checked implication and a manual identification of the input data.

Start with the [statement inventory](PROOF_STATUS.md). It includes each numbered result, its LaTeX label, the relevant declarations and the outstanding proof obligations. The manuscript itself stays outside the repository.

## Verify locally

Use Git, Python 3 and elan. The toolchain and mathlib are pinned to 4.34.1. From the root of the checkout, run

```sh
lake exe cache get $(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' Relative/*.lean | sort -u)
./scripts/verify.sh
```

The first command downloads public mathlib build data. The second checks module and declaration coverage, builds the Lean root with warnings treated as errors, then inspects transitive axiom dependencies. The allowed list consists of `propext`, `Classical.choice` and `Quot.sound`. Explicit mathematical assumptions remain visible in each declaration.

To bind verification to a local paper revision, set `git config --local relative.manuscript /absolute/path/to/RelativeInvariantSubspaces.tex`. The comparison checks the complete file hash and the ordered labels. It does not decide whether a proof faithfully translates the paper.

## Proof map

| Module | Role |
|---|---|
| [Basic](Relative/Basic.lean) | Relative witness, invariant powers, ordinary polynomials and norm estimates |
| [Transfer](Relative/Transfer.lean) | Range projection, faithful bimodule cancellation and the proof of Proposition 3.2 |
| [Endpoint](Relative/Endpoint.lean) | Polynomial approximation under finite Split and coefficient bounds |
| [Finite](Relative/Finite.lean) | Cyclic trace identity and localization from comparison estimates |
| [Rotation](Relative/Rotation.lean) | First crossing, tail costs, power-root bounds and finite transfer |
| [Amplification](Relative/Amplification.lean) | Weak limits with moving cutoffs and conditional transfer to prescribed targets |
| [Auxiliary](Relative/Auxiliary.lean) | Averaging, sign selection, Fourier modes and countable support |
| [Structure](Relative/Structure.lean) | Local conjugation, diagonal commutant and GNS approximation |
| [Applications](Relative/Applications.lean) | Exact quantitative constant and simultaneous conditional conclusions |

### Article proofs and extensions

| Section | Files | What to read first |
|---|---|---|
| 2 | [Comparison](Relative/Comparison.lean), [Coarse](Relative/Coarse.lean), [Localization](Relative/Localization.lean) | The trace inequality, mixed limit, quantitative defect and lattice equality |
| 2 | [Arithmetic](Relative/Arithmetic.lean) | The rotation carry, prefix budget and periodic tests |
| 2–4 | [Assembly](Relative/Assembly.lean) | Trace on the concrete factor, column formulas and fixed vectors |
| 3 | [Split](Relative/Split.lean), [Coefficients](Relative/Coefficients.lean), [Reduction](Relative/Reduction.lean) | Uniform polynomial construction, matrix slices, amplified lattice and generation |
| 4 | [Cylinder](Relative/Cylinder.lean), [Sites](Relative/Sites.lean) | One sign sequence for all operators and one spatial automorphism for all selected sites |
| 4–5 | [Central](Relative/Central.lean), [Tail](Relative/Tail.lean), [Walsh](Relative/Walsh.lean) | Vanishing by minimum norm, tail commutants and exact sign moments |
| 5 | [Diagonal](Relative/Diagonal.lean), [Selection](Relative/Selection.lean), [Core](Relative/Core.lean) | Infinite diagonal selection, ambient maximal abelianness and discrete crossed product arguments |
| 4, 6 | [Product](Relative/Product.lean), [Realization](Relative/Realization.lean) | GNS convergence, nonseparability, finite-corner center and tensor support |

## Maintain the private repository

1. On a new clone, run `git config --local core.hooksPath .githooks` after reviewing the hook. Set the optional manuscript path above. The hook uses the authenticated GitHub CLI and the HTTPS origin of this particular private repository.
2. Add declarations under the `Relative` namespace. Import each module in [Relative.lean](Relative.lean). Keep outside results as explicit hypotheses. Update the label register and review the hypotheses, operator, projection lattice and quantifier order.
3. When the manuscript changes, compare the mathematical statements first. Update the recorded SHA-256 only after reviewing coverage. Run `./scripts/verify.sh`.
4. Commit the intended source files. Push the current branch with a clean checkout. The pre-push hook checks the GitHub account, remote URL, repository ID, private visibility and permissions. It runs the verification again on the current checkout. Hooks are local to each clone.
5. After a push, compare `git rev-parse HEAD` with the remote branch and confirm `gh repo view --json isPrivate,visibility`. Keep the project separate from the earlier public companion.

[GitHub Actions](.github/workflows/verify.yml) is manual. Run **Verify Lean** from the Actions tab when hosted runners are available. The job checks the repository ID and privacy, uses read-only repository contents permission and publishes no artifacts. The local check works independently of Actions.

## Dependencies and next steps

- The [earlier CAR formalization](https://github.com/tkchan-math/invariant-projections-lean/tree/2a25be875892f6ee4d0b4e5201d52d31d90256ea) treats a generating image in the smaller algebra. This project isolates the condition on all projections of the ambient algebra. The prototypes share the elementary polynomial argument. The earlier project is not a build dependency.
- The [measurable rotation proof](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/IrrationalRotation/Rotation/CircleMeasurableObstruction.lean) uses the matching one-sided obstruction. Its operator, full parameter sequence and representation must still be connected to our estimates. It is not linked into the checked build.
- The next two tasks are to instantiate the rotation estimates in the measurable model and to assemble the type III structural applications, especially the discrete decomposition for III₀. Then check the remaining applications of the two main criteria. Maintain the [reference ledger](REFERENCES.md) whenever a statement changes status.
