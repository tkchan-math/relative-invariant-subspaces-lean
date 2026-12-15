# Relative invariant subspaces

Lean 4 companion to Tsz-Kin Chan’s *A Negative Answer to the Relative Invariant Subspace Problem for Type II and III Factors* ([arXiv:2612.20029](https://arxiv.org/abs/2612.20029)).

**Verification status.** The [statement inventory](PROOF_STATUS.md) covers all fifteen entries. Proposition 3.2 is proved directly. The other fourteen results are proved modulo the [reference ledger](REFERENCES.md). This includes the applications in Theorems 1.1 and 3.1. The external constructions and the identification of their hypotheses remain a human responsibility.

Read [Article.lean](Relative/Article.lean) first. `article_main` takes `ReferenceData M` and yields `MainConclusion M`. It does not construct the data for every separable-predual factor in Lean. [The model table](REFERENCES.md#m) gives the substitutions for the four cases. Each input is stronger than a factor type label. A successful build alone cannot certify that these inputs hold in a proposed realization.

Start with the [statement inventory](PROOF_STATUS.md). It includes each numbered result, its LaTeX label, the relevant declarations and the reference inputs. The manuscript itself stays outside the repository.

## Verify locally

Use Git, Python 3 and elan. The toolchain and mathlib are pinned to 4.34.1. From the root of the checkout, run

```sh
lake exe cache get $(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' Relative/*.lean | sort -u)
./scripts/verify.sh
```

The first command downloads public mathlib build data. The second checks module and declaration coverage, builds the Lean root with warnings treated as errors, then inspects transitive axiom dependencies and checks 28 intermediate results in the proof of `article_main`. The allowed list consists of `propext`, `Classical.choice` and `Quot.sound`. Explicit mathematical assumptions remain visible in each declaration.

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
| 2 | [Visits](Relative/Visits.lean), [Charges](Relative/Charges.lean), [Fourier](Relative/Fourier.lean) | Tail hits, stopping times, measurable weights and both L¹ limits |
| 2 | [RotationModel](Relative/RotationModel.lean), [RotationLemma](Relative/RotationLemma.lean) | The standalone rotation lemma and its application to the fixed-projection estimate |
| 3–5 | [Factors](Relative/Factors.lean), [Discrete](Relative/Discrete.lean) | Subfactor predicates, selection, core restriction and the III₀ argument |
| 3–5 | [Proper](Relative/Proper.lean), [Binary](Relative/Binary.lean) | One injective star homomorphism, site selection and the generated algebra |
| 1 | [Article](Relative/Article.lean) | The two routes, the reference inputs and the main conclusion |

## Verify on GitHub

Maintainers can open [Verify Lean](https://github.com/tkchan-math/relative-invariant-subspaces-lean/actions/workflows/verify.yml), select **Run workflow**, choose the branch and start the run. The [workflow](.github/workflows/verify.yml) runs only on manual request in the original public repository. It uses read-only access to repository contents and publishes no artifacts.

Check that the `check` job completed successfully for the intended commit. The hosted runner verifies the Lean project and statement inventory. The optional manuscript hash and label check requires a local copy of the TeX file.

## Maintain the repository

1. For pushes to the original repository, review the [pre-push hook](.githooks/pre-push) and run `git config --local core.hooksPath .githooks` in each clone. The hook requires the HTTPS origin and GitHub CLI signed in as `tkchan-math`. Anyone can [verify locally](#verify-locally) without enabling the hook.
2. Add declarations under the `Relative` namespace. Import each module in [Relative.lean](Relative.lean). Keep outside results as explicit hypotheses. Update the label register and review the hypotheses, operator, projection lattice and quantifier order.
3. When the manuscript changes, compare the mathematical statements first. Update the recorded SHA-256 only after reviewing coverage. Run `./scripts/verify.sh`.
4. Commit the intended files and push the checked-out branch from a clean working tree. The hook checks the GitHub account, remote URL, repository ID, public visibility, fork status and push permission before running verification.
5. After a push, compare `git rev-parse HEAD` with the remote branch and confirm that `gh repo view --json visibility` reports `PUBLIC`.

## External projects

- The [earlier CAR formalization](https://github.com/tkchan-math/invariant-projections-lean/tree/2a25be875892f6ee4d0b4e5201d52d31d90256ea) treats a generating image in the smaller algebra. This project isolates the condition on all projections of the ambient algebra. The prototypes share the elementary polynomial argument. The earlier project is not a build dependency.
- The [measurable rotation proof](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/IrrationalRotation/Rotation/CircleMeasurableObstruction.lean) uses the matching one-sided obstruction. The parameter, weight, cocycle and obstruction substitutions are recorded in [R](REFERENCES.md#r). The external Lean development is separate from this build.
