# Relative invariant subspaces

Private Lean 4 companion to Tsz-Kin Chan’s *A Negative Answer to the Relative Invariant Subspace Problem for Type II and III Factors*.

**Research status.** The proof of polynomial transfer (Proposition 3.2) is implemented for concrete operators with weak operator convergence on projections. The rest of the project includes conditional results and component lemmas. Theorem 1.1 remains conditional. No general theorem producing a counterexample in every prescribed factor is certified here.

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
- Prioritize the polar support estimates and the mixed tensor coefficient calculation, then instantiate the selected powers for the measurable rotation. On the infinite side, prove the endpoint identification and the matrix coefficient lift before using any type III classification input.
