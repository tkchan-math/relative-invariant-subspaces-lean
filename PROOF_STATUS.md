# Article-level verification

*A Negative Answer to the Relative Invariant Subspace Problem for Type II and III Factors*

Source dated 12 December 2026. SHA-256 `0d096729538424b71b69c8901da6f0cb91536a02c2dc5d39aadb22165eca7963`

**Theorem 1.1 is still open in this project.** The register covers fourteen numbered results and one remark. It does not certify every sentence in the manuscript. A checked proposition here always has the hypotheses printed by Lean.

- **Verified** means the stated implication follows directly from the article's hypotheses, possibly using fewer of them.
- **Verified modulo references** means the mathematical implication has been proved for explicitly described standard models or reference inputs. The [reference ledger](REFERENCES.md) gives the required substitutions. Compatibility with the printed sources is a human check. Lean does not read the papers or construct those models automatically.
- **Partially verified** means at least one original step or required application remains outside the checked proof. A theorem assuming the entire missing step never upgrades the entry.
- **Unverified** means no substantive part of that result has a checked proof yet.

| LaTeX label | Article | Coverage | Declarations in `Relative` | Scope and remaining obligations |
|---|---|---|---|---|
| `thm:main` | Theorem 1.1 | Partially verified | `RelativeWitness` `concrete_rotation` `transfer` `prescribed_targets` | Concrete finite transfer and the amplified criterion are available. Realize the rotation data, the properly infinite embeddings and the expected hyperfinite containment for every prescribed target. |
| `lem:trace` | Lemma 2.1 | Verified modulo references | `FiniteTrace` `PolarLaw` `FiniteTrace.lower` `FiniteTrace.test_bounds` `FiniteTrace.comparison` | [T](REFERENCES.md#t). The full inequality follows from normalized tracial norm laws and ordinary polar decomposition. Positivity on the high range is expressed by its trace quadratic forms. |
| `prop:finite` | Proposition 2.2 | Verified modulo references | `CoarsePowers` `CoarseTest` `total_weak_limit` `coarse_limits` `coarse_norm_limit` `unitary_cut` `coarse_defect` `coarse_localization` `concrete_finite` | [C](REFERENCES.md#c). The coarse correspondence is given in elementary tensor coordinates. The proof derives the mixed limit, defect estimate for every smaller threshold, and lattice equality. |
| `lem:rotation` | Lemma 2.3 | Partially verified | `rotation_carry` `rotation_floor` `floor_remainder` `prefix_range` `rotation_ranges` `block_cost` `cost_gap` `rotation_roots` `periodic_limit` `half_crossing` `half_limit` `cost_ratio` | Instantiate the measurable infinite product, almost-everywhere tail and first crossing, periodicity, Fourier phases and operator order bounds on the same rotation. |
| `rem:free` | Remark 2.4 | Partially verified | `half_defect` | The constant is proved at t = 1/2. The reduced-word Hilbert bimodule isomorphism for the first copy of R remains to be checked. |
| `thm:proper` | Theorem 3.1 | Partially verified | `common_element` `copy_base` `reduce_to_flips` | The measured witness and its generation transport to an amplified target. Construct the base flips in each target, the injective CAR map and the expected factor with the specified subtype. |
| `prop:transfer` | Proposition 3.2 | Verified | `FaithfulBimodule` `FaithfulBimodule.cancel` `range_cut` `cancel_dense` `polynomial_transfer` `UltraLimit.weak` `ultra_transfer` | Concrete Hilbert space operators. The proof uses only the indicated bimodule and faithfulness laws. Ultraweak convergence on all elements is reduced to weak convergence on projections. |
| `lem:split` | Lemma 3.3 | Verified modulo references | `SplitTower` `contraction_power_error` `polyBlock_error` `split_step` `split_universal` `endpoint_columns` `signed_site` `represented_split` | [S](REFERENCES.md#s). The polynomial is chosen in the inductive limit before the measure. Only the finite Split, earlier tower budgets and signed coordinates are supplied. |
| `prop:reduce` | Proposition 3.4 | Verified modulo references | `NormalCopy` `Slices` `copy_base` `matrix_lift` `lift_conjugations` `reference_cutoff` `cutoff_limit` `reduce_to_flips` | [A](REFERENCES.md#a). Both conclusions are proved in the matrix-entry model from the measured source result, base flip hypothesis and the specified spatial tensor identities. No amplified weak limit is assumed. |
| `prop:cartan` | Proposition 4.1 | Partially verified | `controlled_flip` `disjoint_signs` | Supply the measured coordinates, state preservation and the common normal automorphism from disjoint blocks. The GNS convergence in Lemma 4.3 is still needed. |
| `lem:averages` | Lemma 4.2 | Verified modulo references | `closed_vector_image` `minimum_fixed` `central_vanishing` `kernel_fixed` `central_projections` | [V](REFERENCES.md#v). A minimum-norm proof on the underlying real Hilbert space uses compact kernel disks, central projections and normal GNS vector coefficients. |
| `lem:signs` | Lemma 4.3 | Partially verified | `tail_commutant` `walsh_cancel` `sign_moment` `sign_variance` `off_diagonal_bound` `choose_signs` `disjoint_signs` | Derive decay of the mask costs from cylinder mass and pinching for the actual coefficients, extend to all GNS vectors, and recover ultraweak convergence. |
| `lem:cartandiag` | Lemma 5.1 | Partially verified | `tail_commutant` `orthogonal_cost` `diagonal_cost` `choose_diagonal` `diagonal_maximal` | The finite selection proof uses orthogonal traceless diagonals. Instantiate that family on the matrix bimodule, iterate the selection and prove Cartan regularity of the product diagonal. The displayed Haar identity is not checked. |
| `prop:structure` | Proposition 5.2 | Partially verified | `core_restriction` `disjoint_cuts` `crossed_commutant` `modular_normalizer` | The core, Fourier and modular-normalizer implications are checked. Supply the discrete decomposition and central separating sets, assemble the expectation, prove factoriality and exclude type I. The other two cases need Lemma 5.1. |
| `prop:nonsep` | Proposition 6.1 | Partially verified | `separated_predual` `scalar_center` `scalar_from_corners` `tensor_reducing` `gns_reducing` `unused_coordinate` | The proofs use finite-corner expectations, single-site test functionals and a dense tensor core. Supply the common uncountable product model, its state, and preservation of the required type. |

## Interpreting the result

The old `FiniteEstimates`, `endpoint_limit` and `simultaneous_transfer` interfaces remain useful as intermediate lemmas. Read `concrete_finite` and `reduce_to_flips` for the stronger results. In `coarse_defect`, fixing the projection precedes choosing a threshold and passing to the tail. This includes the case of infinite lower limit. A zero right-hand side follows from nonnegativity. No uniform estimate on moving projections is claimed.

For Proposition 3.2, put b = E(p). The identity ab = 0 iff ap = 0 for a in the smaller algebra shows that the range projection of b is nonzero and invariant. Hence b has dense range, as does T. Polynomial compression gives norm convergence to zero of (1−p)T²dₖp. Multiplying by the bounded dₖ* and passing to matrix coefficients gives (1−p)T²b = 0. Dense range implies p = 1. This proof avoids square roots.

The version hash ties these judgments to one manuscript. The check scripts verify the inventory, Lean build and transitive axiom dependencies. Semantic correspondence between standard models and the external literature is documented separately.
