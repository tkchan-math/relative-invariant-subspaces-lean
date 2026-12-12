# Proof status

*A Negative Answer to the Relative Invariant Subspace Problem for Type II and III Factors*

Source dated 12 December 2026. SHA-256 `0d096729538424b71b69c8901da6f0cb91536a02c2dc5d39aadb22165eca7963`

The table tracks the 14 numbered results and one remark. It describes mathematical coverage. A passing build certifies only the declarations with their stated hypotheses.

- **Direct** means a proof in concrete mathematical terms sufficient for the stated result. Read the last column for differences in packaging.
- **Conditional** means the conclusion follows from additional explicit input data. The missing instantiations are substantial.
- **Partial** means component results have been proved.
- **Open** means a formal proof for that entry is still outstanding.

| LaTeX label | Article | Coverage | Declarations in `Relative` | Scope and remaining obligations |
|---|---|---|---|---|
| `thm:main` | Theorem 1.1 | Conditional | `RelativeWitness` `transfer` `prescribed_targets` | Both transfer routes imply the ambient conclusion. The class of targets and the extra property of the chosen inclusion are parameters. One must still construct the data in each factor and identify that property with expected hyperfinite containment. |
| `lem:trace` | Lemma 2.1 | Partial | `trace_sandwich` `trace_gain` `trace_comparison` | The trace identity and comparison follow given the polar support equality and two order bounds. Polar decomposition, order estimates and the tracial norm bound remain. |
| `prop:finite` | Proposition 2.2 | Conditional | `FiniteEstimates` `coarse_component` `eventual_defect` `defect_constant` `finite_localization` `finite_transfer` | The exact lower bound is expressed using every smaller nonnegative threshold at a fixed projection. Derive the mixed tensor coefficient limit, the scalar comparison and the distance detector from a concrete coarse inclusion. |
| `lem:rotation` | Lemma 2.3 | Partial | `half_crossing` `half_limit` `cost_ratio` `roots_from_majorants` `rotation_transfer` | First crossing, trace limit, cost ratio and quasinilpotence from majorants are checked. The floor formula, ergodic majorants, Fourier cancellation and parameter identification remain. The rotation obstruction in the smaller algebra is a separate input. |
| `rem:free` | Remark 2.4 | Open | — | Realize the two free copies, verify the reduced word decomposition, and specialize the bound to the desired factor. |
| `thm:proper` | Theorem 3.1 | Conditional | `common_element` `simultaneous_transfer` | The same element works across the supplied family. Prove existence and identify the CAR embeddings, expected generated algebras and subtype conclusions. |
| `prop:transfer` | Proposition 3.2 | Direct | `FaithfulBimodule` `FaithfulBimodule.cancel` `range_cut` `cancel_dense` `weak_left_zero` `polynomial_transfer` | Concrete Hilbert space proof from the needed bimodule and faithfulness laws. Weak operator convergence on projections suffices. The connection from a bundled normal expectation and ultraweak convergence is mathematical, not a Lean coercion. |
| `lem:split` | Lemma 3.3 | Conditional | `square_error` `endpoint_bound` `endpoint_limit` | The limit uses a single polynomial sequence for all representations. Instantiate the finite Split estimate, coefficient and tail bounds, and identify the endpoint matrices in the measured model. |
| `prop:reduce` | Proposition 3.4 | Partial | `moving_coefficient` `cutoff_limit` `amplified_transfer` | Strong cutoff compression and transfer are proved after amplification. Prove the matrix-entry lifting from the base, tensor-product identification and generated algebra equality. |
| `prop:cartan` | Proposition 4.1 | Partial | `controlled_flip` | Verify the measured Cartan coordinates, realization by one normal automorphism and assembly of the flips. The local involution and sign conjugation formula are checked. |
| `lem:averages` | Lemma 4.2 | Partial | `averages_zero` | Extend vanishing from scalar coefficients on a dense subspace to strong convergence. Construct the Haar projections and prove the scalar limit from the relative commutant assumption. |
| `lem:signs` | Lemma 4.3 | Partial | `off_diagonal_bound` `select_cost` `diagonal_selection` | The finite cost bound and simultaneous choice of disjoint blocks are checked. Establish the cylinder estimates, random-sign orthogonality, prescribed parity and convergence on the full GNS space. |
| `lem:cartandiag` | Lemma 5.1 | Partial | `diagonal_maximal` | The last GNS step gives maximal abelianness after vanishing and central-vector invariance. Prove the finite Haar formula and construct the product diagonal. |
| `prop:structure` | Proposition 5.2 | Partial | `fourier_zero_mode` | The Fourier coefficient implication is checked. The periodic-state, bicentralizer and discrete-decomposition inputs are external. Construct the diagonal, justify the expectation and prove the type assertions. |
| `prop:nonsep` | Proposition 6.1 | Conditional | `unused_coordinate` `gns_reducing` | Finite-support GNS approximants, a separating vector and the tracial site actions give a nontrivial reducing projection for every operator. Construct the tensor models and prove their type and predual properties. |

## How to read the two proofs

In Section 2 the trace comparison uses a real-valued additive cyclic trace. The bound on the commutator contribution still depends on order estimates from the polar decomposition. The localization theorem takes a family of scalar bounds for each fixed projection. It does not give a uniform estimate for moving projections.

In Section 3 let $b=E(p)$. For every $a$ in the smaller algebra, faithfulness and bimodularity give $ab=0$ exactly when $ap=0$. Projecting onto the closure of the range of $b$ therefore gives a nonzero invariant projection in that algebra. It must be the identity. The same argument gives dense range of $T$. For $z=(1-p)T^2$, polynomial approximation implies $z d_k p$ tends to zero in norm. Since the $d_k$ are contractions, $z d_k p d_k^*$ tends to zero in norm. Taking matrix coefficients gives $zb=0$. Cancelling the dense ranges yields $p=1$. This avoids taking a square root of the expectation.

Theorem 1.1 has no unconditional Lean declaration here. In particular, supplying the ambient conclusion itself as an assumption would not establish it. The finite input is a family of estimates. The infinite input consists of an expectation, a bounded sequence with a weak limit, a strongly converging cutoff, and ordinary polynomial estimates. Neither route asserts that the operator generates the ambient factor.
