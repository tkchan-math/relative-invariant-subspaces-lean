# Reference ledger and model substitutions

This ledger records the manual part of the check. Each completed entry below has a Lean implication with explicit arguments. The cited results are not installed as new Lean axioms. A successful audit certifies that implication. It does not independently certify the papers, their publication status, or the transcription of a mathematical model into Lean. A reference to a preprint identifies the exact version being used.

## T

**Lemma 2.1.** Read [Comparison.lean](Relative/Comparison.lean), especially `FiniteTrace.comparison`. Use the star subalgebra of the ambient finite factor. For `FiniteTrace` take the real part of its normalized faithful tracial state and its tracial 2-norm. The real part is essential on nonsymmetric products. On two projections the overlaps are already real, as follows by cyclicity. The structure lists additivity, cyclicity, the norm square, faithfulness, Cauchy–Schwarz, the triangle inequality, domination by operator norm, contraction of left multiplication and the projection norm bound. These are the ordinary tracial Hilbert space laws. In particular left contraction follows from a∗ a ≤ 1 tested against x and normalization gives norm domination.

Use [A. Ioana, *Von Neumann Algebras*, Theorem 7.6, Exercise 7.7 and §10](https://mathweb.ucsd.edu/~aioana/von%20Neumann%20algebras.pdf) for polar decomposition, supports and the tracial Hilbert space. If y = w |y|, the initial space is the orthogonal complement of the kernel. Consequently y(w∗ w) = y, and y w∗ = w |y| w∗ is self-adjoint. Every projection e fixing y fixes w by the final-space description. These are the fields of `PolarLaw`. They hold for every y before any p, q, A or b is specified. No comparison involving the article's k or q is an external input.

The hypothesis `large` tests he ≥ A e against x by applying the positive trace to x∗(he − A e)x. The formal proof derives the lower 2-norm bound and support equality, controls the two cut traces, and estimates the remainder by b. It needs neither a separately assumed bound on k nor an assumption that hp has range in qH.

## C

**Proposition 2.2.** Use T above and Ioana, Proposition 10.24 for the trace-preserving expectation and its action as the orthogonal projection on tracial vectors. Use the definition of a coarse inclusion in the manuscript. [Popa, *Coarse decomposition of II₁ factors*, Theorem 1.1](https://arxiv.org/pdf/1811.11016) gives existence in the separable case of Theorem 1.1. Existence is not needed in Proposition 2.2.

- In [Localization.lean](Relative/Localization.lean), `off x` is the isometric image of x − E(x) in the ambient direct sum of coarse correspondences. The norm, contraction and commutator fields are orthogonal projection and bimodularity. The e, u, h, A and b data are those of the proposition. Testing both ultraweak limits against the normal functional y ↦ τ(py) gives the two scalar limits. The proof works even if the image occupies a proper sub-bimodule.
- In [Coarse.lean](Relative/Coarse.lean), take S to be single-summand elementary tensors. For a pair in one summand let a,b be the two inner products. Let l,r be the single-leg coefficients of left and right multiplication by eⱼ. These are normal representations of P and its opposite, so the stated single-leg limits follow by testing the given ultraweak limit. For vectors from different summands set all four coefficients to zero. This is the tensor product inner product formula. The convergence of the mixed coefficient is **proved∗* by multiplication and extension from the total set, and is absent from the assumptions.
- [Assembly.lean](Relative/Assembly.lean) specializes to the subtype for M. Passing from a test against a unitary conjugate of a projection to the power defect is checked by `unitary_cut`. The lower bound is expressed by every smaller nonnegative threshold, avoiding the boundedness restriction of a real-valued filter liminf.

## S

**Lemma 3.3.** Follow [Chan, arXiv:2612.12238v2, §2, (2.2)–(2.3), and §4](https://arxiv.org/html/2612.12238v2) and [Claude, Lemma 3.2(c)](https://hexagonmath.org/pdf/2612.00240v1). The latter provides the two-slot finite Split estimate. The former specifies the dyadic padding and the schedule. The earlier companion's [dyadic step](https://github.com/tkchan-math/invariant-projections-lean/blob/2a25be875892f6ee4d0b4e5201d52d31d90256ea/InvariantProjections/DyadicStep.lean) is corroboration only. It is not imported.

| [SplitTower](Relative/Split.lean) field | Substitution |
|---|---|
| limitNorm, blocks, slots | The CAR limit and its stages are contractions. First and last are orthogonal coordinate projections, hence their difference has norm at most one. |
| coeff, expand | Take Lₙ = L(tₙ). The definition of L on the cyclic block and the degree-restricted polynomial expansion in §2 give the coefficient bound. The initial ideal at t₀ = 0 contains only zero. |
| tail, budget | Index n names the old block, so τ n here is τₙ₊₁ in the manuscript. The tail is at most 2τₙ₊₁. Equation (2.2) and μ₀ = 1 give 24Lₙτₙ₊₁ ≤ 2⁻ⁿ⁻³ ≤ 2⁻ⁿ. |
| split | Embed the old block diagonally. Multiplication by first and last produces the two prescribed slots. The hypotheses quantify over arbitrary elements of both ideal balls. |

The proof checks the admissibility of opposite squares and chooses ordinary polynomials before the target representation. It proves the bound 2·2⁻ⁿ and norm convergence. For `signed_site`, u and v are the two columns on the reference line with a common initial space. In matrix units take u = e₊₊ ⊗ r and v = e₋₊ ⊗ r. The two normalized endpoint vectors in Chan §4 give 2p = (u+v)(u+v)∗ and 2q = (u−v)(u−v)∗. The projection r in that Lean statement is the full reference cutoff 1 ⊗ r. The site flip exchanges u and v. The code derives both signed expansions and the difference. These substitutions are finite coordinate definitions. The proof that a particular previously built CAR object supplies the fields is not a build dependency.

## A

**Proposition 3.4.** Use S above and [Chan, Proposition 3.2, Lemmas 4.1 and 5.1](https://arxiv.org/html/2612.12238v2). The projection lattice there is the central projections, hence trivial in the ergodic model. Its generated algebra is the measured algebra tensored with B(K). The source norm and nonzero facts use Proposition 2.2, simplicity and injectivity of the unital CAR representation. A generator cannot be zero in this nonscalar algebra.

Use B. Blackadar, [*Operator Algebras*, III.2.2.3–6](https://doi.org/10.1007/3-540-28517-2) for normal representations, tensor products of normal completely positive maps and normal slices. In [Reduction.lean](Relative/Reduction.lean) apply the following substitutions.

- `NormalCopy` is β ⊗ id on the source algebra, extended arbitrarily as a function outside its domain. For each N take the inverse image of the intersection of N with the range. It is a von Neumann algebra by normality. This is the pullback field. The proof transports generation and the lattice by this same map.
- For `Slices`, Jᵢv = v ⊗ eᵢ, where (eᵢ) is an orthonormal basis of K. The entry is Jᵢ∗ x Jⱼ. Finite columns span a dense subspace. The spatial expectation is Eₚ ⊗ id. Tensor multiplication and slicing give the two entry identities. Faithfulness follows on positive operators by looking at each diagonal entry and using faithfulness of Eₚ. A positive operator with all these diagonal compressions zero has square root zero on all columns.
- The operators Uₖ = uₖ ⊗ 1 and rⱼ = 1 ⊗ rⱼ are contractions. The reference core consists of finite linear combinations of tensors with finitely many deviations. Its vectors are eventually fixed. The given increasing sequence is passed through both limits. The premise for base conjugations is WOT, a consequence of the assumed ultraweak convergence. The proof never assumes convergence for already amplified operators.
- Take π to be the transported CAR representation. Its contractivity and image of a are functorial. The signed formulas come from S. The result concerns generation of the specified smaller factor and the lattice in the larger one.

## V

**Lemma 4.2.** See [Central.lean](Relative/Central.lean) and `kernel_fixed` in [Assembly.lean](Relative/Assembly.lean). Use [Ioana, Theorem 1.9](https://mathweb.ucsd.edu/~aioana/von%20Neumann%20algebras.pdf) (Banach–Alaoglu), and [Blackadar III.2.2.3](https://doi.org/10.1007/3-540-28517-2) for normality of the GNS representation. Work over the underlying real Hilbert space. The central subspace is complex linear, so this gives the same projection.

- Take X to be B with its ultraweak topology and ev(y) = yΩ. The real vector coefficients are continuous by normality. D is ev(ker Eₚ). For each xΩ in D use the disk ker Eₚ ∩ {y ∈ B ∣ ‖y‖ ≤ ‖x‖}. It is compact by normality and Banach–Alaoglu. Its vector image is convex by linearity. It is stable by bimodularity and isometric conjugation. D is dense in the orthogonal complement because (1 − eₚ)xΩ = (x − Eₚ(x))Ω for the state-preserving expectation.
- Index U by all unitaries in the increasing union. Conjugation is unitary on the GNS space by the centralizer assumption. For each such u the central projections Qₙ satisfy QₙU = Qₙ after its first stage, since U∗ fixes every vector of their ranges. This is an identity of orthogonal projections, independent of their limit.
- Being fixed by all conjugations on a kernel vector implies commutation by separation of Ω. The unitary groups generate F, so the hypothesis F′ ∩ B ⊆ P applies and Eₚ fixes the element. `kernel_fixed` proves the cancellation.
- The Lean proof minimizes norm on the closure of vectors having the same eventual projections as xΩ within the disk. It shows that the minimizer is fixed, hence zero. This proves the lemma by a different argument from Haar averaging. It does not verify the text of the Haar argument line by line.

## Remaining applications

The references here identify a starting point. Neither citing them nor checking this table discharges an original argument.

| Result | Established input and remaining work |
|---|---|
| Lemma 2.3 | [OpenAI, parameter construction](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Invariant-projection-counterexamples-for-every-irrational-rotation-September-27-2026/build/01-parameters.tex), [weight](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Invariant-projection-counterexamples-for-every-irrational-rotation-September-27-2026/build/02-fields.tex) and [obstruction](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Invariant-projection-counterexamples-for-every-irrational-rotation-September-27-2026/build/04-obstruction.tex). Keep the original full parameters, including the assumptions only the obstruction uses. The symbol L in the source has a different meaning from the prefix cost in our article. The arithmetic lemmas telescope the floors and use a single retained block to bound powers. Supply the measurable realization and the indicator limits in that same representation. |
| Remark 2.4 | [Dykema, *Interpolated free group factors*](https://arxiv.org/pdf/funct-an/9211012) identifies R ∗ R with the free group factor. The identification alone does not implement the particular coarse correspondence. |
| Lemma 4.3 | Use the case of the tail commutant in [Tail.lean](Relative/Tail.lean). For the empty mask use the diagonal coefficient. For the two-element mask {a,b} use the sum of the two ordered coefficients. The formula in [Walsh.lean](Relative/Walsh.lean) gives their exact second moment. Deriving those inputs and their decay from the GNS pinching and cylinder estimates, then passing back to operators, is still required. |
| Proposition 4.1 | The binary model, fair even sites, Cartan conjugacy, the common normal automorphism and the GNS application of Lemma 4.3 have to be combined. An automorphism for each individual flip is insufficient. |
| Lemma 5.1 | The alternative in [Diagonal.lean](Relative/Diagonal.lean) uses [Wootters–Fields](https://doi.org/10.1016/0003-4916(89)90322-9) and [Boykin et al.](https://arxiv.org/abs/quant-ph/0506089) on mutually unbiased bases in dimension d = 2ⁿ. The traceless diagonal spaces are orthogonal. The Lean estimate uses Bessel's inequality and arbitrarily large finite families. Instantiate the projections and construct the infinite product Cartan algebra. This does not establish the printed Haar formula. |
| Proposition 5.2 | For III₁ compare [Houdayer–Marrakchi, Theorem C](https://arxiv.org/abs/2609.11462v2) with the last clause of [Ando–Haagerup–Houdayer–Marrakchi, Theorem C](https://arxiv.org/pdf/1804.05706). For 0 < λ < 1, Theorem 5.5 of the latter needs the periodic state with the centralizer commutant property. For III₀ the [proof of Marrakchi, Theorem 10.17, p. 70](https://arxiv.org/pdf/2308.15163#page=70) supplies the discrete data including the diagonal inside Q₀ and equality of centers. The implications checked in [Core.lean](Relative/Core.lean) do not alone give the final expected hyperfinite factor. |
| Proposition 6.1 | The separation test uses the normal functionals obtained by pairing against individual flips. The finite-stage projection argument requires only density, even for an uncountable directed system. Build the product model with all these properties simultaneously and check the type parameter of the resulting tensor product, including the scope of Connes, Corollary 3.2.8. |

## Promotion rule

When adding an entry, state the theorem and exact version of each outside result. Check in particular the quantifier order, the ambient algebra, the topology used, the direction of inclusion and the chosen representation. A result that takes the desired conclusion or an unproved original estimate as an argument must stay partial. Reassess all downstream entries when a hypothesis changes.
