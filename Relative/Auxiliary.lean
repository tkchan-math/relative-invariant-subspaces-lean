import Relative.Finite
import Mathlib.Data.Set.Countable

/-! # Averaging, choices of signs and unused tensor sites

These are modular parts of Sections 4, 5 and 6. They do not assume or assert
the existence of a Cartan subalgebra in a prescribed ambient factor.
-/
namespace Relative
open Filter
open scoped Topology InnerProductSpace

section Averages
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The strong-limit step in Lemma 4.2. The dense subspace consists of the
vectors xΩ for x in the kernel of the expectation. Only the diagonal scalar
coefficient is needed there. -/
theorem averages_zero (Q : ℕ → H →L[ℂ] H) (D : Set H)
    (contract : ∀ n, ‖Q n‖ ≤ 1)
    (diag : ∀ x ∈ D, ∀ n, (⟪x, Q n x⟫_ℂ).re = ‖Q n x‖ ^ 2)
    (weak : ∀ x ∈ D, Tendsto (fun n => (⟪x, Q n x⟫_ℂ).re) atTop (𝓝 0))
    (v : H) (hv : v ∈ closure D) : Tendsto (fun n => Q n v) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x, hx, near⟩ := Metric.mem_closure_iff.mp hv (ε/2) (half_pos hε)
  filter_upwards [(weak x hx).eventually (gt_mem_nhds (pow_pos (half_pos hε) 2))] with n hn
  change (⟪x, Q n x⟫_ℂ).re < (ε/2)^2 at hn
  rw [diag x hx n] at hn
  have small : ‖Q n x‖ < ε/2 := by
    by_contra! h
    exact hn.not_ge (pow_le_pow_left₀ (half_pos hε).le h 2)
  have rem : ‖Q n v - Q n x‖ ≤ ‖v - x‖ := by
    rw [← map_sub]
    exact ((Q n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (contract n))
  have h := dist_triangle (Q n v) (Q n x) 0
  rw [dist_zero_right, dist_zero_right, dist_eq_norm] at h
  rw [dist_eq_norm] at near
  rw [dist_zero_right]
  linarith only [small, rem, near, h]
end Averages

/-- Finite expectation argument used to choose good signs or a good diagonal. -/
theorem select_cost {α : Type*} (S : Finset α) (cost : α → ℝ) {δ : ℝ}
    (avg : ∑ a ∈ S, cost a < S.card * δ) : ∃ a ∈ S, cost a < δ := by
  by_contra! h
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact avg.not_ge hsum

/-- Scalar step of the second moment argument. The off-diagonal sum is
bounded using the largest left-cylinder mass and the total mass of η. -/
theorem off_diagonal_bound {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    (m b : ℝ) (hm : 0 ≤ m) (hx : ∀ i ∈ S, x i ≤ m)
    (hy : ∀ i ∈ S, 0 ≤ y i) (mass : ∑ i ∈ S, y i ≤ b) :
    2 * ∑ i ∈ S, x i * y i ≤ 2 * m * b := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass hm)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hx i hi) (hy i hi)

/-- Choose successive disjoint blocks from any starting site. The candidate
pool and the cost can depend on both the previous endpoint and the stage.
The first k+1 test errors must be dominated by the same nonnegative cost. -/
theorem diagonal_selection {α : Type*}
    (pool : ℕ → ℕ → Finset α) (stop : ℕ → ℕ → α → ℕ)
    (cost : ℕ → ℕ → α → ℝ) (err : ℕ → ℕ → α → ℕ → ℝ)
    (δ : ℕ → ℝ) (decay : Tendsto δ atTop (𝓝 0))
    (step : ∀ k m, ∀ a ∈ pool k m, m < stop k m a)
    (avg : ∀ k m, ∑ a ∈ pool k m, cost k m a < (pool k m).card * δ k)
    (test : ∀ k m, ∀ a ∈ pool k m, ∀ i ≤ k, 0 ≤ err k m a i ∧ err k m a i ≤ cost k m a) :
    ∃ (j : ℕ → ℕ) (a : ℕ → α), j 0 = 0 ∧ StrictMono j ∧
      (∀ k, a k ∈ pool k (j k) ∧ j (k+1) = stop k (j k) (a k)) ∧
      ∀ i, Tendsto (fun k => err k (j k) (a k) i) atTop (𝓝 0) := by
  have good (k m : ℕ) := select_cost (pool k m) (cost k m) (avg k m)
  let pick := fun k m => Classical.choose (good k m)
  have spec (k m : ℕ) : pick k m ∈ pool k m ∧ cost k m (pick k m) < δ k :=
    Classical.choose_spec (good k m)
  let j (k : ℕ) : ℕ := Nat.rec 0 (fun n m => stop n m (pick n m)) k
  refine ⟨j, fun k => pick k (j k), rfl, strictMono_nat_of_lt_succ
    (fun k => step k (j k) _ (spec k (j k)).1), fun k => ⟨(spec k (j k)).1, rfl⟩, ?_⟩
  intro i
  apply squeeze_zero' _ _ decay
  · filter_upwards [eventually_ge_atTop i] with k h
    exact (test k _ _ (spec k (j k)).1 i h).1
  · filter_upwards [eventually_ge_atTop i] with k h
    exact (test k _ _ (spec k (j k)).1 i h).2.trans (spec k (j k)).2.le

/-- Fourier coefficient step for the III₀ case. If the central intertwining
relation has no nonzero solution away from 0 and Fourier coefficients
separate elements, a diagonal commutant lies in the zero algebra. -/
theorem fourier_zero_mode {R : Type*} [Ring R] (Z : Set R)
    (a : ℤ → R → R) (coeff : R → ℤ → R) (x x₀ : R)
    (constant : coeff x₀ 0 = coeff x 0)
    (other : ∀ n ≠ 0, coeff x₀ n = 0)
    (intertwine : ∀ n, ∀ z ∈ Z, z * coeff x n = coeff x n * a n z)
    (free : ∀ n ≠ 0, ∀ y : R, (∀ z ∈ Z, z * y = y * a n z) → y = 0)
    (unique : Function.Injective coeff) : x = x₀ := by
  apply unique
  funext n
  by_cases hn : n = 0
  · subst n; exact constant.symm
  · exact (free n hn _ (intertwine n)).trans (other n hn).symm

/-- Proposition 6.1 after the finite-support approximation. A local site
projection commutes with any element supported off that site. -/
theorem unused_coordinate {I H : Type*} [Uncountable I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (site : I → H →L[ℂ] H)
    (localSite : ∀ i, site i ∈ M ∧ IsStarProjection (site i) ∧ site i ≠ 0 ∧ site i ≠ 1)
    (x : H →L[ℂ] H) (support : ℕ → Finset I)
    (outside : ∀ i, (∀ n, i ∉ support n) → Commute (site i) x) :
    ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧ Commute p x ∧ (1 - p) * x * p = 0 := by
  let S := ⋃ n, (support n : Set I)
  have hs : S.Countable := Set.countable_iUnion fun n => (support n).countable_toSet
  have hne : S ≠ Set.univ := fun he => Set.not_countable_univ (he ▸ hs)
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
  have h := outside i (fun n hn => hi (Set.mem_iUnion.mpr ⟨n, hn⟩))
  obtain ⟨mem, proj, ne, ne'⟩ := localSite i
  exact ⟨site i, mem, proj, ne, ne', h, invariant_of_commute proj.isIdempotentElem.eq h⟩
end Relative
