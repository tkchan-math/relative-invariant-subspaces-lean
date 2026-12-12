import Relative.Central
import Relative.Auxiliary

/-! ## Choosing a diagonal in Lemma 5.1
For matrix sizes 2^l use a complete family of mutually unbiased bases.
On the matrix bimodule the traceless parts of the diagonal subspaces
are pairwise orthogonal. Bessel's inequality is enough, so completeness
of the family is needed only to guarantee arbitrarily many choices. -/
namespace Relative
open Filter Finset
open scoped Topology InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The residuals of the diagonal projections are pairwise orthogonal. -/
theorem orthogonal_cost {ι : Type*} (s : Finset ι) (v : H) (u : ι → H)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i,u j⟫_ℝ = 0)
    (res : ∀ i ∈ s, ⟪v,u i⟫_ℝ = ‖u i‖^2) :
    ∑ i ∈ s, ‖u i‖^2 ≤ ‖v‖^2 := by
  classical
  have h : ‖∑ i ∈ s, u i‖^2 = ∑ i ∈ s, ‖u i‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply sum_congr rfl
    intro i hi
    rw [inner_sum, sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
    exact fun j hj hji => pair i hi j hj (Ne.symm hji)
  have t := sq_nonneg ‖v - ∑ i ∈ s, u i‖
  rw [norm_sub_sq_real, inner_sum, h, sum_congr rfl res] at t
  linarith only [t]

/-- Comparison of the average cost with that of the full matrix algebra.
The sole dimension-dependent term is the reciprocal family size. -/
theorem diagonal_cost {ι : Type*} (s : Finset ι) (v y : H) (q : ι → H)
    (central : ⟪v,y⟫_ℝ = ‖y‖^2)
    (proj : ∀ i ∈ s, ⟪v,q i⟫_ℝ = ‖q i‖^2)
    (cross : ∀ i ∈ s, ⟪q i,y⟫_ℝ = ‖y‖^2)
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪q i,q j⟫_ℝ = ‖y‖^2) :
    ∑ i ∈ s, ‖q i‖^2 ≤ s.card * ‖y‖^2 + ‖v-y‖^2 := by
  have ort (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (ne : i ≠ j) :
      ⟪q i - y,q j - y⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, pair i hi j hj ne,
      cross i hi, real_inner_comm (q j) y, cross j hj, real_inner_self_eq_norm_sq]
    ring
  have rem (i : ι) (hi : i ∈ s) : ⟪v-y,q i-y⟫_ℝ = ‖q i-y‖^2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, proj i hi, central,
      real_inner_comm (q i) y, cross i hi, real_inner_self_eq_norm_sq, norm_sub_sq_real, cross i hi]
    ring
  have h := orthogonal_cost s (v-y) (fun i => q i-y) ort rem
  have eq (i : ι) (hi : i ∈ s) : ‖q i-y‖^2 = ‖q i‖^2 - ‖y‖^2 := by
    rw [norm_sub_sq_real, cross i hi]; ring
  rw [sum_congr rfl eq, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linarith only [h]

/-- At a fixed start site m, let n vary. Q n denotes the full-block
projection. Candidate diagonal projections are q n i. -/
theorem choose_diagonal {ι : Type*} (s : ℕ → Finset ι) (v : ℕ → H)
    (Q : ℕ → H →L[ℝ] H) (q : ℕ → ι → H →L[ℝ] H)
    (size : Tendsto (fun n => ((s n).card : ℝ)) atTop atTop)
    (vanish : ∀ l, Tendsto (fun n => Q n (v l)) atTop (𝓝 0))
    (central : ∀ n x, ⟪x,Q n x⟫_ℝ = ‖Q n x‖^2)
    (proj : ∀ n, ∀ i ∈ s n, ∀ x, ⟪x,q n i x⟫_ℝ = ‖q n i x‖^2)
    (cross : ∀ n, ∀ i ∈ s n, ∀ x, ⟪q n i x,Q n x⟫_ℝ = ‖Q n x‖^2)
    (pair : ∀ n, ∀ i ∈ s n, ∀ j ∈ s n, i ≠ j → ∀ x, ⟪q n i x,q n j x⟫_ℝ = ‖Q n x‖^2)
    (m k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ n > m, ∃ i ∈ s n, (∑ l ∈ range (k+1), ‖q n i (v l)‖^2) < ε := by
  let S := range (k+1)
  let C := ∑ l ∈ S, ‖v l‖^2
  have lim : Tendsto (fun n => ∑ l ∈ S, ‖Q n (v l)‖^2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun l _ => (vanish l).norm.pow 2)
  obtain ⟨n,hn,hq,hc⟩ := ((eventually_gt_atTop m).and
    ((lim.eventually (gt_mem_nhds (half_pos he))).and
      (size.eventually (eventually_gt_atTop (C/(ε/2)))))).exists
  change (∑ l ∈ S, ‖Q n (v l)‖^2) < ε/2 at hq
  change C / (ε/2) < ((s n).card : ℝ) at hc
  refine ⟨n,hn,select_cost (s n) (fun i => ∑ l ∈ S, ‖q n i (v l)‖^2) ?_⟩
  rw [sum_comm]
  have one (l : ℕ) : ∑ i ∈ s n, ‖q n i (v l)‖^2 ≤
      (s n).card * ‖Q n (v l)‖^2 + ‖v l‖^2 := by
    refine (diagonal_cost (s n) (v l) (Q n (v l)) (fun i => q n i (v l))
      (central n _) (fun i hi => proj n i hi _) (fun i hi => cross n i hi _)
      (fun i hi j hj hne => pair n i hi j hj hne _)).trans ?_
    apply add_le_add le_rfl
    rw [norm_sub_sq_real, central]
    linarith only [sq_nonneg ‖Q n (v l)‖]
  apply lt_of_le_of_lt (sum_le_sum fun l _ => one l)
  rw [sum_add_distrib, ← mul_sum]
  have h := mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg (α := ℝ) (s n).card)
  change _ + C < _
  linarith only [h,(div_lt_iff₀ (half_pos he)).mp hc]
end Relative
