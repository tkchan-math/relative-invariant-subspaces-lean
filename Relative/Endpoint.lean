import Relative.Basic

/-! # From finite endpoint estimates to norm approximation (Lemma 3.3)
The same polynomial is chosen before the representation index. -/
namespace Relative
open Filter Polynomial
open scoped Topology
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

omit [NormedAlgebra ℂ R] in
theorem square_error {s t d : R} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖s ^ 2 * d - t ^ 2 * d‖ ≤ 2 * ‖s - t‖ := by
  have he : s ^ 2 - t ^ 2 = s * (s - t) + (s - t) * t := by
    rw [sq, sq, mul_sub, sub_mul, sub_add_sub_cancel]
  rw [← sub_mul, he, two_mul]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hd).trans ?_)
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hs))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ht)))

theorem endpoint_bound {s t a d : R} (hs : ‖s‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1)
    (f : ℂ[X]) (L Γ : ℝ) (lip : ‖aeval a f - aeval t f‖ ≤ L * ‖a - t‖)
    (split : ‖aeval t f - s ^ 2 * d‖ ≤ Γ) :
    ‖aeval a f - a ^ 2 * d‖ ≤ L * ‖a - t‖ + Γ + 2 * ‖s - a‖ := by
  have tri (x y z : R) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  exact (tri _ (s ^ 2 * d) _).trans (add_le_add
    ((tri _ (aeval t f) _).trans (add_le_add lip split)) (square_error hs ha hd))

/-- The representation index is arbitrary. The split and coefficient estimates
are required at the finite stages only. -/
theorem endpoint_limit {I : Type*} (a : I → R) (s t d : I → ℕ → R)
    (L Γ : ℕ → ℝ) (hΓ : Tendsto Γ atTop (𝓝 0))
    (ha : ∀ i, ‖a i‖ ≤ 1) (hs : ∀ i j, ‖s i j‖ ≤ 1) (hd : ∀ i j, ‖d i j‖ ≤ 1)
    (htail : ∀ i, Tendsto (fun j => L j * ‖a i - t i j‖) atTop (𝓝 0))
    (hprev : ∀ i, Tendsto (fun j => ‖s i j - a i‖) atTop (𝓝 0))
    (step : ∀ j, ∃ f : ℂ[X], ∀ i,
      ‖aeval (a i) f - aeval (t i j) f‖ ≤ L j * ‖a i - t i j‖ ∧
      ‖aeval (t i j) f - s i j ^ 2 * d i j‖ ≤ Γ j) :
    ∃ f : ℕ → ℂ[X], ∀ i, Tendsto
      (fun j => ‖aeval (a i) (f j) - a i ^ 2 * d i j‖) atTop (𝓝 0) := by
  let f := fun j => Classical.choose (step j)
  refine ⟨f, fun i => ?_⟩
  have bound (j : ℕ) := endpoint_bound (hs i j) (ha i) (hd i j) (f j) (L j) (Γ j)
    ((Classical.choose_spec (step j)) i).1 ((Classical.choose_spec (step j)) i).2
  apply squeeze_zero (fun j => norm_nonneg _) bound
  simpa only [zero_add, mul_zero] using
    ((htail i).add hΓ).add ((tendsto_const_nhds (x := (2 : ℝ))).mul (hprev i))
end Relative
