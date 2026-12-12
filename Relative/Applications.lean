import Relative.Amplification
import Relative.Endpoint
import Mathlib.Analysis.Real.Sqrt

/-! # Connecting the estimates to the manuscript's conclusions -/
namespace Relative
open Filter Polynomial ContinuousLinearMap
open scoped Topology
noncomputable section

/-- Exact lower-bound constant of (2.4). An eventual strict lower bound
for every smaller nonnegative r also covers an infinite liminf. -/
theorem defect_constant {C G D U V : ℕ → ℝ} {t d : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (coarse : Tendsto G atTop (𝓝 (t * (1 - t) * d ^ 2)))
    (part : ∀ j, G j ≤ C j) (gap : Tendsto U atTop (𝓝 0))
    (tail : Tendsto V atTop (𝓝 0)) (nn : ∀ j, 0 ≤ D j + V j)
    (cmp : ∀ j, C j ≤ U j + 2 * (D j + V j)^2)
    (r : ℝ) (hr : 0 ≤ r) (small : r < Real.sqrt (t * (1-t) / 2) * d) :
    ∀ᶠ j in atTop, r < D j := by
  apply eventual_defect coarse part gap tail nn cmp
  have h : r ^ 2 < (Real.sqrt (t * (1-t) / 2) * d) ^ 2 := by
    rw [sq, sq]
    exact mul_self_lt_mul_self hr small
  have nonneg : 0 ≤ t * (1-t) / 2 :=
    div_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (by norm_num)
  rw [mul_pow, Real.sq_sqrt nonneg] at h
  linarith only [h]

/-- Half of the squared commutator on a coarse summand is one half of the
two marginal masses minus the mixed mass. The tensor estimates themselves
are hypotheses, including the mixed limit. -/
theorem coarse_component {u v w : ℕ → ℝ} (t d : ℝ)
    (hu : Tendsto u atTop (𝓝 (t * d ^ 2)))
    (hv : Tendsto v atTop (𝓝 (t * d ^ 2)))
    (hw : Tendsto w atTop (𝓝 (t ^ 2 * d ^ 2))) :
    Tendsto (fun n => (u n + v n) / 2 - w n) atTop (𝓝 (t * (1 - t) * d ^ 2)) := by
  rw [show t * (1-t) * d ^ 2 = (t*d^2+t*d^2)/2 - t^2*d^2 by ring]
  exact ((hu.add hv).div_const 2).sub hw

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Theorem 3.1, conditional family version. One fixed element is used for
every representation. The source and structural evidence are parameters.
There is no claim that the image generates the entire ambient factor. -/
theorem common_element {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
    {I : Type*} (a : B) (M P : I → VonNeumannAlgebra H)
    (ι : I → (B →⋆ₐ[ℂ] (H →L[ℂ] H)))
    (inj : ∀ i, Function.Injective (ι i))
    (maps : ∀ i b, ι i b ∈ P i) (incl : ∀ i, P i ≤ M i)
    (gen : ∀ i, ∀ N : VonNeumannAlgebra H, ι i a ∈ N → P i ≤ N)
    (base : ∀ i, RelativeWitness (P i) (ι i a))
    (data : ∀ i, Route (P i) (M i) (ι i a)) :
    ∀ i, ∃ e : B →⋆ₐ[ℂ] (H →L[ℂ] H), Function.Injective e ∧
      (∀ b, e b ∈ M i) ∧ RelativeWitness (M i) (e a) ∧
      (∀ N : VonNeumannAlgebra H, e a ∈ N ↔ P i ≤ N) := by
  intro i
  exact ⟨ι i, inj i, fun b => incl i (maps i b), transfer (base i) (data i),
    fun N => ⟨gen i N, fun le => le (maps i a)⟩⟩

/-- A uniform family of finite split estimates suffices for all targets at
once. The contractions r and u are already realized on the amplified space. -/
theorem simultaneous_transfer {I : Type*} (M P : I → VonNeumannAlgebra H)
    (T : I → (H →L[ℂ] H)) (base : ∀ i, RelativeWitness (P i) (T i))
    (E : I → (H →L[ℂ] H) → (H →L[ℂ] H)) (expect : ∀ i, FaithfulBimodule (M i) (P i) (E i))
    (u r s t : I → ℕ → (H →L[ℂ] H))
    (hu : ∀ i j, ‖u i j‖ ≤ 1) (hr : ∀ i j, ‖r i j‖ ≤ 1)
    (strong : ∀ i v, Tendsto (fun j => adjoint (r i j) v) atTop (𝓝 v))
    (weak : ∀ i, ∀ p ∈ M i, IsStarProjection p →
      WeakLimit (fun j => u i j * p * star (u i j)) (E i p))
    (L Γ : ℕ → ℝ) (small : Tendsto Γ atTop (𝓝 0))
    (hs : ∀ i j, ‖s i j‖ ≤ 1)
    (tail : ∀ i, Tendsto (fun j => L j * ‖T i - t i j‖) atTop (𝓝 0))
    (prev : ∀ i, Tendsto (fun j => ‖s i j - T i‖) atTop (𝓝 0))
    (step : ∀ j, ∃ f : ℂ[X], ∀ i,
      ‖aeval (T i) f - aeval (t i j) f‖ ≤ L j * ‖T i - t i j‖ ∧
      ‖aeval (t i j) f - s i j ^ 2 * (r i j * u i j)‖ ≤ Γ j) :
    ∀ i, RelativeWitness (M i) (T i) := by
  have hd (i : I) (j : ℕ) : ‖r i j * u i j‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hu i j)).trans (hr i j))
  obtain ⟨f,hf⟩ := endpoint_limit T s t (fun i j => r i j * u i j) L Γ small
    (fun i => (base i).2.2.1) hs hd tail prev step
  intro i
  exact amplified_transfer (base i) (E i) (expect i) (u i) (r i)
    (hu i) (hr i) (strong i) (weak i) f (hf i)
end
end Relative
