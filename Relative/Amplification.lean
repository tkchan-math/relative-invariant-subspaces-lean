import Relative.Transfer
import Relative.Finite

/-! # Compression and conditional assembly

Work after the matrix-coefficient lifting in Proposition 3.4. The cutoffs
converge strongly, with no assumption of uniform convergence in norm.
Both transfer routes below preserve the particular operator and subfactor.
-/
namespace Relative
open Filter Polynomial ContinuousLinearMap
open scoped InnerProductSpace Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M P : VonNeumannAlgebra H} {T : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem moving_coefficient (x : ℕ → (H →L[ℂ] H)) (K : ℝ) (hk : ∀ j, ‖x j‖ ≤ K)
    (a b : ℕ → H) {v w : H} (ha : Tendsto a atTop (𝓝 v)) (hb : Tendsto b atTop (𝓝 w))
    {c : ℂ} (hw : Tendsto (fun j => ⟪v, x j w⟫_ℂ) atTop (𝓝 c)) :
    Tendsto (fun j => ⟪a j, x j (b j)⟫_ℂ) atTop (𝓝 c) := by
  have est (j : ℕ) (u y : H) : ‖⟪u, x j y⟫_ℂ‖ ≤ ‖u‖ * (K * ‖y‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((x j).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hk j) (norm_nonneg _))) (norm_nonneg _))
  have ha' : Tendsto (fun j => ⟪a j - v, x j (b j)⟫_ℂ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => est j (a j - v) (b j))
    simpa only [sub_self, norm_zero, zero_mul] using
      (ha.sub (tendsto_const_nhds (x := v))).norm.mul ((tendsto_const_nhds (x := K)).mul hb.norm)
  have hb' : Tendsto (fun j => ⟪v, x j (b j - w)⟫_ℂ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => est j v (b j - w))
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖v‖)).mul
        ((tendsto_const_nhds (x := K)).mul (hb.sub (tendsto_const_nhds (x := w))).norm)
  simpa only [inner_sub_left, map_sub, inner_sub_right, sub_add_cancel,
    zero_add] using ha'.add (hb'.add hw)

theorem cutoff_limit (x r : ℕ → (H →L[ℂ] H)) (a : (H →L[ℂ] H))
    (K : ℝ) (hk : ∀ j, ‖x j‖ ≤ K) (hw : WeakLimit x a)
    (hr : ∀ v, Tendsto (fun j => adjoint (r j) v) atTop (𝓝 v)) :
    WeakLimit (fun j => r j * x j * star (r j)) a := by
  intro v w
  have h := moving_coefficient x K hk _ _ (hr v) (hr w) (hw v w)
  simp only [adjoint_inner_left] at h
  exact h

/-- The transfer part of Proposition 3.4 after amplification. The endpoint
polynomials are evaluated on the actual operator. -/
theorem amplified_transfer (hP : RelativeWitness P T) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (hE : FaithfulBimodule M P E) (u r : ℕ → (H →L[ℂ] H))
    (hu : ∀ j, ‖u j‖ ≤ 1) (hr : ∀ j, ‖r j‖ ≤ 1)
    (hs : ∀ v, Tendsto (fun j => adjoint (r j) v) atTop (𝓝 v))
    (hw : ∀ p ∈ M, IsStarProjection p →
      WeakLimit (fun j => u j * p * star (u j)) (E p))
    (f : ℕ → ℂ[X]) (hf : Tendsto
      (fun j => ‖aeval T (f j) - T^2 * (r j * u j)‖) atTop (𝓝 0)) :
    RelativeWitness M T := by
  obtain ⟨mem,ne,hn,ht,lat⟩ := hP
  refine ⟨hE.incl mem,ne,hn,ht,polynomial_transfer hE mem ne lat (fun j => r j * u j)
    (fun j => (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hu j)).trans (hr j))) ?_ f hf⟩
  intro p hp proj
  have bound (j : ℕ) : ‖u j * p * star (u j)‖ ≤ ‖p‖ := by
    have ns : ‖star (u j)‖ = ‖u j‖ := adjoint.norm_map (u j)
    refine (norm_mul_le _ _).trans ?_
    rw [ns]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hu j)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu j)))
  simpa only [star_mul, mul_assoc] using
    cutoff_limit _ r _ ‖p‖ bound (hw p hp proj) hs

/-- Concrete data supplied by either construction. Classifications are never
added as axioms. In the infinite case the matrix-entry lifting is an input. -/
inductive Route (P M : VonNeumannAlgebra H) (T : (H →L[ℂ] H)) : Prop where
  | finite (h : FiniteEstimates P M T)
  | amplified (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (he : FaithfulBimodule M P E)
      (u r : ℕ → (H →L[ℂ] H)) (hu : ∀ j, ‖u j‖ ≤ 1) (hr : ∀ j, ‖r j‖ ≤ 1)
      (hs : ∀ v, Tendsto (fun j => adjoint (r j) v) atTop (𝓝 v))
      (hw : ∀ p ∈ M, IsStarProjection p →
        WeakLimit (fun j => u j * p * star (u j)) (E p))
      (f : ℕ → ℂ[X]) (hf : Tendsto
        (fun j => ‖aeval T (f j) - T^2 * (r j * u j)‖) atTop (𝓝 0))

theorem transfer (hP : RelativeWitness P T) (route : Route P M T) :
    RelativeWitness M T := by
  cases route with
  | finite h => exact finite_transfer h hP
  | amplified E he u r hu hr hs hw f hf =>
    exact amplified_transfer hP E he u r hu hr hs hw f hf

/-- Conditional conclusion of Theorem 1.1. The ambient class and structural
properties of the chosen subfactor are parameters, carried unchanged. -/
theorem prescribed_targets (Target : VonNeumannAlgebra H → Prop)
    (Structure : VonNeumannAlgebra H → VonNeumannAlgebra H → Prop)
    (input : ∀ M, Target M → ∃ P T, P ≤ M ∧ Structure P M ∧
      RelativeWitness P T ∧ Route P M T) :
    ∀ M, Target M → ∃ T, RelativeWitness M T ∧
      ∃ P, P ≤ M ∧ Structure P M ∧ T ∈ P := by
  intro M hm
  obtain ⟨P,T,le,st,w,data⟩ := input M hm
  exact ⟨T,transfer w data,P,le,st,w.1⟩
end
end Relative
