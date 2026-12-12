import Relative.Amplification
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Bounded weak convergence on total sets. Used for the two tensor legs
in Section 2 and the matrix entries of the amplification in Section 3. -/
namespace Relative
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
theorem dense_limits {G : Type*} [NormedAddCommGroup G]
    (f : ℕ → H → G) (g : H → G) (hg : Continuous g) (C : ℝ)
    (unif : ∀ n v w, ‖f n v - f n w‖ ≤ C * ‖v - w‖)
    (D : Set H) (lim : ∀ v ∈ D, Tendsto (fun n => f n v) atTop (𝓝 (g v)))
    (v : H) (hv : v ∈ closure D) : Tendsto (fun n => f n v) atTop (𝓝 (g v)) := by
  have eqc := LipschitzWith.uniformEquicontinuous f C.toNNReal (fun n => by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact (unif n x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)))
  exact (closure_minimal (fun x hx => lim x hx)
    (eqc.equicontinuous.isClosed_setOfPred_tendsto (l := atTop) hg)) hv

theorem total_weak_limit (X : ℕ → H →L[ℂ] H) (A : H →L[ℂ] H) (K : ℝ)
    (bound : ∀ n, ‖X n‖ ≤ K) (S : Set H)
    (dense : Dense (Submodule.span ℂ S : Set H))
    (test : ∀ v ∈ S, ∀ w ∈ S, Tendsto (fun n => ⟪v, X n w⟫_ℂ) atTop (𝓝 ⟪v, A w⟫_ℂ)) :
    ∀ v w, Tendsto (fun n => ⟪v, X n w⟫_ℂ) atTop (𝓝 ⟪v, A w⟫_ℂ) := by
  have hbound (n : ℕ) (v : H) : ‖X n v‖ ≤ K * ‖v‖ :=
    ((X n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _))
  have leg (v : H) (hv : v ∈ S) (w : H) :
      Tendsto (fun n => ⟪v, X n w⟫_ℂ) atTop (𝓝 ⟪v, A w⟫_ℂ) := by
    refine dense_limits (fun n z => ⟪v, X n z⟫_ℂ) (fun z => ⟪v, A z⟫_ℂ)
      (continuous_const.inner A.continuous) (‖v‖ * K) ?_ _ ?_ w (dense w)
    · intro n a b
      rw [← inner_sub_right, ← map_sub, mul_assoc]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hbound n _) (norm_nonneg _))
    · intro a ha
      change a ∈ Submodule.span ℂ S at ha
      induction ha using Submodule.span_induction with
      | mem z hz => exact test v hv z hz
      | zero => simp
      | add x y _ _ hx hy => simpa only [map_add, inner_add_right] using hx.add hy
      | smul c x _ hx =>
        simpa only [map_smul, inner_smul_right] using (tendsto_const_nhds (x := c)).mul hx
  intro v w
  refine dense_limits (fun n z => ⟪z, X n w⟫_ℂ) (fun z => ⟪z, A w⟫_ℂ)
    (continuous_id.inner continuous_const) (K * ‖w‖) ?_ _ ?_ v (dense v)
  · intro n a b
    rw [← inner_sub_left, mul_comm (K * ‖w‖)]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hbound n _) (norm_nonneg _))
  · intro a ha
    change a ∈ Submodule.span ℂ S at ha
    induction ha using Submodule.span_induction with
    | mem z hz => exact leg z hz w
    | zero => simp
    | add x y _ _ hx hy => simpa only [inner_add_left] using hx.add hy
    | smul c x _ hx =>
      simpa only [inner_smul_left] using (tendsto_const_nhds (x := starRingEnd ℂ c)).mul hx

/-- The concrete ultraweak tests, including arbitrary square summable families. -/
def UltraLimit (X : ℕ → H →L[ℂ] H) (A : H →L[ℂ] H) : Prop :=
  ∀ v w : ℕ → H, Summable (fun i => ‖v i‖ ^ 2) → Summable (fun i => ‖w i‖ ^ 2) →
    Tendsto (fun n => ∑' i, ⟪v i, X n (w i)⟫_ℂ) atTop (𝓝 (∑' i, ⟪v i, A (w i)⟫_ℂ))

variable [CompleteSpace H]
omit [CompleteSpace H] in
theorem UltraLimit.weak {X : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hu : UltraLimit X A) : WeakLimit X A := by
  intro v w
  let oneTerm (x : H) (i : ℕ) := if i = 0 then x else 0
  have hs (x : H) : Summable (fun i => ‖oneTerm x i‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    simp only [Finset.mem_singleton] at hi
    simp [oneTerm, hi]
  have h (B : H →L[ℂ] H) : (∑' i, ⟪oneTerm v i, B (oneTerm w i)⟫_ℂ) = ⟪v, B w⟫_ℂ := by
    rw [tsum_eq_single 0]
    · simp [oneTerm]
    · intro i hi; simp [oneTerm, hi]
  simpa only [h] using hu _ _ (hs v) (hs w)

/-- Proposition 3.2 with (3.2) tested on every ambient element.
Only the displayed consequences of faithfulness and bimodularity are needed. -/
theorem ultra_transfer {M P : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (expect : FaithfulBimodule M P E)
    (mem : T ∈ P) (nz : T ≠ 0) (lat : TrivialLattice P T)
    (d : ℕ → H →L[ℂ] H) (hd : ∀ n, ‖d n‖ ≤ 1)
    (hw : ∀ x ∈ M, UltraLimit (fun n => d n * x * star (d n)) (E x))
    (f : ℕ → Polynomial ℂ)
    (hf : Tendsto (fun n => ‖Polynomial.aeval T (f n) - T^2 * d n‖) atTop (𝓝 0)) :
    TrivialLattice M T :=
  polynomial_transfer expect mem nz lat d hd (fun p hp _ => (hw p hp).weak) f hf

omit [CompleteSpace H] in
/-- For an orthonormal basis of K let J i send v to v ⊗ eᵢ.
The lemma only needs totality. It also works with redundant slices. -/
theorem matrix_lift {G I : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (J : I → G →L[ℂ] H)
    (total : Dense (Submodule.span ℂ {z | ∃ i v, J i v = z} : Set H))
    (X : ℕ → H →L[ℂ] H) (A : H →L[ℂ] H)
    (K : ℝ) (bound : ∀ n, ‖X n‖ ≤ K)
    (entry : I → I → (H →L[ℂ] H) → (G →L[ℂ] G))
    (eval : ∀ i j (Y : H →L[ℂ] H) v w, ⟪J i v, Y (J j w)⟫_ℂ = ⟪v, entry i j Y w⟫_ℂ)
    (test : ∀ i j, WeakLimit (fun n => entry i j (X n)) (entry i j A)) :
    WeakLimit X A := by
  apply total_weak_limit X A K bound _ total
  rintro _ ⟨i,v,rfl⟩ _ ⟨j,w,rfl⟩
  simp only [eval]
  exact test i j v w
end
end Relative
