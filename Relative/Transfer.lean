import Relative.Basic

/-! # Transfer via one-sided polynomial approximation

Proposition 3.2 with weak operator convergence in place of ultraweak convergence.
Only a faithful bimodule map on the ambient algebra is required. We prove the
support argument by orthogonal projection onto a closed range. -/
namespace Relative
open Filter Polynomial ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The properties of a faithful conditional expectation used below.
Values outside M are immaterial. -/
structure FaithfulBimodule (M A : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop where
  incl : A ≤ M
  maps : ∀ x ∈ M, E x ∈ A
  zero : E 0 = 0
  left : ∀ a ∈ A, ∀ x ∈ M, E (a * x) = a * E x
  right : ∀ a ∈ A, ∀ x ∈ M, E (x * a) = E x * a
  faithful : ∀ x ∈ M, E (x * star x) = 0 → x = 0

variable {M A : VonNeumannAlgebra H} {T p b : (H →L[ℂ] H)} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

theorem FaithfulBimodule.cancel (h : FaithfulBimodule M A E)
    (hp : p ∈ M) (hp' : IsStarProjection p) {a : (H →L[ℂ] H)} (ha : a ∈ A) :
    a * E p = 0 ↔ a * p = 0 := by
  rw [← h.left a ha p hp]
  constructor
  · intro he
    apply h.faithful _ (mul_mem (h.incl ha) hp)
    rw [star_mul, hp'.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc a p p,
      hp'.isIdempotentElem.eq, h.right _ (star_mem ha) _ (mul_mem (h.incl ha) hp),
      he, zero_mul]
  · intro he
    rw [he, h.zero]

/-- The left annihilator of b is the left annihilator of its range projection. -/
theorem range_cut (hb : b ∈ A) :
    ∃ q ∈ A, IsStarProjection q ∧ ∀ z : (H →L[ℂ] H), z * b = 0 ↔ z * q = 0 := by
  let D := b.range.topologicalClosure
  let _ : CompleteSpace D := b.range.isClosed_topologicalClosure.completeSpace_coe
  have hq : IsStarProjection D.starProjection := isStarProjection_starProjection
  refine ⟨D.starProjection, ?_, hq, ?_⟩
  · apply (VonNeumannAlgebra.IsStarProjection.mem_iff hq A).mpr
    intro y hy
    rw [Submodule.range_starProjection]
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rintro _ ⟨x, rfl⟩
    refine ⟨y x, ?_⟩
    exact congrArg (fun a : (H →L[ℂ] H) => a x) ((VonNeumannAlgebra.mem_commutant_iff.mp hy) b hb)
  · intro z
    constructor
    · intro he
      have hker : D ≤ z.ker := by
        apply b.range.topologicalClosure_minimal _ z.isClosed_ker
        rintro _ ⟨x, rfl⟩
        exact congrArg (fun a : (H →L[ℂ] H) => a x) he
      exact ContinuousLinearMap.ext fun x => hker (D.starProjection_apply_mem x)
    · intro he
      apply ContinuousLinearMap.ext
      intro x
      have hfix : D.starProjection (b x) = b x :=
        D.starProjection_eq_self_iff.mpr (b.range.le_topologicalClosure ⟨x, rfl⟩)
      change z (b x) = 0
      rw [← hfix]
      exact congrArg (fun a : (H →L[ℂ] H) => a (b x)) he

/-- A nonzero operator whose range closure is T-invariant has dense range.
We state density in the equivalent left-cancellation form. -/
theorem cancel_dense (lat : TrivialLattice A T) (hb : b ∈ A) (hne : b ≠ 0)
    (stable : ∀ a ∈ A, a * b = 0 → a * T * b = 0)
    (z : (H →L[ℂ] H)) (hz : z * b = 0) : z = 0 := by
  obtain ⟨q, hq, proj, supp⟩ := range_cut hb
  have h : (1 - q) * b = 0 :=
    (supp _).mpr (by rw [sub_mul, one_mul, proj.isIdempotentElem.eq, sub_self])
  rcases lat q hq proj ((supp _).mp (stable _ (sub_mem (one_mem _) hq) h)) with e | e
  · exact (hne (by simpa [e] using h)).elim
  · simpa [e] using (supp z).mp hz

/-- Scalar coefficient form of weak operator convergence. -/
def WeakLimit (x : ℕ → (H →L[ℂ] H)) (a : (H →L[ℂ] H)) : Prop :=
  ∀ v w : H, Tendsto (fun n => ⟪v, x n w⟫_ℂ) atTop (𝓝 ⟪v, a w⟫_ℂ)

theorem weak_left_zero {x : ℕ → (H →L[ℂ] H)} {a z : (H →L[ℂ] H)} (hw : WeakLimit x a)
    (hz : Tendsto (fun n => z * x n) atTop (𝓝 0)) : z * a = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  have hn : Tendsto (fun n => ⟪v, (z * x n) w⟫_ℂ) atTop (𝓝 ⟪v, (0 : (H →L[ℂ] H)) w⟫_ℂ) :=
    by
      have c : Continuous (fun r : H →L[ℂ] H => ⟪v, r w⟫_ℂ) :=
        continuous_const.inner (continuous_id.clm_apply continuous_const)
      exact (c.tendsto _).comp hz
  have hw' := hw (adjoint z v) w
  simp only [adjoint_inner_left] at hw'
  exact tendsto_nhds_unique hw' hn

/-- Proposition 3.2. Weak convergence is needed only on projections. -/
theorem polynomial_transfer (hE : FaithfulBimodule M A E)
    (hT : T ∈ A) (hne : T ≠ 0) (lat : TrivialLattice A T)
    (d : ℕ → (H →L[ℂ] H)) (hd : ∀ n, ‖d n‖ ≤ 1)
    (hw : ∀ p ∈ M, IsStarProjection p →
      WeakLimit (fun n => d n * p * star (d n)) (E p))
    (f : ℕ → ℂ[X])
    (hf : Tendsto (fun n => ‖aeval T (f n) - T ^ 2 * d n‖) atTop (𝓝 0)) :
    TrivialLattice M T := by
  intro p hp proj hinv
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  have hb : E p ≠ 0 := by
    intro h
    exact hp0 (hE.faithful p hp (by rw [proj.isSelfAdjoint.star_eq, proj.isIdempotentElem.eq, h]))
  have hstable : ∀ a ∈ A, a * E p = 0 → a * T * E p = 0 := by
    intro a ha he
    apply (hE.cancel hp proj (mul_mem ha hT)).mpr
    have ap := (hE.cancel hp proj ha).mp he
    rw [mul_assoc, (invariant_iff_mul_eq _ _).mp hinv, ← mul_assoc a, ← mul_assoc a, ap,
      zero_mul, zero_mul]
  have hcancel := cancel_dense lat (hE.maps p hp) hb hstable
  have htc := cancel_dense lat hT hne (fun a _ ha => by rw [ha, zero_mul])
  have hy := compressed_tendsto_zero proj.isIdempotentElem.eq hinv d f hf
  have hzero : (1 - p) * T ^ 2 * E p = 0 := by
    apply weak_left_zero (hw p hp proj)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hy)
    rw [← mul_assoc _ _ (star _), ← mul_assoc _ (d n) p, mul_assoc (1 - p) (T ^ 2)]
    refine (norm_mul_le _ _).trans ?_
    have ns : ‖star (d n)‖ = ‖d n‖ := adjoint.norm_map (d n)
    rw [ns]
    exact mul_le_of_le_one_right (norm_nonneg _) (hd n)
  have hz := hcancel _ hzero
  rw [sq, ← mul_assoc] at hz
  exact (sub_eq_zero.mp (htc _ (htc _ hz))).symm

end
end Relative
