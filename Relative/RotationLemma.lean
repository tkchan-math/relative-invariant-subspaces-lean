import Relative.RotationModel
/-! ## Lemma 2.3 in isolation
The limits on L¹ are stated before restricting to scalar trace tests.
This form uses neither the invariant projection obstruction nor coarse
coordinates. The high inequality is in trace quadratic forms. -/
namespace Relative
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {d : Drops μ} {c : CircleTests d Y}
    {R : Type*} [NormedRing R] [StarRing R] {τ : FiniteTrace R} {T : R}

theorem rotation_lemma (m : RotationModel τ T c) (a : d.Scales) :
    T ≠ 0 ∧ ‖T‖ ≤ 1 ∧
    Tendsto (fun n : ℕ => ‖T^n‖ ^ (1/(n : ℝ))) atTop (𝓝 0) ∧
    ∃ (n : ℕ → ℕ) (S : ℕ → Set X) (A b : ℕ → ℝ),
      c.Half S ∧ c.Half (fun j => c.back (n j) ⁻¹' S j) ∧
      Tendsto (fun j => b j / A j) atTop (𝓝 0) ∧
      ∀ j, 0 < n j ∧ 0 < A j ∧ MeasurableSet (S j) ∧
        IsStarProjection (m.cut (S j)) ∧ T^n j = m.U^n j * m.h (n j) ∧
        m.cut (S j) * m.h (n j) = m.h (n j) * m.cut (S j) ∧
        m.U^n j * m.cut (S j) * star (m.U^n j) = m.cut (c.back (n j) ⁻¹' S j) ∧
        (∀ x : R, A j * τ.tr (star x * (m.cut (S j)*x)) ≤
          τ.tr (star x * (m.h (n j)*m.cut (S j)*x))) ∧
        ‖m.h (n j) * (1-m.cut (S j))‖ ≤ b j := by
  obtain ⟨n,pos,lim,rot⟩ := c.both
  refine ⟨?_,?_,rotation_roots _ d.rate d.offset (fun _ => norm_nonneg _) (d.growth a)
    (fun s k => m.dom _ _ (d.majorant s k)),n,fun j => (d.hits j (n j))ᶜ,
    fun j => d.high j (n j),fun j => d.low j (n j),lim,rot,d.separation a n,?_⟩
  · intro ht
    obtain ⟨z,hz⟩ := (m.faithful ht).exists
    exact (d.positive_weight 1 z).1.ne' hz
  · simpa only [pow_one] using m.dom 1 1
      (Eventually.of_forall fun z => (d.positive_weight 1 z).2)
  · intro j
    have ms := (d.measurable_hits j (n j)).compl
    refine ⟨pos j,mul_pos (Real.exp_pos _) (Real.exp_pos _),ms,m.proj _ ms,m.power _,
      m.comm _ _ ms,m.cov _ _ ms,
      m.order _ _ _ ms (Eventually.of_forall (d.on_good j (n j))),
      m.restrict _ _ _ ms (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_⟩
    filter_upwards [d.finite_tail (n j)] with x hx
    exact fun bad => d.on_hit (not_not.mp bad) hx
end
end Relative
