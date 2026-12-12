import Relative.Coefficients
import Relative.Applications

/-! ## Weak limits on a coarse correspondence
Elementary vectors can belong to different summands. In that case the
scalar product on one leg is set to zero. Only single-leg weak limits
appear as hypotheses. -/

namespace Relative
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The last field describes elementary vectors in the Hilbert direct sum.
a and b are their two Gram coefficients, l and r the corresponding
coefficients after applying one leg. -/
structure CoarseTest (L R : ℕ → H →L[ℂ] H) (t : ℝ) : Prop where
  lc : ∀ n, ‖L n‖ ≤ 1
  rc : ∀ n, ‖R n‖ ≤ 1
  lp : ∀ n, IsStarProjection (L n)
  rp : ∀ n, IsStarProjection (R n)
  elementary : ∃ S : Set H, Dense (Submodule.span ℂ S : Set H) ∧
    ∀ v ∈ S, ∀ w ∈ S, ∃ (a b : ℂ) (l r : ℕ → ℂ),
      ⟪v,w⟫_ℂ = a*b ∧
      (∀ n, ⟪v, L n w⟫_ℂ = l n * b) ∧
      (∀ n, ⟪v, R n w⟫_ℂ = a * r n) ∧
      (∀ n, ⟪v, L n (R n w)⟫_ℂ = l n * r n) ∧
      Tendsto l atTop (𝓝 (t*a)) ∧ Tendsto r atTop (𝓝 (t*b))

variable {L R : ℕ → H →L[ℂ] H} {t : ℝ}

theorem coarse_limits (h : CoarseTest L R t) :
    WeakLimit L ((t : ℂ) • 1) ∧ WeakLimit R ((t : ℂ) • 1) ∧
      WeakLimit (fun n => L n * R n) ((t : ℂ)^2 • 1) := by
  obtain ⟨S,hd,elem⟩ := h.elementary
  refine ⟨total_weak_limit _ _ 1 h.lc S hd ?_, total_weak_limit _ _ 1 h.rc S hd ?_,
    total_weak_limit _ _ 1 (fun n => (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (h.rc n)).trans (h.lc n))) S hd ?_⟩
  · intro v hv w hw
    obtain ⟨a,b,l,r,e,le,_,_,hl,_⟩ := elem v hv w hw
    change Tendsto (fun n => ⟪v,L n w⟫_ℂ) atTop (𝓝 ⟪v,(t : ℂ) • w⟫_ℂ)
    simpa only [le, inner_smul_right, e, mul_assoc] using
      hl.mul (tendsto_const_nhds (x := b))
  · intro v hv w hw
    obtain ⟨a,b,l,r,e,_,re,_,_,hr⟩ := elem v hv w hw
    change Tendsto (fun n => ⟪v,R n w⟫_ℂ) atTop (𝓝 ⟪v,(t : ℂ) • w⟫_ℂ)
    simp only [re, inner_smul_right, e, mul_left_comm (t : ℂ) a b]
    exact (tendsto_const_nhds (x := a)).mul hr
  · intro v hv w hw
    obtain ⟨a,b,l,r,e,_,_,lr,hl,hr⟩ := elem v hv w hw
    change Tendsto (fun n => ⟪v,L n (R n w)⟫_ℂ) atTop (𝓝 ⟪v,(t : ℂ)^2 • w⟫_ℂ)
    simp only [lr, inner_smul_right, e,
      sq, mul_mul_mul_comm (t : ℂ) (t : ℂ) a b]
    exact hl.mul hr

theorem projection_mass {P : H →L[ℂ] H} (hp : IsStarProjection P) (v : H) :
    ‖P v‖^2 = (⟪v, P v⟫_ℂ).re := by
  have sa : adjoint P = P := hp.isSelfAdjoint.star_eq
  have eq : ⟪P v, P v⟫_ℂ = ⟪v, P v⟫_ℂ := by
    calc
      _ = ⟪adjoint P v, P v⟫_ℂ := by rw [sa]
      _ = ⟪v, P (P v)⟫_ℂ := adjoint_inner_left _ _ _
      _ = _ := by
        change ⟪v, (P*P) v⟫_ℂ = _
        rw [hp.isIdempotentElem.eq]
  rw [← eq]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (P v)).symm

theorem coarse_norm_limit (h : CoarseTest L R t) (v : H) :
    Tendsto (fun n => ‖L n v - R n v‖ ^ 2 / 2) atTop (𝓝 (t*(1-t)*‖v‖^2)) := by
  obtain ⟨hl,hr,hm⟩ := coarse_limits h
  have re {X : ℕ → H →L[ℂ] H} {s : ℝ} (hw : WeakLimit X ((s : ℂ) • 1)) :
      Tendsto (fun n => (⟪v, X n v⟫_ℂ).re) atTop (𝓝 (s * ‖v‖^2)) := by
    have hv := (Complex.continuous_re.tendsto _).comp (hw v v)
    change Tendsto (fun n => (⟪v, X n v⟫_ℂ).re) atTop (𝓝 (⟪v, (s : ℂ) • v⟫_ℂ).re) at hv
    have mass : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    simpa only [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mass] using hv
  have mix : WeakLimit (fun n => L n * R n) (((t^2 : ℝ) : ℂ) • 1) := by
    rw [Complex.ofReal_pow]; exact hm
  refine (coarse_component t ‖v‖ (re hl) (re hr) (re mix)).congr' ?_
  apply Eventually.of_forall
  intro n
  have sa : adjoint (L n) = L n := (h.lp n).isSelfAdjoint.star_eq
  have eq : ⟪L n v, R n v⟫_ℂ = ⟪v, L n (R n v)⟫_ℂ := by
    simpa only [sa] using adjoint_inner_left (L n) (R n v) v
  change ((⟪v, L n v⟫_ℂ).re + (⟪v, R n v⟫_ℂ).re)/2 - (⟪v, L n (R n v)⟫_ℂ).re = ‖L n v - R n v‖ ^ 2 / 2
  rw [norm_sub_sq (𝕜 := ℂ), projection_mass (h.lp n), projection_mass (h.rp n), eq]
  change _ = ((⟪v,L n v⟫_ℂ).re - 2 * (⟪v,L n (R n v)⟫_ℂ).re + (⟪v,R n v⟫_ℂ).re) / 2
  ring
end
end Relative
