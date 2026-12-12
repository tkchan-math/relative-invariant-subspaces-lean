import Relative.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative finite transfer

The tracial identity is algebraic. The polar support and order estimates are
kept separate. The last step uses an eventual lower bound at each fixed
projection, allowing the normalized defects to be unbounded. -/
namespace Relative
open Filter
open scoped Topology

section Trace
variable {R : Type*} [Ring R] (tr : R →+ ℝ)
    (cyc : ∀ x y, tr (x * y) = tr (y * x))

include cyc in
theorem trace_sandwich {p : R} (hp : p * p = p) (a : R) :
    tr (p * a * p) = tr (a * p) := by
  rw [cyc (p * a) p, ← mul_assoc, hp, cyc]

include cyc in
theorem trace_gain {p e : R} (hp : p * p = p) (he : e * e = e) :
    let z := p * e * p
    tr (z + z - z * z) = tr (e * p) +
      tr ((e * p - p * e) * (p * e - e * p)) / 2 := by
  have h₁ : tr (e * p * (p * e)) = tr (e * p) := by
    rw [← mul_assoc, mul_assoc e p p, hp, trace_sandwich tr cyc he, cyc p e]
  have h₂ : tr (p * e * (e * p)) = tr (e * p) := by
    rw [← mul_assoc, mul_assoc p e e, he, trace_sandwich tr cyc hp]
  have h₃ : tr (p * e * p * (p * e * p)) = tr (e * p * (e * p)) := by
    simp only [mul_assoc]
    rw [← mul_assoc p p, hp, cyc p, mul_assoc, mul_assoc, mul_assoc, hp]
  have h₄ : tr (p * e * (p * e)) = tr (e * p * (e * p)) := by
    rw [mul_assoc p e, cyc p]
    simp only [mul_assoc]
  dsimp only
  rw [map_sub, map_add, trace_sandwich tr cyc hp, h₃, sub_mul, mul_sub, mul_sub,
    map_sub, map_sub, map_sub, h₁, h₂, h₄]
  ring

include cyc in
/-- Scalar trace comparison after polar decomposition. The two inequalities
are the order estimates for the transported cut c against q and 1-q. -/
theorem trace_comparison {p e q w v : R} (hp : p * p = p) (he : e * e = e)
    (k : R) (hk : k = p * e * p + p * e * p - p * e * p * (p * e * p))
    (hs : k * (v * w) = k) (h₁ : tr (w * k * v * q) ≤ tr (e * q))
    (loss : ℝ) (h₂ : tr ((1 - q) * (w * k * v)) ≤ loss) :
    tr ((e * p - p * e) * (p * e - e * p)) / 2 ≤ tr (e * q) - tr (e * p) + loss := by
  have hc : tr (w * k * v) = tr k := by
    rw [mul_assoc, cyc w, mul_assoc, hs]
  have hz := trace_gain tr cyc hp he
  dsimp only at hz
  rw [← hk] at hz
  rw [sub_mul, one_mul, map_sub, hc, cyc q] at h₂
  linarith only [hz, h₁, h₂]
end Trace

/-- The lower-bound half of (2.4), expressed without a boundedness assumption
on the normalized defects. L is the squared off-factor contribution times
t(1-t). Here C is the half commutator square and G its coarse component. -/
theorem eventual_defect {C G D U V : ℕ → ℝ} {L : ℝ}
    (coarse : Tendsto G atTop (𝓝 L)) (part : ∀ j, G j ≤ C j)
    (gap : Tendsto U atTop (𝓝 0)) (tail : Tendsto V atTop (𝓝 0))
    (nonneg : ∀ j, 0 ≤ D j + V j)
    (cmp : ∀ j, C j ≤ U j + 2 * (D j + V j)^2)
    {r : ℝ} (hr : 2 * r^2 < L) : ∀ᶠ j in atTop, r < D j := by
  have hlim : Tendsto (fun j => G j - (U j + 2 * (r + V j)^2)) atTop (𝓝 (L - 2 * r^2)) := by
    simpa only [add_zero, zero_add] using
      coarse.sub (gap.add ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_const_nhds (x := r)).add tail).pow 2)))
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_pos.mpr hr))] with j hj
  change 0 < G j - (U j + 2 * (r + V j)^2) at hj
  by_contra! bad
  have h := pow_le_pow_left₀ (nonneg j) (add_le_add bad (le_refl (V j))) 2
  linarith only [hj, part j, cmp j, h]

/-- The pointwise trace and coarse estimates used as input to finite transfer.
The residual vanishes exactly on the indicated subfactor. -/
structure FiniteEstimates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P M : VonNeumannAlgebra H) (T : H →L[ℂ] H) where
  incl : P ≤ M
  power : ℕ → ℕ
  measure : ℕ → (H →L[ℂ] H) → ℝ
  atZero : ∀ j, measure j 0 = 0
  residual : (H →L[ℂ] H) → ℝ
  detect : ∀ p ∈ M, IsStarProjection p → p ∉ P → 0 < residual p
  estimates : ∀ p ∈ M, IsStarProjection p →
    let D := fun j => measure j ((1 - p) * T ^ power j * p)
    ∃ C G U V : ℕ → ℝ, Tendsto G atTop (𝓝 (residual p)) ∧ (∀ j, G j ≤ C j) ∧
      Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧ (∀ j, 0 ≤ D j + V j) ∧
      ∀ j, C j ≤ U j + 2 * (D j + V j)^2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P M : VonNeumannAlgebra H} {T : H →L[ℂ] H}

theorem finite_localization (h : FiniteEstimates P M T)
    (p : H →L[ℂ] H) (hm : p ∈ M) (hp : IsStarProjection p)
    (hi : (1 - p) * T * p = 0) : p ∈ P := by
  by_contra bad
  obtain ⟨C,G,U,V,hg,part,gap,tail,nn,cmp⟩ := h.estimates p hm hp
  have pos : 2 * (0 : ℝ)^2 < h.residual p := by simpa using h.detect p hm hp bad
  obtain ⟨j, hj⟩ := (eventual_defect hg part gap tail nn cmp pos).exists
  rw [invariant_pow hp.isIdempotentElem.eq hi, h.atZero] at hj
  exact lt_irrefl _ hj

theorem finite_transfer (h : FiniteEstimates P M T) (w : RelativeWitness P T) :
    RelativeWitness M T :=
  of_localization (fun _ hx => h.incl hx) w (finite_localization h)

end Relative
