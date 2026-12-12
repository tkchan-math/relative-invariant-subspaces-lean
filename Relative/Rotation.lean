import Relative.Finite
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Scalar parts of the rotation proof and the finite-factor interface

No imported rotation theorem is postulated. The reusable obstruction in the
external project is a hypothesis on the very same concrete operator. -/
namespace Relative
open Filter
open scoped Topology

/-- Selecting the first integer whose union of translates covers half the circle.
The uncovered mass overshoots its target by at most one new translate. -/
theorem half_crossing (g : ℕ → ℝ) (δ : ℝ) (initial : g 0 = 0)
    (step : ∀ n, g (n+1) ≤ g n + δ) (hit : ∃ n, 1 / 2 ≤ g n) :
    ∃ n, 0 < n ∧ (∀ k < n, g k < 1 / 2) ∧
      1 / 2 - δ ≤ 1 - g n ∧ 1 - g n ≤ 1 / 2 := by
  classical
  have h := Nat.find_spec hit
  have before (k : ℕ) (hk : k < Nat.find hit) : g k < 1 / 2 :=
    lt_of_not_ge (Nat.find_min hit hk)
  refine ⟨Nat.find hit, ?_, before, ?_, ?_⟩
  · by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, initial] at h
    linarith
  · cases he : Nat.find hit with
    | zero => rw [he, initial] at h; linarith
    | succ m =>
      have hm := before m (by rw [he]; exact Nat.lt_succ_self m)
      linarith only [step m, hm]
  · linarith

theorem half_limit (u δ : ℕ → ℝ) (small : Tendsto δ atTop (𝓝 0))
    (bound : ∀ j, 1 / 2 - δ j ≤ u j ∧ u j ≤ 1 / 2) :
    Tendsto u atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun j => 1 / 2 - δ j) atTop (𝓝 (1 / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1/2 : ℝ))).sub small
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun j => (bound j).1) (fun j => (bound j).2)

/-- The common factor in b_j and A_j may itself be arbitrarily small. -/
theorem cost_ratio (c C L : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (growth : Tendsto (fun j => C j - L j) atTop atTop) :
    Tendsto (fun j => c j * Real.exp (-C j) / (c j * Real.exp (-L j))) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp growth
  refine h.congr' (Eventually.of_forall fun j => ?_)
  change Real.exp (-(C j - L j)) = c j * Real.exp (-C j) / (c j * Real.exp (-L j))
  rw [mul_div_mul_left _ _ (hc j).ne', ← Real.exp_sub]
  congr 1
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P M : VonNeumannAlgebra H} {T : H →L[ℂ] H}

omit [CompleteSpace H] in
/-- The fixed-step uniform ergodic estimates can be used one at a time. -/
theorem roots_from_majorants (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (bound : ∀ j, ∀ᶠ n : ℕ in atTop, ‖T ^ n‖ ^ (1 / (n : ℝ)) ≤ u j) :
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (Real.rpow_nonneg (norm_nonneg _) _)
  · intro a ha
    obtain ⟨j,hj⟩ := (hu.eventually (gt_mem_nhds ha)).exists
    exact (bound j).mono (fun n hn => hn.trans_lt hj)

/-- Assembly from an obstruction for the measurable weight and the
projection estimates in the prescribed inclusion. -/
theorem rotation_transfer (est : FiniteEstimates P M T)
    (mem : T ∈ P) (ne : T ≠ 0) (norm : ‖T‖ ≤ 1)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
    (bound : ∀ j, ∀ᶠ n : ℕ in atTop, ‖T ^ n‖ ^ (1 / (n : ℝ)) ≤ u j)
    (obstruction : ∀ p ∈ P, IsStarProjection p → (1 - p) * T * p = 0 → p = 0 ∨ p = 1) :
    RelativeWitness M T :=
  finite_transfer est ⟨mem, ne, norm, roots_from_majorants u hu bound, obstruction⟩
end Relative
