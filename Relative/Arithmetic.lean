import Relative.Rotation
import Relative.Coefficients
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! ## Lemma 2.3, floor arithmetic and periodic indicators
Telescoping gives a direct uniform error of one per frequency.
This removes the need for an additional uniform ergodic theorem. -/
namespace Relative
open Filter Finset
open scoped Topology

theorem rotation_carry (v α : ℝ) (r : ℕ) :
    ⌊Int.fract (v + r*α) + α⌋ = ⌊v + (↑(r+1 : ℕ) : ℝ)*α⌋ - ⌊v + r*α⌋ := by
  rw [Int.fract, sub_add_eq_add_sub, Int.floor_sub_intCast, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, ← add_assoc]

theorem rotation_floor (v α : ℝ) (hv : 0 ≤ v) (hv' : v < 1) (n : ℕ) :
    ∑ r ∈ range n, ⌊Int.fract (v + r*α) + α⌋ = ⌊v + n*α⌋ := by
  induction n with
  | zero => simp [(Int.floor_eq_zero_iff.mpr ⟨hv,hv'⟩ : ⌊v⌋ = 0)]
  | succ n ih =>
    rw [sum_range_succ, ih, rotation_carry, add_sub_cancel]

theorem floor_remainder (v a : ℝ) (hv : 0 ≤ v) (hv' : v < 1) :
    0 ≤ ⌊v + a⌋ - ⌊a⌋ ∧ ⌊v+a⌋ - ⌊a⌋ ≤ 1 := by
  have h := Int.floor_mono (show a ≤ v+a from le_add_of_nonneg_left hv)
  have k := Int.floor_mono (show v+a ≤ a+1 by linarith only [hv'])
  rw [Int.floor_add_one] at k
  omega

/-- All coordinates before the cut can be flattened into one finite set. -/
theorem prefix_range {ι : Type*} (S : Finset ι) (v a C : ι → ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i ∧ v i < 1) (hc : ∀ i ∈ S, 0 ≤ C i) :
    let B := ∑ i ∈ S, C i * (⌊a i⌋ : ℝ)
    let P := ∑ i ∈ S, C i * (⌊v i+a i⌋ : ℝ)
    B ≤ P ∧ P ≤ B + ∑ i ∈ S, C i := by
  dsimp only
  rw [← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i hi
    have h := (floor_remainder _ (a i) (hv i hi).1 (hv i hi).2).1
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (sub_nonneg.mp h)) (hc i hi)
  · apply sum_le_sum
    intro i hi
    have h := (floor_remainder _ (a i) (hv i hi).1 (hv i hi).2).2
    have hh : (⌊v i+a i⌋ : ℝ) ≤ (⌊a i⌋ : ℝ) + 1 := by
      exact_mod_cast (show ⌊v i+a i⌋ ≤ ⌊a i⌋ + 1 by omega)
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hh (hc i hi)

theorem rotation_ranges {B P L tail C : ℝ} (lo : B ≤ P) (hi : P ≤ B + L) :
    (tail = 0 → Real.exp (-B) * Real.exp (-L) ≤ Real.exp (-(P+tail))) ∧
    (C ≤ tail → Real.exp (-(P+tail)) ≤ Real.exp (-B) * Real.exp (-C)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Lower bound from a single fixed block of the full logarithmic cost. -/
theorem block_cost {ι : Type*} (S : Finset ι) (v α : ι → ℝ)
    (hv : ∀ i ∈ S, 0 ≤ v i) (C : ℝ) (hc : 0 ≤ C) (n : ℕ) :
    (n : ℝ) * (C * ∑ i ∈ S, α i) - S.card * C ≤
      ∑ i ∈ S, C * (⌊v i + n * α i⌋ : ℝ) := by
  have eq : (n : ℝ) * (C * ∑ i ∈ S, α i) - S.card * C =
      ∑ i ∈ S, C * ((n : ℝ) * α i - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  rw [eq]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [hv i hi, Int.lt_floor_add_one (v i + n * α i)]

/-- Growth of Cⱼ minus the earlier block cost. It already suffices to
retain the lower bound m⁶ on Cⱼ. Here m is the previous block size. -/
theorem cost_gap (C L m : ℕ → ℝ)
    (size : ∀ᶠ j : ℕ in atTop, (j : ℝ) + 1 ≤ m j)
    (big : ∀ᶠ j in atTop, m j ^ 6 ≤ C j)
    (small : ∀ᶠ j in atTop, L j ≤ j * m j ^ 3) :
    Tendsto (fun j => C j - L j) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [size,big,small] with j hj hb hs
  have one : 1 ≤ m j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have k := pow_le_pow_right₀ one (by decide : 4 ≤ 6)
  have k' := pow_le_pow_right₀ one (by decide : 1 ≤ 3)
  have hi := mul_le_mul_of_nonneg_right hj (pow_nonneg (zero_le_one.trans one) 3)
  linarith only [k,k',hi,hj,hb,hs]

/-- A norm bound obtained by retaining any one block suffices.
Rate is Cⱼ ∑ αᵢ, offset is mⱼ Cⱼ. -/
theorem rotation_roots (u rate offset : ℕ → ℝ)
    (nn : ∀ n, 0 ≤ u n) (grow : Tendsto rate atTop atTop)
    (norm : ∀ j n, u n ≤ Real.exp (offset j - (n : ℝ) * rate j)) :
    Tendsto (fun n => u n ^ (1/(n : ℝ))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (Real.rpow_nonneg (nn n) _)
  · intro a ha
    obtain ⟨j,hj⟩ := (grow.eventually (eventually_gt_atTop (1 - Real.log a))).exists
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (offset j)),
      eventually_gt_atTop 0] with n hn hpos
    have np : 0 < (n : ℝ) := by exact_mod_cast hpos
    refine lt_of_le_of_lt (Real.rpow_le_rpow (nn n) (norm j n) (by positivity)) ?_
    rw [← Real.exp_mul, ← Real.lt_log_iff_exp_lt ha, ← div_eq_mul_one_div, div_lt_iff₀ np]
    change offset j < (n : ℝ) at hn
    change 1 - Real.log a < rate j at hj
    linarith only [hn, mul_lt_mul_of_pos_right hj np]

/-- Pair the periodic indicators with L¹. Translation gives the scalar
phase identity. Density and the vanishing of nonconstant modes are used
for the original and translated indicators separately. -/
theorem periodic_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → X →ₗ[ℂ] ℂ) (g : X →L[ℂ] ℂ) (χ : ℤ → X)
    (total : Dense (Submodule.span ℂ (Set.range χ) : Set X))
    (bound : ∀ n x, ‖f n x‖ ≤ ‖x‖)
    (mass : Tendsto (fun n => f n (χ 0)) atTop (𝓝 (g (χ 0))))
    (mean : ∀ k ≠ 0, g (χ k) = 0)
    (phase : ℕ → ℤ → ℂ)
    (period : ∀ n k, phase n k * f n (χ k) = f n (χ k))
    (escape : ∀ k ≠ 0, ∀ᶠ n in atTop, phase n k ≠ 1) :
    ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  intro x
  refine dense_limits (fun n v => f n v) g g.continuous 1 ?_ _ ?_ x (total x)
  · intro n v w
    rw [← map_sub, one_mul]
    exact bound n _
  · intro v hv
    change v ∈ Submodule.span ℂ (Set.range χ) at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      by_cases hk : k = 0
      · subst k; exact mass
      rw [mean k hk]
      refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
      filter_upwards [escape k hk] with n hn
      have h : (phase n k - 1) * f n (χ k) = 0 := by
        rw [sub_mul, one_mul, period, sub_self]
      exact ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn)).symm
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
    | smul c z _ hz => simpa only [map_smul] using (tendsto_const_nhds (x := c)).smul hz
end Relative
