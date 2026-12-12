import Relative.Applications

/-! ## Lemma 3.3, in the inductive limit before choosing a representation
Index n is the old stage. The first step takes t 0 to t 1.
The two facts about the finite block are deliberately distinct. -/

namespace Relative
open Polynomial Filter
open scoped Topology
noncomputable section

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℂ R]

omit [NormedAlgebra ℂ R] in
theorem contraction_power_error {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ‖y ^ n‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hy)
    rw [pow_succ', pow_succ', Nat.cast_succ, add_mul, one_mul]
    have eq : x * x ^ n - y * y ^ n = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ih))
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)))

def polyBlock (s : Finset ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ i ∈ s, C (c i) * X ^ i

theorem polyBlock_error {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖aeval x (polyBlock s c) - aeval y (polyBlock s c)‖ ≤
      (∑ i ∈ s, (i : ℝ) * ‖c i‖) * ‖x - y‖ := by
  have h (z : R) : aeval z (polyBlock s c) = ∑ i ∈ s, c i • (z ^ i) := by
    simp only [polyBlock, map_sum, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def]
  rw [h, h, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← smul_sub, norm_smul, mul_comm (i : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (contraction_power_error hx hy i) (norm_nonneg _)

omit [NormOneClass R] in
/-- Membership in the unit ball of the ideal t² ℂ[t]. -/
def InIdeal (t b : R) : Prop := ‖b‖ ≤ 1 ∧ ∃ f : ℂ[X], b = t^2 * aeval t f

/-- Chan, §2. Both endpoint products are on the right, and the slot
projections are at the new site. The coefficient bound is the defining
property of L in the degree-restricted expansion. -/
structure SplitTower (a : R) (t first last : ℕ → R) (L τ : ℕ → ℝ) : Prop where
  limitNorm : ‖a‖ ≤ 1
  blocks : ∀ n, ‖t n‖ ≤ 1
  slots : ∀ n, ‖first n - last n‖ ≤ 1
  coeff : ∀ n, 1 ≤ L n
  expand : ∀ n b, InIdeal (t n) b → ∃ s c, aeval (t n) (polyBlock s c) = b ∧
    (∑ i ∈ s, (i : ℝ) * ‖c i‖) ≤ L n
  tail : ∀ n, ‖a - t n‖ ≤ 2 * τ n
  budget : ∀ n, 24 * L n * τ n ≤ (1 / 2 : ℝ) ^ n
  split : ∀ n x y, InIdeal (t n) x → InIdeal (t n) y → ∃ b, InIdeal (t (n+1)) b ∧
    ‖b - (x * first n + y * last n)‖ ≤ 24 * L n * τ n

variable {a : R} {t first last : ℕ → R} {L τ : ℕ → ℝ}

/-- Quantitative bound. The factor 2 is a uniform relaxation of the
three terms in the manuscript. -/
theorem split_step (h : SplitTower a t first last L τ) (n : ℕ) :
    ∃ f : ℂ[X], ‖aeval a f - a ^ 2 * (first n - last n)‖ ≤ 2 * (1 / 2 : ℝ) ^ n := by
  have sqn : ‖t n ^ 2‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (h.blocks n))
  have pos : InIdeal (t n) (t n ^ 2) := ⟨sqn, 1, by simp⟩
  have neg : InIdeal (t n) (-(t n ^ 2)) :=
    ⟨by rwa [norm_neg], -1, by simp⟩
  obtain ⟨b,hb,split⟩ := h.split n _ _ pos neg
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub] at split
  obtain ⟨s,c,ev,cost⟩ := h.expand _ _ hb
  rw [← ev] at split
  have lip := (polyBlock_error h.limitNorm (h.blocks (n+1)) s c).trans
    (mul_le_mul_of_nonneg_right cost (norm_nonneg _))
  refine ⟨polyBlock s c, (endpoint_bound (h.blocks n) h.limitNorm (h.slots n)
    _ _ _ lip split).trans ?_⟩
  have hτ : 0 ≤ τ n := by linarith only [norm_nonneg (a - t n), h.tail n]
  have h1 := mul_le_mul_of_nonneg_left (h.tail (n+1)) (zero_le_one.trans (h.coeff (n+1)))
  have h2 := mul_le_mul_of_nonneg_right (h.coeff n) hτ
  have h3 := h.budget (n+1)
  rw [pow_succ] at h3
  rw [norm_sub_rev (t n)]
  linarith only [h1,h2,h3,h.budget n,h.tail n,hτ]

theorem split_universal (h : SplitTower a t first last L τ) :
    ∃ f : ℕ → ℂ[X], Tendsto (fun n => ‖aeval a (f n) - a^2 * (first n - last n)‖)
      atTop (𝓝 0) := by
  choose f hf using split_step h
  refine ⟨f, squeeze_zero (fun _ => norm_nonneg _) hf ?_⟩
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))

/-- In the signed basis the normalized first and last projections have
matrix expansions (D+F)/2 and (D-F)/2. D is the sum of the diagonal
matrix units on the reference line, F the sum of the off-diagonal ones. -/
theorem signed_endpoint {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (p q D F : B) (hp : p + p = D + F) (hq : q + q = D - F) : p - q = F := by
  have e : (2 : ℂ) • (p - q) = (2 : ℂ) • F := by
    rw [two_smul ℂ, two_smul ℂ, sub_add_sub_comm, hp, hq]
    abel
  exact (smul_right_injective B (two_ne_zero : (2 : ℂ) ≠ 0)) e

theorem endpoint_columns {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]
    (p q u v : B) (hp : p+p = (u+v) * star (u+v)) (hq : q+q = (u-v) * star (u-v)) :
    p-q = u * star v + v * star u := by
  apply signed_endpoint p q (u * star u + v * star v)
  · rw [hp, star_add, add_mul, mul_add, mul_add]
    abel
  · rw [hq, star_sub, sub_mul, mul_sub, mul_sub]
    abel

theorem represented_split (h : SplitTower a t first last L τ)
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] :
    ∃ f : ℕ → ℂ[X], ∀ π : R →ₐ[ℂ] B, (∀ x, ‖π x‖ ≤ ‖x‖) →
      ∀ D F : ℕ → B, (∀ n, π (first n) + π (first n) = D n + F n) →
      (∀ n, π (last n) + π (last n) = D n - F n) →
      Tendsto (fun n => ‖aeval (π a) (f n) - (π a)^2 * F n‖) atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := split_universal h
  refine ⟨f, fun π contract D F h₁ h₂ => squeeze_zero (fun _ => norm_nonneg _) ?_ hf⟩
  intro n
  have e := signed_endpoint _ _ _ _ (h₁ n) (h₂ n)
  rw [aeval_algHom_apply, ← e, ← map_sub, ← map_pow, ← map_mul, ← map_sub]
  exact contract _
end
end Relative
