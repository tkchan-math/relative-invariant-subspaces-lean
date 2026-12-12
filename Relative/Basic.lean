import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Normed.Algebra.Basic

/-! The relative witness and the polynomial compression argument in Sections 1–3. -/

namespace Relative
open Filter Polynomial
open scoped Topology

section Elementary
variable {A : Type*} [Ring A]

theorem invariant_iff_mul_eq (T p : A) :
    (1 - p) * T * p = 0 ↔ T * p = p * T * p := by
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero]

theorem invariant_of_commute {T p : A} (hp : p * p = p) (hc : Commute p T) :
    (1 - p) * T * p = 0 := by
  rw [invariant_iff_mul_eq, hc.eq, mul_assoc, hp]
end Elementary

section Algebra
variable {R : Type*} [Ring R] {p T S : R}

/-- A one-sided invariant idempotent remains invariant under products. -/
theorem invariant_mul (hS : (1 - p) * S * p = 0) (hT : (1 - p) * T * p = 0) :
    (1 - p) * (S * T) * p = 0 := by
  calc
    _ = ((1 - p) * S) * (T * p) := by simp only [mul_assoc]
    _ = ((1 - p) * S) * (p * (T * p)) := by
      exact congrArg (fun y => ((1 - p) * S) * y)
        (((invariant_iff_mul_eq T p).mp hT).trans (mul_assoc p T p))
    _ = 0 := by rw [← mul_assoc, hS, zero_mul]

/-- Proposition 2.2, the passage to powers. -/
theorem invariant_pow (hp : p * p = p) (hT : (1 - p) * T * p = 0) (n : ℕ) :
    (1 - p) * T ^ n * p = 0 := by
  induction n with
  | zero => rw [pow_zero, mul_one, sub_mul, one_mul, hp, sub_self]
  | succ n ih => rw [pow_succ]; exact invariant_mul ih hT

/-- Proposition 3.2, the step that uses ordinary polynomials and no adjoints. -/
theorem invariant_aeval [Algebra ℂ R] (hp : p * p = p)
    (hT : (1 - p) * T * p = 0) (f : ℂ[X]) :
    (1 - p) * aeval T f * p = 0 := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact invariant_of_commute hp (Algebra.commutes a p).symm
  | add f g hf hg => rw [map_add, mul_add, add_mul, hf, hg, add_zero]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact invariant_mul ih hT
end Algebra

section Approximation
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {p T : R}

/-- Equation (3.2) implies norm convergence of the compressed operators Y_k.
This conclusion does not require a trace or a conditional expectation. -/
theorem compressed_tendsto_zero (hp : p * p = p) (hT : (1 - p) * T * p = 0)
    (d : ℕ → R) (f : ℕ → ℂ[X])
    (ha : Tendsto (fun n => ‖aeval T (f n) - T ^ 2 * d n‖) atTop (𝓝 0)) :
    Tendsto (fun n => (1 - p) * (T ^ 2 * d n) * p) atTop (𝓝 0) := by
  have h : Tendsto (fun n => aeval T (f n) - T ^ 2 * d n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr ha
  have hl := ((tendsto_const_nhds (x := 1 - p)).mul h).mul (tendsto_const_nhds (x := p))
  have cancel (n : ℕ) :
      -((1 - p) * (aeval T (f n) - T ^ 2 * d n) * p) = (1 - p) * (T ^ 2 * d n) * p := by
    rw [mul_sub, sub_mul, invariant_aeval hp hT, zero_sub, neg_neg]
  simpa only [cancel, mul_zero, zero_mul, neg_zero] using hl.neg

/-- Also obtain norm convergence of the products used in the weak-limit step. -/
theorem compressed_product_tendsto_zero [StarRing R] [ContinuousStar R]
    (hp : p * p = p) (hT : (1 - p) * T * p = 0)
    (d : ℕ → R) (f : ℕ → ℂ[X])
    (ha : Tendsto (fun n => ‖aeval T (f n) - T ^ 2 * d n‖) atTop (𝓝 0)) :
    Tendsto (fun n => let y := (1 - p) * (T ^ 2 * d n) * p
                      y * star y) atTop (𝓝 0) := by
  have h := compressed_tendsto_zero hp hT d f ha
  simpa only [zero_mul] using h.mul h.star
end Approximation

section Relative
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The ambient projection condition (1.1) is independent of generation. -/
def TrivialLattice (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) : Prop :=
  ∀ p ∈ M, IsStarProjection p → (1 - p) * T * p = 0 → p = 0 ∨ p = 1

/-- The operator conditions in (1.1). Expected hyperfinite containment
belongs in a separate statement about the witness. -/
def RelativeWitness (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) : Prop :=
  T ∈ M ∧ T ≠ 0 ∧ ‖T‖ ≤ 1 ∧
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
    TrivialLattice M T

/-- Conditional assembly for the finite case. The new analytic task in
Proposition 2.2 is precisely to supply the localization hypothesis. -/
theorem of_localization {P M : VonNeumannAlgebra H} {T : H →L[ℂ] H}
    (incl : ∀ x ∈ P, x ∈ M) (w : RelativeWitness P T)
    (loc : ∀ p ∈ M, IsStarProjection p → (1 - p) * T * p = 0 → p ∈ P) :
    RelativeWitness M T := by
  obtain ⟨hP, hn, hb, hlim, hLat⟩ := w
  exact ⟨incl T hP, hn, hb, hlim, fun p hm hp hi => hLat p (loc p hm hp hi) hp hi⟩
end Relative


end Relative
