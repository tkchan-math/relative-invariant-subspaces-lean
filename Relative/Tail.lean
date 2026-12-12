import Relative.Structure

/-! ## Relative commutants of tails, Sections 4–5
The same matrix computation works for a diagonal tail and a full tail.
The sum over c turns one matrix entry into a scalar matrix over the
remaining algebra. In particular it commutes with the prefix diagonal. -/
namespace Relative
open Finset

variable {R I : Type*} [Ring R] [Fintype I] [DecidableEq I]

/-- Matrix amplification of the (a,b)-entry of x. -/
def amplified_entry (e : I → I → R) (x : R) (a b : I) : R := ∑ c, e c a * x * e b c

theorem entry_commutes (e : I → I → R)
    (matrix : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (x : R) (a b i j : I) : e i j * amplified_entry e x a b = amplified_entry e x a b * e i j := by
  unfold amplified_entry
  rw [mul_sum, sum_mul, sum_eq_single j]
  · rw [sum_eq_single i]
    · rw [← mul_assoc (e i j), ← mul_assoc (e i j), matrix, ite_eq_left rfl, mul_assoc _ (e b i),
        matrix, ite_eq_left rfl]
    · intro c _ h
      rw [mul_assoc _ (e b c), matrix, ite_eq_right h, mul_zero]
    · simp
  · intro c _ h
    rw [← mul_assoc (e i j), ← mul_assoc (e i j), matrix, ite_eq_right (Ne.symm h), zero_mul, zero_mul]
  · simp

/-- It suffices that every element commuting with both the prefix and
the tail belongs to P. For a diagonal tail this follows from D' ∩ B=D.
For the full tail it follows from P' ∩ B being scalar. -/
theorem tail_commutant (P : Subring R) (S : Set R) (e : I → I → R)
    (matrix : ∀ a b c d, e a b * e c d = if b = c then e a d else 0)
    (total : ∑ i, e i i = 1) (mem : ∀ a b, e a b ∈ P)
    (legs : ∀ z ∈ S, ∀ a b, z * e a b = e a b * z)
    (joint : ∀ y : R, (∀ i j, e i j*y = y*e i j) → (∀ z ∈ S, z*y = y*z) → y ∈ P)
    (x : R) (hx : ∀ z ∈ S, z*x = x*z) : x ∈ P := by
  have h (a b : I) : amplified_entry e x a b ∈ P := by
    apply joint _ (entry_commutes e matrix x a b)
    intro z hz
    unfold amplified_entry
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc z, ← mul_assoc z, legs z hz, mul_assoc _ z, hx z hz, mul_assoc _ (x*z),
      mul_assoc x z, legs z hz]
    simp only [mul_assoc]
  have cut (a b : I) : e a a * x * e b b ∈ P := by
    have eq : amplified_entry e x a b * e a b = e a a * x * e b b := by
      unfold amplified_entry
      rw [sum_mul, sum_eq_single a]
      · rw [mul_assoc _ (e b a), matrix, ite_eq_left rfl]
      · intro c _ ne
        rw [mul_assoc _ (e b c), matrix, ite_eq_right ne, mul_zero]
      · simp
    rw [← eq]
    exact mul_mem (h a b) (mem a b)
  have all : (∑ i, e i i) * x * (∑ i, e i i) ∈ P := by
    rw [sum_mul, sum_mul]
    apply P.sum_mem
    intro a _
    rw [mul_sum]
    exact P.sum_mem (fun b _ => cut a b)
  rwa [total,one_mul,mul_one] at all
end Relative
