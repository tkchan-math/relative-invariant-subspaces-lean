import Relative.Auxiliary

/-! # Local pieces of the structural arguments in Sections 4–6 -/
namespace Relative
open Filter
open scoped Topology

/-- The controlled binary flip in (4.5). Here a,b are complementary cuts
p₊,p₋, X is the flip and Z the sign at the fresh coordinate. -/
theorem controlled_flip {R : Type*} [Ring R] (a b X Z : R)
    (ha : a*a = a) (hb : b*b = b) (hab : a*b = 0) (hba : b*a = 0)
    (ht : a+b = 1) (hx : X*X = 1) (hxa : X*a = a*X) (hxb : X*b = b*X)
    (hza : Z*a = a*Z) (hzb : Z*b = b*Z) (anti : X*Z = -(Z*X)) :
    let W := a+b*X
    W*W = 1 ∧ W*Z*W = (a-b)*Z := by
  dsimp only
  have h₁ : a*(b*X) = 0 := by rw [← mul_assoc, hab, zero_mul]
  have h₂ : b*X*a = 0 := by rw [mul_assoc, hxa, ← mul_assoc, hba, zero_mul]
  have h₃ : b*X*(b*X) = b := by
    rw [← mul_assoc, mul_assoc b X b, hxb, ← mul_assoc b b X, hb, mul_assoc, hx, mul_one]
  have square : (a+b*X)*(a+b*X) = 1 := by
    rw [add_mul, mul_add, mul_add, ha, h₁, h₂, h₃, add_zero, zero_add, ht]
  refine ⟨square, ?_⟩
  have move : (a+b*X)*Z = (a-b)*Z*(a+b*X) := by
    have hz : Z*(a+b*X) = (a-b*X)*Z := by
      rw [mul_add, hza, ← mul_assoc Z, hzb, mul_assoc b Z, sub_mul, mul_assoc b X,
        anti, mul_neg, sub_neg_eq_add]
    rw [mul_assoc (a-b), hz]
    rw [← mul_assoc, sub_mul, mul_sub, mul_sub, ha, h₁, hba, ← mul_assoc b b X,
      hb, sub_zero, zero_sub, sub_neg_eq_add]
  rw [move, mul_assoc ((a-b)*Z), square, mul_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The final GNS step in Lemma 5.1. Central vectors for every selected
diagonal are fixed by every averaging projection. Strong vanishing on the
orthogonal complement therefore gives maximal abelianness. -/
theorem diagonal_maximal (D : Set (H →L[ℂ] H)) (P B : VonNeumannAlgebra H)
    (inc : P ≤ B) (Ω : H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (Q : ℕ → H →L[ℂ] H) (maps : ∀ x ∈ B, E x ∈ P)
    (separates : ∀ x ∈ B, ∀ y ∈ B, x Ω = y Ω → x = y)
    (masa : ∀ x ∈ P, (∀ d ∈ D, Commute d x) → x ∈ D)
    (vanish : ∀ x ∈ B, Tendsto (fun n => Q n (x Ω - E x Ω)) atTop (𝓝 0))
    (fixes : ∀ x ∈ B, (∀ d ∈ D, Commute d x) →
      ∀ n, Q n (x Ω - E x Ω) = x Ω - E x Ω) :
    ∀ x ∈ B, (∀ d ∈ D, Commute d x) → x ∈ D := by
  intro x hx hd
  have hz : x Ω - E x Ω = 0 :=
    (tendsto_nhds_unique_of_forall (vanish x hx) tendsto_const_nhds (fixes x hx hd)).symm
  have he := separates x hx (E x) (inc (maps x hx)) (sub_eq_zero.mp hz)
  apply masa x _ hd
  rw [he]
  exact maps x hx

/-- Countable support in Proposition 6.1 from finite-support GNS approximants.
The right actions are continuous and represent the same tracial site on Ω.
No operator-norm approximation of x is assumed. -/
theorem gns_reducing {I : Type*} [Uncountable I] (M : VonNeumannAlgebra H)
    (site right : I → H →L[ℂ] H) (Ω : H)
    (localSite : ∀ i, site i ∈ M ∧ IsStarProjection (site i) ∧ site i ≠ 0 ∧ site i ≠ 1)
    (separates : ∀ a ∈ M, ∀ b ∈ M, a Ω = b Ω → a = b)
    (action : ∀ i, ∀ x ∈ M, right i (x Ω) = x (site i Ω))
    (approx : ∀ x ∈ M, ∃ (v : ℕ → H) (support : ℕ → Finset I),
      Tendsto v atTop (𝓝 (x Ω)) ∧ ∀ n i, i ∉ support n → site i (v n) = right i (v n)) :
    ∀ x ∈ M, ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧ Commute p x ∧
      (1 - p) * x * p = 0 := by
  intro x hx
  obtain ⟨v,S,lim,finite⟩ := approx x hx
  apply unused_coordinate M site localSite x S
  intro i hi
  have eq : site i (x Ω) = right i (x Ω) :=
    tendsto_nhds_unique_of_forall (((site i).continuous.tendsto _).comp lim)
      (((right i).continuous.tendsto _).comp lim) (fun n => finite n i (hi n))
  rw [action i x hx] at eq
  exact separates _ (mul_mem (localSite i).1 hx) _ (mul_mem hx (localSite i).1) eq
end Relative
