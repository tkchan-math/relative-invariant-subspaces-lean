import Relative.Coarse
import Relative.Comparison

/-! ## Proposition 2.2 in the tracial algebra
A subalgebra P is used only as a membership predicate. The Hilbert space
H contains the coarse complement isometrically. It may be larger. -/

namespace Relative
open Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {R : Type*} [NormedRing R] [StarRing R]

theorem unitary_cut (τ : FiniteTrace R) {p u h e : R}
    (hp : IsStarProjection p) (hu : star u*u = 1) (hu' : u*star u = 1) :
    let q := star u*p*u
    IsStarProjection q ∧ τ.N ((1-q)*h*p) = τ.N ((1-p)*(u*h)*p) ∧
    τ.tr (e*q) = τ.tr (p*(u*e*star u)) := by
  intro q
  have isq : IsStarProjection q := by
    constructor
    · change star u*p*u*(star u*p*u) = star u*p*u
      simp only [mul_assoc]
      rw [← mul_assoc u (star u), hu', one_mul, ← mul_assoc p p, hp.isIdempotentElem.eq]
    · change star (star u*p*u) = star u*p*u
      rw [star_mul, star_mul, star_star, hp.isSelfAdjoint.star_eq, mul_assoc]
  have move : u*(1-q) = (1-p)*u := by
    change u*(1-star u*p*u) = _
    rw [mul_sub, mul_one, sub_mul, one_mul, ← mul_assoc u, ← mul_assoc u, hu', one_mul]
  have iso (x : R) : τ.N (u*x) = τ.N x := by
    apply (pow_left_inj₀ (τ.nn _) (τ.nn _) two_ne_zero).mp
    rw [← τ.sqN, ← τ.sqN, star_mul, mul_assoc (star x), ← mul_assoc (star u), hu, one_mul]
  refine ⟨isq, ?_, ?_⟩
  · rw [← iso ((1-q)*h*p), ← mul_assoc u, ← mul_assoc u, move, mul_assoc (1-p) u h]
  · dsimp only [q]
    rw [mul_assoc (star u) p, ← mul_assoc e, τ.cyc (e * star u)]
    simp only [mul_assoc]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The coarse decomposition and the two weak limits in the statement.
The coordinate map is the orthogonal residual followed by a bimodule
isometry. No estimate for the defect or the commutator is a field. -/
structure CoarsePowers (τ : FiniteTrace R) (P : Set R) (T : R)
    (E : R → R) (n : ℕ → ℕ) (A : ℕ → ℝ) (t : ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  h : ℕ → R
  e : ℕ → R
  u : ℕ → R
  b : ℕ → ℝ
  proj : ∀ j, IsStarProjection (e j)
  unit : ∀ j, star (u j)*u j = 1
  unit' : ∀ j, u j*star (u j) = 1
  power : ∀ j, T ^ n j = u j * h j
  comm : ∀ j, e j * h j = h j * e j
  pos : ∀ j, 0 < A j
  large : ∀ j x, A j * τ.tr (star x * (e j*x)) ≤ τ.tr (star x * (h j*e j*x))
  small : ∀ j, ‖h j*(1-e j)‖ ≤ b j
  tail : Tendsto (fun j => b j / A j) atTop (𝓝 0)
  weak : ∀ p, Tendsto (fun j => τ.tr (p * e j)) atTop (𝓝 (t*τ.tr p))
  rotated : ∀ p, Tendsto (fun j => τ.tr (p * (u j * e j * star (u j)))) atTop (𝓝 (t*τ.tr p))
  maps : ∀ p, E p ∈ P
  off : R → H
  norm : ∀ x, ‖off x‖ = τ.N (x - E x)
  contraction : ∀ x, ‖off x‖ ≤ τ.N x
  left : ℕ → H →L[ℂ] H
  right : ℕ → H →L[ℂ] H
  bimodule : ∀ j x, off (x * e j - e j * x) = right j (off x) - left j (off x)
  coarse : CoarseTest left right t

variable {τ : FiniteTrace R} {P : Set R} {T : R} {E : R → R} {n : ℕ → ℕ}
    {A : ℕ → ℝ} {t : ℝ}

set_option maxHeartbeats 500000 in
/-- The quantitative assertion, in threshold form even when the liminf
is infinite. No compactness of the normalized defects is used. -/
theorem coarse_defect (polar : PolarLaw R) (h : CoarsePowers τ P T E n A t H)
    (ht : 0 < t) (ht' : t < 1) {p : R} (hp : IsStarProjection p)
    (r : ℝ) (hr : 0 ≤ r) (less : r < Real.sqrt (t * (1-t) / 2) * τ.N (p-E p)) :
    ∀ᶠ j in atTop, r < τ.N ((1-p) * T ^ n j * p) / A j := by
  let C := fun j => τ.N (p*h.e j - h.e j*p)^2 / 2
  let U := fun j => τ.tr (p * (h.u j*h.e j*star (h.u j))) - τ.tr (p*h.e j)
  have gap : Tendsto U atTop (𝓝 0) := by
    simpa only [sub_self] using (h.rotated p).sub (h.weak p)
  have cg := coarse_norm_limit h.coarse (h.off p)
  rw [h.norm] at cg
  refine defect_constant (C := C) (D := fun j => τ.N ((1-p)*T^n j*p) / A j)
    ht.le ht'.le cg ?_ gap h.tail ?_ ?_ r hr less
  · intro j
    have b := h.contraction (p*h.e j - h.e j*p)
    rw [h.bimodule, norm_sub_rev] at b
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) b 2) (by norm_num)
  · intro j
    exact add_nonneg (div_nonneg (τ.nn _) (h.pos j).le)
      (div_nonneg ((norm_nonneg _).trans (h.small j)) (h.pos j).le)
  · intro j
    obtain ⟨hq,eq,eq'⟩ := unitary_cut (h := h.h j) (e := h.e j) τ hp (h.unit j) (h.unit' j)
    have bound := τ.comparison polar (h.proj j) hp hq (h.comm j) (h.pos j) (h.large j) (h.small j)
    rw [eq, eq', τ.cyc (h.e j) p, ← h.power] at bound
    dsimp only [C, U]
    rw [← add_div, div_pow, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact bound

/-- Pointwise lattice equality, with membership in the smaller algebra as
the only added condition on the right. -/
theorem coarse_localization (polar : PolarLaw R) (h : CoarsePowers τ P T E n A t H)
    (ht : 0 < t) (ht' : t < 1) {p : R} (hp : IsStarProjection p) :
    (1-p)*T*p = 0 ↔ p ∈ P ∧ (1-p)*T*p = 0 := by
  refine ⟨fun inv => ⟨?_,inv⟩, fun h' => h'.2⟩
  by_contra hn
  have ne : p-E p ≠ 0 := fun he => hn ((sub_eq_zero.mp he).symm ▸ h.maps p)
  have hn' := (τ.nn (p-E p)).lt_of_ne (fun h0 => ne ((τ.zero _).mp h0.symm))
  have hc := Real.sqrt_pos.mpr (div_pos (mul_pos ht (sub_pos.mpr ht')) (by norm_num : (0:ℝ) < 2))
  obtain ⟨j,hj⟩ := (coarse_defect polar h ht ht' hp 0 le_rfl (mul_pos hc hn')).exists
  rw [invariant_pow hp.isIdempotentElem.eq inv, (τ.zero 0).mpr rfl, zero_div] at hj
  exact lt_irrefl _ hj

theorem half_defect (polar : PolarLaw R) (h : CoarsePowers τ P T E n A (1/2) H)
    {p : R} (hp : IsStarProjection p) (r : ℝ) (hr : 0 ≤ r)
    (less : r < 1/(2*Real.sqrt 2) * τ.N (p-E p)) :
    ∀ᶠ j in atTop, r < τ.N ((1-p) * T ^ n j * p) / A j := by
  apply coarse_defect polar h (by norm_num) (by norm_num) hp r hr
  have c : Real.sqrt ((1/2)*(1-1/2)/2) = 1/(2*Real.sqrt 2) := by
    apply (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).mp
    rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rwa [c]
end
end Relative
