import Relative.Finite
import Mathlib.Tactic.FieldSimp

/-! ## Lemma 2.1
R is the algebra of the finite factor, never the enclosing B(H).
Use the real part of the trace. Positivity of h e - A e is tested
on the trace vectors x. The only polar input is the ordinary left
polar decomposition, used for every element independently of p and q. -/

namespace Relative
variable {R : Type*} [NormedRing R] [StarRing R]

structure FiniteTrace (R : Type*) [NormedRing R] [StarRing R] where
  tr : R →+ ℝ
  cyc : ∀ a b, tr (a*b) = tr (b*a)
  N : R → ℝ
  sqN : ∀ a, tr (star a * a) = N a ^ 2
  nn : ∀ a, 0 ≤ N a
  zero : ∀ a, N a = 0 ↔ a = 0
  cs : ∀ a b, tr (star a * b) ≤ N a * N b
  sub : ∀ a b, N (a-b) ≤ N a + N b
  dom : ∀ a, N a ≤ ‖a‖
  left : ∀ a b, ‖a‖ ≤ 1 → N (a*b) ≤ N b
  proj : ∀ p : R, IsStarProjection p → ‖p‖ ≤ 1

/-- A restriction of the standard polar decomposition theorem.
For y=w|y| one has y w* = |y*|. The final space of w is the
closure of the range of y. -/
def PolarLaw (R : Type*) [NormedRing R] [StarRing R] : Prop :=
  ∀ y : R, ∃ w : R, ‖star w‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ y * (star w * w) = y ∧
    star (y * star w) = y * star w ∧ ∀ e : R, IsStarProjection e → e*y = y → e*w = w

namespace FiniteTrace
variable (τ : FiniteTrace R)
theorem starN (x : R) : τ.N (star x) = τ.N x := by
  apply (pow_left_inj₀ (τ.nn _) (τ.nn _) two_ne_zero).mp
  rw [← τ.sqN, ← τ.sqN, star_star, τ.cyc]

theorem rightN (x r : R) (h : ‖star r‖ ≤ 1) : τ.N (x*r) ≤ τ.N x := by
  rw [← τ.starN (x*r), star_mul, ← τ.starN x]
  exact τ.left _ _ h

theorem overlap {p e : R} (hp : IsStarProjection p) (he : IsStarProjection e) :
    τ.tr (e*p) = τ.N (e*p)^2 := by
  rw [← τ.sqN, star_mul, hp.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq,
    ← mul_assoc, mul_assoc p e e, he.isIdempotentElem.eq,
    trace_sandwich τ.tr τ.cyc hp.isIdempotentElem.eq]

theorem lower {e h : R} {A : ℝ} (he : IsStarProjection e) (comm : e*h = h*e)
    (large : ∀ x, A * τ.tr (star x * (e*x)) ≤ τ.tr (star x * (h*e*x))) (d : R) :
    A * τ.N (e*d) ≤ τ.N (h*e*d) := by
  have eq : e * (h*e*d) = h*e*d := by
    rw [← mul_assoc, ← mul_assoc, comm, mul_assoc h e e, he.isIdempotentElem.eq]
  have ht := large d
  have a : star d * (e*d) = star (e*d) * (e*d) := by
    rw [star_mul, he.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc e,
      he.isIdempotentElem.eq]
  have b : star d * (h*e*d) = star (e*d) * (h*e*d) := by
    rw [star_mul, he.isSelfAdjoint.star_eq, mul_assoc (star d) e, eq]
  rw [a, b, τ.sqN] at ht
  rcases (τ.nn (e*d)).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact τ.nn _
  apply le_of_mul_le_mul_left _ hz
  linarith only [ht, τ.cs (e*d) (h*e*d)]

/-- The trace of the compression is a quadratic form in w* r. -/
theorem test {w r k : R} (hr : IsStarProjection r) :
    τ.tr (w * k * star w * r) = τ.tr (star (star w * r) * (k * (star w * r))) := by
  rw [star_mul, star_star, hr.isSelfAdjoint.star_eq, mul_assoc r,
    τ.cyc r]
  simp only [← mul_assoc, mul_assoc _ r r, hr.isIdempotentElem.eq]

theorem test_z {p e : R} (hp : IsStarProjection p) (he : IsStarProjection e) (v : R) :
    τ.tr (star v * (p*e*p*v)) = τ.N (e*(p*v))^2 := by
  rw [← τ.sqN, star_mul, star_mul, hp.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq]
  simp only [mul_assoc]
  rw [← mul_assoc e e, he.isIdempotentElem.eq]

theorem test_bounds {p e w r : R} (hp : IsStarProjection p) (he : IsStarProjection e)
    (hr : IsStarProjection r) :
    let z := p*e*p
    let k := z+z-z*z
    let v := star w*r
    τ.tr (w*k*star w*r) ≤ τ.N v^2 ∧
    τ.tr (w*k*star w*r) ≤ 2 * τ.N (e*(p*v))^2 := by
  intro z k v
  have hz : star z = z := by
    simp only [z, star_mul, hp.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq, mul_assoc]
  rw [τ.test hr]
  change τ.tr (star v * (k*v)) ≤ _ ∧ τ.tr (star v * (k*v)) ≤ _
  constructor
  · have id : star v * (k*v) = star v*v - star ((1-z)*v) * ((1-z)*v) := by
      rw [star_mul (1-z) v, star_sub, star_one, hz, mul_assoc (star v), ← mul_assoc (1-z)]
      have d : (1-z)*(1-z) = 1-k := by
        dsimp only [k]
        rw [sub_mul, one_mul, mul_sub, mul_one]
        abel
      rw [d, sub_mul 1 k v, one_mul, mul_sub (star v) v (k*v), sub_sub_cancel]
    rw [id, map_sub, τ.sqN, τ.sqN]
    exact sub_le_self _ (sq_nonneg _)
  · have id : star v * (k*v) =
        star v * (z*v) + star v * (z*v) - star (z*v) * (z*v) := by
      dsimp only [k]
      rw [sub_mul, add_mul, mul_sub, mul_add, star_mul z v, hz, mul_assoc (star v) z,
        mul_assoc z z v]
    rw [id, map_sub, map_add, τ.sqN, τ.test_z hp he v, two_mul]
    exact sub_le_self _ (sq_nonneg _)

set_option maxHeartbeats 700000 in
/-- Lemma 2.1. No support inequality or trace comparison is supplied as a premise. -/
theorem comparison (polar : PolarLaw R) {e p q h : R} {A b : ℝ}
    (he : IsStarProjection e) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (comm : e*h = h*e) (hA : 0 < A)
    (large : ∀ x, A * τ.tr (star x * (e*x)) ≤ τ.tr (star x * (h*e*x)))
    (small : ‖h*(1-e)‖ ≤ b) :
    τ.N (p*e-e*p)^2 / 2 ≤ τ.tr (e*q) - τ.tr (e*p) +
      2 / A^2 * (τ.N ((1-q)*h*p) + b)^2 := by
  let y := h*e*p
  let z := p*e*p
  let k := z+z-z*z
  obtain ⟨w,hw,hw',sy,sw,range_w⟩ := polar y
  have ew := range_w e he (by
    dsimp only [y]
    rw [← mul_assoc, ← mul_assoc, comm, mul_assoc h e e, he.isIdempotentElem.eq])
  have support : k * (star w*w) = k := by
    let r := 1 - star w*w
    have yr : y*r = 0 := by dsimp only [r]; rw [mul_sub, mul_one, sy, sub_self]
    have hl := τ.lower he comm large (p*r)
    rw [← mul_assoc (h*e), yr, (τ.zero 0).mpr rfl] at hl
    have hzero := (τ.zero _).mp (le_antisymm (nonpos_of_mul_nonpos_right hl hA) (τ.nn _))
    have zr : z*r = 0 := by
      change p*e*p*r = 0
      rw [mul_assoc, mul_assoc, hzero, mul_zero]
    have zs : z*(star w*w) = z := by
      change z*(1-star w*w) = 0 at zr
      rw [mul_sub, mul_one] at zr
      exact (sub_eq_zero.mp zr).symm
    dsimp only [k]
    rw [sub_mul, add_mul, mul_assoc z z, zs]
  have upper : τ.tr (w*k*star w*q) ≤ τ.tr (e*q) := by
    have we : star w * e = star w := by
      have t := congrArg star ew
      rwa [star_mul, he.isSelfAdjoint.star_eq] at t
    have aux := τ.left (star w) (e*q) hw
    rw [← mul_assoc, we] at aux
    rw [τ.overlap hq he]
    exact (τ.test_bounds (w := w) hp he hq).1.trans (pow_le_pow_left₀ (τ.nn _) aux 2)
  have loss : τ.tr ((1-q)*(w*k*star w)) ≤ 2 / A^2 * (τ.N ((1-q)*h*p)+b)^2 := by
    let r := 1-q
    have hr : IsStarProjection r := hq.one_sub
    have residual : τ.N (r*y) ≤ τ.N (r*h*p)+b := by
      have eq : r*y = r*h*p - r*(h*(1-e)*p) := by
        dsimp only [y]
        rw [mul_sub, mul_one, sub_mul h (h*e) p, mul_sub r, ← mul_assoc r h p,
          sub_sub_cancel]
      rw [eq]
      refine (τ.sub _ _).trans (add_le_add le_rfl ?_)
      exact (τ.left _ _ (τ.proj _ hr)).trans ((τ.rightN _ _ (by
        rw [hp.isSelfAdjoint.star_eq]; exact τ.proj _ hp)).trans ((τ.dom _).trans small))
    have hl := τ.lower he comm large (p*(star w*r))
    rw [← mul_assoc (h*e), ← mul_assoc (h*e*p)] at hl
    have flip : τ.N (y * star w * r) = τ.N (r*y*star w) := by
      rw [← τ.starN (y * star w * r), star_mul, hr.isSelfAdjoint.star_eq, sw, mul_assoc r y]
    change A * _ ≤ τ.N (y * star w * r) at hl
    rw [flip] at hl
    have est := hl.trans ((τ.rightN (r*y) (star w) (by rwa [star_star])).trans residual)
    rw [τ.cyc]
    refine (τ.test_bounds (w := w) hp he hr).2.trans ?_
    have sq := pow_le_pow_left₀ (mul_nonneg hA.le (τ.nn _)) est 2
    rw [mul_pow] at sq
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hA 2)]
    linarith only [sq]
  rw [← τ.sqN, star_sub, star_mul, star_mul, hp.isSelfAdjoint.star_eq,
    he.isSelfAdjoint.star_eq]
  exact trace_comparison τ.tr τ.cyc hp.isIdempotentElem.eq he.isIdempotentElem.eq
    k rfl support upper _ loss
end FiniteTrace
end Relative
