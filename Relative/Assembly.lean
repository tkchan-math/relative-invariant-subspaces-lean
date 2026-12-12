import Relative.Localization
import Relative.Reduction
import Relative.Central
import Relative.Arithmetic

/-! ## Connecting algebraic and Hilbert-space models to the article
The finite trace lives only on M. The site calculation uses the two
columns with the same initial space in the reference corner. -/
namespace Relative
open Filter
open scoped Topology

theorem signed_site {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
    (p q u v X r : R) (hp : p+p = (u+v)*star (u+v)) (hq : q+q = (u-v)*star (u-v))
    (ref : r = u * star u + v * star v) (sa : star X = X) (plus : X*u = v) (minus : X*v = u) :
    p+p = r + (u*star v + v*star u) ∧ q+q = r - (u*star v + v*star u) ∧
    u*star v + v*star u = r*X ∧ p-q = r*X := by
  have su : star u * X = star v := by
    have h := congrArg star plus
    rwa [star_mul, sa] at h
  have sv : star v * X = star u := by
    have h := congrArg star minus
    rwa [star_mul, sa] at h
  have flip : u*star v + v*star u = r*X := by
    rw [ref, add_mul, mul_assoc u, mul_assoc v, su, sv]
  refine ⟨?_,?_,flip,(endpoint_columns p q u v hp hq).trans flip⟩
  · rw [ref, hp, star_add, add_mul, mul_add, mul_add]
    abel
  · rw [ref, hq, star_sub, sub_mul, mul_sub, mul_sub]
    abel

/-- The fixed-point condition in the minimum principle from F' ∩ B ⊆ P.
Here U i is conjugation on the GNS space by the finite-stage unitary a i. -/
theorem kernel_fixed {R K ι : Type*} [Ring R] [StarRing R] [Zero K]
    (B P : Set R) (a : ι → R) (U : ι → K → K)
    (E : R → R) (ev : R → K) (sep : ∀ x ∈ B, ∀ y ∈ B, ev x = ev y → x = y)
    (zero : ev 0 = 0) (fix : ∀ x ∈ P, E x = x)
    (unit : ∀ i, star (a i)*a i = 1)
    (closed : ∀ i, ∀ x ∈ B, a i*x*star (a i) ∈ B)
    (action : ∀ i, ∀ x ∈ B, U i (ev x) = ev (a i*x*star (a i)))
    (comm : ∀ x ∈ B, (∀ i, a i*x = x*a i) → x ∈ P) :
    ∀ z ∈ ev '' {x ∈ B | E x = 0}, (∀ i, U i z = z) → z = 0 := by
  rintro _ ⟨x,⟨hx,he⟩,rfl⟩ fixed
  have mem : x ∈ P := by
    apply comm _ hx
    intro i
    have eq := sep _ (closed i x hx) x hx ((action i x hx).symm.trans (fixed i))
    have h := congrArg (fun y => y*a i) eq
    change a i*x*star (a i)*a i = x*a i at h
    rwa [mul_assoc (a i*x), unit, mul_one] at h
  exact (congrArg ev ((fix x mem).symm.trans he)).trans zero

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Proposition 2.2 applied inside the concrete ambient von Neumann algebra.
No FiniteEstimates field is supplied and no trace on B(H) is needed. -/
theorem concrete_finite (M P : VonNeumannAlgebra H) (incl : P ≤ M)
    (T : M.toStarSubalgebra) (τ : FiniteTrace M.toStarSubalgebra)
    (polar : PolarLaw M.toStarSubalgebra)
    {E : M.toStarSubalgebra → M.toStarSubalgebra} {n : ℕ → ℕ} {A : ℕ → ℝ} {t : ℝ}
    (h : CoarsePowers τ {x | x.val ∈ P} T E n A t G) (ht : 0 < t) (ht' : t < 1)
    (w : RelativeWitness P T.val) : RelativeWitness M T.val := by
  apply of_localization (fun _ hp => incl hp) w
  intro p hm hp hi
  let q : M.toStarSubalgebra := ⟨p,hm⟩
  have proj : IsStarProjection q :=
    ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩
  have inv : (1-q)*T*q = 0 := Subtype.ext hi
  exact ((coarse_localization polar h ht ht' proj).mp inv).1

/-- A source satisfying just the trace-power estimates of Lemma 2.3,
with the obstruction for that very source, yields the ambient result. -/
theorem concrete_rotation (M P : VonNeumannAlgebra H) (incl : P ≤ M)
    (T : M.toStarSubalgebra) (τ : FiniteTrace M.toStarSubalgebra)
    (polar : PolarLaw M.toStarSubalgebra)
    {E : M.toStarSubalgebra → M.toStarSubalgebra} {n : ℕ → ℕ} {A : ℕ → ℝ}
    (h : CoarsePowers τ {x | x.val ∈ P} T E n A (1/2) G)
    (mem : T.val ∈ P) (ne : T.val ≠ 0) (norm : ‖T.val‖ ≤ 1)
    (rate offset : ℕ → ℝ) (grow : Tendsto rate atTop atTop)
    (block : ∀ j k : ℕ, ‖T.val ^ k‖ ≤ Real.exp (offset j - (k : ℝ) * rate j))
    (obstruction : TrivialLattice P T.val) :
    RelativeWitness M T.val :=
  concrete_finite M P incl T τ polar h (by norm_num) (by norm_num)
    ⟨mem,ne,norm,rotation_roots (fun k => ‖T.val ^ k‖) rate offset
      (fun _ => norm_nonneg _) grow block,obstruction⟩
end Relative
