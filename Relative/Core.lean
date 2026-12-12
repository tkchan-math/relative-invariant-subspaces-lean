import Relative.Auxiliary

/-! ## Section 5. Three steps for type III₀
The ring models the core or the discrete crossed product. A topological
ring assumption would be inappropriate for the ultraweak topology.
Only continuity of the expectation is used. -/
namespace Relative
variable {R : Type*} [Ring R]

/-- Apply a normal expectation to the commutant identity in the core.
The density hypothesis is the commutant identity written using products
of two commuting subalgebras. -/
theorem core_restriction [TopologicalSpace R] (D Q : Subring R)
    (closed : IsClosed (D : Set R)) (incl : D ≤ Q)
    (E : R →+ R) (normal : Continuous E)
    (maps : ∀ x, E x ∈ Q) (fix : ∀ x ∈ Q, E x = x)
    (left : ∀ a ∈ Q, ∀ x, E (a*x) = a*E x)
    (right : ∀ a ∈ Q, ∀ x, E (x*a) = E x*a)
    (center : ∀ x ∈ Q, (∀ a ∈ Q, a*x = x*a) → x ∈ D)
    (join : ∀ x ∈ Q, (∀ d ∈ D, d*x = x*d) →
      x ∈ closure (AddSubmonoid.closure
        {z | ∃ d ∈ D, ∃ y, (∀ a ∈ Q, a*y = y*a) ∧ z = d*y} : Set R)) :
    ∀ x ∈ Q, (∀ d ∈ D, d*x = x*d) → x ∈ D := by
  intro x hx hc
  let S := {z | ∃ d ∈ D, ∃ y, (∀ a ∈ Q, a*y = y*a) ∧ z = d*y}
  have sub : (AddSubmonoid.closure S : Set R) ⊆ E ⁻¹' (D : Set R) := by
    intro z hz
    change E z ∈ D
    change z ∈ AddSubmonoid.closure S at hz
    induction hz using AddSubmonoid.closure_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mem z hz =>
      obtain ⟨d,hd,y,hy,rfl⟩ := hz
      rw [left d (incl hd)]
      apply mul_mem hd
      apply center _ (maps y)
      intro a ha
      rw [← left a ha, hy a ha, right a ha]
  have h : E x ∈ D := closure_minimal sub (closed.preimage normal) (join x hx hc)
  rwa [fix x hx] at h

/-- Aperiodicity on a standard center gives separating central sets
disjoint from their n-th translates. This kills each intertwiner. -/
theorem disjoint_cuts (Q : Set R) (S : Set R) (θ : R → R)
    (proj : ∀ z ∈ S, z*z = z) (apart : ∀ z ∈ S, z*θ z = 0)
    (central : ∀ z ∈ S, ∀ x ∈ Q, z*x = x*z)
    (cover : ∀ y ∈ Q, (∀ z ∈ S, z*y = 0) → y = 0)
    (x : R) (hx : x ∈ Q) (inter : ∀ z ∈ S, z*x = x*θ z) : x = 0 := by
  apply cover x hx
  intro z hz
  calc
    z*x = (z*z)*x := by rw [proj z hz]
    _ = z*(x*θ z) := by rw [mul_assoc, inter z hz]
    _ = 0 := by rw [← mul_assoc, central z hz x hx, mul_assoc, apart z hz, mul_zero]

/-- The mode y n is the coefficient of the given x. b n is w^(-n).
Uniqueness here is the ordinary Fourier uniqueness theorem. -/
theorem crossed_commutant (D Q : Set R) (E : R → R) (b : ℤ → R)
    (θ : ℤ → R → R) (S : ℤ → Set R)
    (sub : ∀ n ≠ 0, S n ⊆ D) (subQ : D ⊆ Q)
    (proj : ∀ n ≠ 0, ∀ z ∈ S n, z*z = z)
    (apart : ∀ n ≠ 0, ∀ z ∈ S n, z*θ n z = 0)
    (central : ∀ n ≠ 0, ∀ z ∈ S n, ∀ x ∈ Q, z*x = x*z)
    (cover : ∀ n ≠ 0, ∀ y ∈ Q, (∀ z ∈ S n, z*y = 0) → y = 0)
    (cov : ∀ n ≠ 0, ∀ z ∈ S n, z*b n = b n*θ n z)
    (pres : ∀ n ≠ 0, ∀ z ∈ S n, θ n z ∈ Q)
    (maps : ∀ x, E x ∈ Q)
    (left : ∀ a ∈ Q, ∀ x, E (a*x) = a*E x)
    (right : ∀ a ∈ Q, ∀ x, E (x*a) = E x*a)
    (uniq : ∀ x, (∀ n ≠ 0, E (x*b n) = 0) → x ∈ Q)
    (masa : ∀ x ∈ Q, (∀ d ∈ D, d*x = x*d) → x ∈ D) :
    ∀ x, (∀ d ∈ D, d*x = x*d) → x ∈ D := by
  intro x hc
  apply masa x _ hc
  apply uniq
  intro n hn
  apply disjoint_cuts Q (S n) (θ n) (proj n hn) (apart n hn) (central n hn)
    (cover n hn) _ (maps _)
  intro z hz
  rw [← left z (subQ (sub n hn hz)), ← mul_assoc, hc z (sub n hn hz), mul_assoc,
    cov n hn z hz, ← mul_assoc, right _ (pres n hn z hz)]

/-- Normalizers belong to the modularly invariant algebra once the
diagonal has trivial relative commutant outside itself. -/
theorem modular_normalizer [StarRing R] (D P : Subring R) (incl : D ≤ P)
    (masa : ∀ y, (∀ d ∈ D, d*y = y*d) → y ∈ D)
    (σ : R →+* R) (fix : ∀ d ∈ D, σ d = d) (u : R) (hu : u ∈ P)
    (iso : star u*u = 1) (coiso : u*star u = 1)
    (normalizes : ∀ d ∈ D, u*d*star u ∈ D) : σ u ∈ P := by
  have h : star u * σ u ∈ D := by
    apply masa
    intro d hd
    have e : u*d*star u*σ u = σ u*d := by
      rw [← fix _ (normalizes d hd), ← map_mul, mul_assoc (u*d), iso, mul_one, map_mul, fix d hd]
    calc
      d * (star u * σ u) = star u * (u*d*star u*σ u) := by
        simp only [← mul_assoc, iso, one_mul]
      _ = star u * σ u * d := by rw [e, mul_assoc]
  have h' := mul_mem hu (incl h)
  rwa [← mul_assoc, coiso, one_mul] at h'
end Relative
