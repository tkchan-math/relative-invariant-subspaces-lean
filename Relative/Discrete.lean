import Relative.Factors
import Mathlib.MeasureTheory.Measure.Real

/-! ## Discrete decomposition in Proposition 5.2
We use the expectation and relative commutant of the *same* algebra
constructed in the proof of Marrakchi's Theorem 10.17. -/
namespace Relative
open MeasureTheory
noncomputable section

variable {A X : Type*} [Ring A] [MeasurableSpace X]
/-- The abstract integers in the decomposition act on the center by
precomposition. The projection calculus is used on countable covers. -/
structure CentralAction (D Q : Set A) (μ : Measure X) where
  f : ℤ → X → X
  meas : ∀ n, Measurable (f n)
  free : ∀ n ≠ 0, ∀ᵐ x ∂μ, f n x ≠ x
  C : ℕ → Set X
  borel : ∀ i, MeasurableSet (C i)
  separates : ∀ x y, y ≠ x → ∃ i, x ∈ C i ∧ y ∉ C i
  z : Set X → A
  image : ∀ S, MeasurableSet S → z S ∈ D
  proj : ∀ S, MeasurableSet S → z S * z S = z S
  apart : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → z S * z T = 0
  central : ∀ S, MeasurableSet S → ∀ y ∈ Q, z S*y = y*z S
  cover : ∀ S : ℕ → Set X, (∀ i, MeasurableSet (S i)) → (∀ᵐ x ∂μ, ∃ i, x ∈ S i) →
    ∀ y ∈ Q, (∀ i, z (S i)*y = 0) → y = 0
  b : ℤ → A
  θ : ℤ → A → A
  action : ∀ n S, MeasurableSet S → θ n (z S) = z (f n ⁻¹' S)
  cov : ∀ n S, MeasurableSet S → z S*b n = b n*θ n (z S)
  E : A → A
  maps : ∀ x, E x ∈ Q
  left : ∀ a ∈ Q, ∀ x, E (a*x) = a*E x
  right : ∀ a ∈ Q, ∀ x, E (x*a) = E x*a
  unique : ∀ x, (∀ n ≠ 0, E (x*b n) = 0) → x ∈ Q

theorem remove_modes {D Q : Set A} {μ : Measure X} (a : CentralAction D Q μ)
    (sub : D ⊆ Q) (masa : ∀ x ∈ Q, (∀ d ∈ D, d*x = x*d) → x ∈ D) :
    ∀ x, (∀ d ∈ D, d*x = x*d) → x ∈ D := by
  let S := fun (n : ℤ) i => a.C i \ a.f n ⁻¹' a.C i
  have ms (n i) : MeasurableSet (S n i) :=
    (a.borel i).diff ((a.borel i).preimage (a.meas n))
  have full (n : ℤ) (hn : n ≠ 0) : ∀ᵐ x ∂μ, ∃ i, x ∈ S n i := by
    filter_upwards [a.free n hn] with x hx
    obtain ⟨i,hi,hy⟩ := a.separates x _ hx
    exact ⟨i,hi,hy⟩
  refine crossed_commutant D Q a.E a.b a.θ (fun n => Set.range (fun i => a.z (S n i)))
    ?_ sub ?_ ?_ ?_ ?_ ?_ ?_ a.maps a.left a.right a.unique masa
  · rintro n _ _ ⟨i,rfl⟩
    exact a.image _ (ms _ _)
  · rintro n _ _ ⟨i,rfl⟩
    exact a.proj _ (ms _ _)
  · rintro n _ _ ⟨i,rfl⟩
    rw [a.action n _ (ms n i)]
    apply a.apart _ _ (ms _ _) ((ms n i).preimage (a.meas n))
    exact Set.disjoint_left.mpr fun x hx hy => hx.2 hy.1
  · rintro n _ _ ⟨i,rfl⟩
    exact a.central _ (ms _ _)
  · intro n hn y hy h
    exact a.cover _ (ms n) (full n hn) y hy fun i => h _ ⟨i,rfl⟩
  · rintro n _ _ ⟨i,rfl⟩
    exact a.cov _ _ (ms _ _)
  · rintro n _ _ ⟨i,rfl⟩
    rw [a.action n _ (ms n i)]
    exact sub (a.image _ ((ms n i).preimage (a.meas n)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The core and the discrete decomposition share the same diagonal. -/
theorem core_to_ambient {R : Type*} [Ring R] [TopologicalSpace R]
    (D Q : Subring R)
    (closed : IsClosed (D : Set R)) (incl : D ≤ Q)
    (E : R →+ R) (normal : Continuous E)
    (maps : ∀ x, E x ∈ Q) (fix : ∀ x ∈ Q, E x = x)
    (left : ∀ a ∈ Q, ∀ x, E (a*x) = a*E x)
    (right : ∀ a ∈ Q, ∀ x, E (x*a) = E x*a)
    (center : ∀ x ∈ Q, (∀ a ∈ Q, a*x = x*a) → x ∈ D)
    (join : ∀ x ∈ Q, (∀ d ∈ D, d*x = x*d) →
      x ∈ closure (AddSubmonoid.closure
        {z | ∃ d ∈ D, ∃ y, (∀ a ∈ Q, a*y = y*a) ∧ z = d*y} : Set R))
    (B D₀ : VonNeumannAlgebra H)
    (j : B.toStarSubalgebra →+* R) (ident : ∀ x, j x ∈ D ↔ x.val ∈ D₀)
    (onto : ∀ z ∈ D, ∃ x, j x = z) {μ : Measure X}
    (a : CentralAction (j ⁻¹' (D : Set R)) (j ⁻¹' (Q : Set R)) μ) :
    ∀ x ∈ B, (∀ d ∈ D₀, Commute d x) → x ∈ D₀ := by
  have masa := core_restriction D Q closed incl E normal maps fix left right center join
  have h := remove_modes a (fun _ hd => incl hd) (by
    intro x hx hc
    apply masa (j x) hx
    intro z hz
    obtain ⟨d,rfl⟩ := onto _ hz
    rw [← map_mul, hc d hz, map_mul])
  intro x hx hc
  apply (ident ⟨x,hx⟩).mp
  apply h
  intro d hd
  exact Subtype.ext (hc d.val ((ident d).mp hd)).eq

/-- In a type I subfactor the full algebra is generated together
with its relative commutant. Irreducibility then forces equality. -/
theorem discrete_position (B P D Q₀ : VonNeumannAlgebra H)
    (fac : ScalarCenter B) (diffuse : ¬ HasMinimal B)
    (hf : Hyperfinite P) {E : (H →L[ℂ] H) → H →L[ℂ] H} (exp : Expectation B P E)
    (irr : ∀ x ∈ B, (∀ y ∈ P, Commute y x) → ∀ y ∈ B, Commute y x)
    (split : ∀ N : VonNeumannAlgebra H, N ≤ B → ScalarCenter N → HasMinimal N →
      ∀ C : VonNeumannAlgebra H, N ≤ C →
      (∀ x ∈ B, (∀ y ∈ N, Commute y x) → x ∈ C) → B ≤ C)
    (cart : CartanIn D Q₀) (inc : Q₀ ≤ P)
    (w : H →L[ℂ] H) (mem : w ∈ P) (iso : star w*w = 1) (coiso : w*star w = 1)
    (norm : ∀ x, x ∈ D ↔ w*x*star w ∈ D)
    (gen : ∀ N : VonNeumannAlgebra H, Q₀ ≤ N → w ∈ N → P ≤ N)
    (full : ∀ x ∈ B, (∀ d ∈ D, Commute d x) → x ∈ D) :
    Position B P D False := by
  have scalar (x) (hx : x ∈ B) (hc : ∀ y ∈ P, Commute y x) := fac x hx (irr x hx hc)
  have center : ScalarCenter P := fun x hx => scalar x (exp.incl hx)
  have nonI : ¬ HasMinimal P := by
    intro bad
    have le : B ≤ P := by
      refine split P exp.incl center bad P le_rfl ?_
      intro x hx hc
      obtain ⟨z,rfl⟩ := scalar _ hx hc
      exact P.toStarSubalgebra.toSubalgebra.smul_mem (one_mem P.toStarSubalgebra) z
    exact diffuse ((le_antisymm exp.incl le) ▸ bad)
  have sub : D ≤ P := cart.incl.trans inc
  refine ⟨⟨center,hf,E,exp⟩,nonI,False.elim,
    ⟨sub,cart.abelian,fun x hx => full x (exp.incl hx),?_⟩,?_⟩
  · intro N hn
    exact gen N (cart.regular N fun u hu => hn u (inc hu)) (hn _ mem iso coiso norm)
  · intro x
    exact ⟨fun h => full x h.2 (VonNeumannAlgebra.mem_commutant_iff.mp h.1),
      fun hx => ⟨VonNeumannAlgebra.mem_commutant_iff.mpr (fun d hd => cart.abelian d hd x hx),
        exp.incl (sub hx)⟩⟩

theorem zero_position {R : Type*} [Ring R] [TopologicalSpace R]
    (D Q : Subring R)
    (closed : IsClosed (D : Set R)) (incl : D ≤ Q)
    (E : R →+ R) (normal : Continuous E)
    (maps : ∀ x, E x ∈ Q) (fix : ∀ x ∈ Q, E x = x)
    (left : ∀ a ∈ Q, ∀ x, E (a*x) = a*E x)
    (right : ∀ a ∈ Q, ∀ x, E (x*a) = E x*a)
    (center : ∀ x ∈ Q, (∀ a ∈ Q, a*x = x*a) → x ∈ D)
    (join : ∀ x ∈ Q, (∀ d ∈ D, d*x = x*d) →
      x ∈ closure (AddSubmonoid.closure
        {z | ∃ d ∈ D, ∃ y, (∀ a ∈ Q, a*y = y*a) ∧ z = d*y} : Set R))
    (B D₁ : VonNeumannAlgebra H)
    (j : B.toStarSubalgebra →+* R) (ident : ∀ x, j x ∈ D ↔ x.val ∈ D₁)
    (onto : ∀ z ∈ D, ∃ x, j x = z) {μ : Measure X}
    (a : CentralAction (j ⁻¹' (D : Set R)) (j ⁻¹' (Q : Set R)) μ)
    (P Q₀ : VonNeumannAlgebra H)
    (fac : ScalarCenter B) (diffuse : ¬ HasMinimal B)
    (hf : Hyperfinite P) {E₁ : (H →L[ℂ] H) → H →L[ℂ] H} (exp : Expectation B P E₁)
    (irr : ∀ x ∈ B, (∀ y ∈ P, Commute y x) → ∀ y ∈ B, Commute y x)
    (split : ∀ N : VonNeumannAlgebra H, N ≤ B → ScalarCenter N → HasMinimal N →
      ∀ C : VonNeumannAlgebra H, N ≤ C →
      (∀ x ∈ B, (∀ y ∈ N, Commute y x) → x ∈ C) → B ≤ C)
    (cart : CartanIn D₁ Q₀) (inc : Q₀ ≤ P)
    (w : H →L[ℂ] H) (mem : w ∈ P) (iso : star w*w = 1) (coiso : w*star w = 1)
    (norm : ∀ x, x ∈ D₁ ↔ w*x*star w ∈ D₁)
    (gen : ∀ N : VonNeumannAlgebra H, Q₀ ≤ N → w ∈ N → P ≤ N) :
    ∃ D', Position B P D' False := by
  have full := core_to_ambient D Q closed incl E normal maps fix left right center join
    B D₁ j ident onto a
  exact ⟨D₁, discrete_position B P D₁ Q₀ fac diffuse hf exp irr split cart inc w mem
    iso coiso norm gen full⟩
end
end Relative
