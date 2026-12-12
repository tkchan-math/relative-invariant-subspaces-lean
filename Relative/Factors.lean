import Relative.Selection
import Relative.Core
import Relative.Assembly

/-! ## Subfactor properties used by the two applications
Use concrete operators throughout. Normality is stated on sequences
of bounded operators, sufficient on the separable preduals in the paper. -/
namespace Relative
open Filter
open scoped Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ScalarCenter (P : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ P, (∀ y ∈ P, Commute y x) → ∃ z : ℂ, x = z • (1 : H →L[ℂ] H)

def Hyperfinite (P : VonNeumannAlgebra H) : Prop :=
  ∃ F : ℕ → VonNeumannAlgebra H, Monotone F ∧
    (∀ n, Module.Finite ℂ (F n).toStarSubalgebra ∧ F n ≤ P) ∧
    ∀ N : VonNeumannAlgebra H, (∀ n, F n ≤ N) → P ≤ N

structure Expectation (B P : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) : Prop extends FaithfulBimodule B P E where
  fix : ∀ x ∈ P, E x = x
  add : ∀ x ∈ B, ∀ y ∈ B, E (x+y) = E x + E y
  linear : ∀ z : ℂ, ∀ x ∈ B, E (z • x) = z • E x
  contract : ∀ x ∈ B, ‖E x‖ ≤ ‖x‖
  normal : ∀ x ∈ B, ∀ X : ℕ → H →L[ℂ] H, (∀ n, X n ∈ B) →
    UltraLimit X x → UltraLimit (fun n => E (X n)) (E x)

def ExpectedFactor (B P : VonNeumannAlgebra H) : Prop :=
  ScalarCenter P ∧ Hyperfinite P ∧ ∃ E, Expectation B P E

def HasMinimal (P : VonNeumannAlgebra H) : Prop :=
  ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧
    ∀ x ∈ P, ∃ z : ℂ, p*x*p = z • p

def FiniteIn (P : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  ∀ v ∈ P, star v*v = p → p*v = v → v*star v = p

def TypeIIone (P : VonNeumannAlgebra H) : Prop :=
  ¬ HasMinimal P ∧ FiniteIn P 1

def TypeIIinf (P : VonNeumannAlgebra H) : Prop :=
  ¬ HasMinimal P ∧ ¬ FiniteIn P 1 ∧
    ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧ FiniteIn P p

def Position (B P D : VonNeumannAlgebra H) (finite : Prop) : Prop :=
  ExpectedFactor B P ∧ ¬ HasMinimal P ∧ (finite → TypeIIone P) ∧
    CartanIn D P ∧ (∀ x, x ∈ D.commutant ∧ x ∈ B ↔ x ∈ D)

def MainConclusion (M : VonNeumannAlgebra H) : Prop :=
  ∃ P : VonNeumannAlgebra H, ExpectedFactor M P ∧ ∃ T ∈ P, RelativeWitness M T

local instance factorsRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- In the irreducible finite cases the matrix coordinates come
from the same factor for every block. No limiting diagonal is given. -/
theorem finite_position {ι : Type*} (F : DiagonalFamily H ι) (v : ℕ → H)
    (P B : VonNeumannAlgebra H) (Ω : H)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) (expect : Expectation B P E)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x Ω = y Ω → x = y)
    (dense : ∀ x ∈ B, x Ω - E x Ω ∈ closure (Set.range v))
    (C : ℕ → ℕ → ι → Set (H →L[ℂ] H))
    (central : ∀ m n, ∀ i ∈ F.s m n, ∀ x ∈ B,
      (∀ d ∈ C m n i, Commute d x) → F.q m n i (x Ω) = x Ω)
    (products : ∀ (j : ℕ → ℕ) (a : ℕ → ι), j 0 = 0 → StrictMono j →
      (∀ k, a k ∈ F.s (j k) (j (k+1))) →
      ∃ D : VonNeumannAlgebra H, CartanIn D P ∧ ∀ k, C (j k) (j (k+1)) (a k) ⊆ D)
    {I : ℕ → Type*} (U : ∀ m, I m → H →L[ℂ] H)
    (un : ∀ m a w, ‖U m a w‖ = ‖w‖)
    (project : ∀ m a, ∀ᶠ n in atTop, ∀ w, F.Q m n (U m a w) = F.Q m n w)
    (contract : ∀ m n w, ‖F.Q m n w‖ ≤ ‖w‖)
    (disks : ∀ m i, ∃ C : Set H, IsClosed C ∧ Convex ℝ C ∧ v i ∈ C ∧
      (∀ a, Set.MapsTo (U m a) C C) ∧ (∀ w ∈ C, (∀ a, U m a w = w) → w = 0))
    (fac : ScalarCenter P) (hf : Hyperfinite P) (typ : TypeIIone P) :
    ∃ D, Position B P D True := by
  have vanish (m i) : Tendsto (fun n => F.Q m n (v i)) atTop (𝓝 0) := by
    obtain ⟨C,hc,cv,inside,stable,fixed⟩ := disks m i
    refine central_vanishing (fun n => (F.Q m n).restrictScalars ℝ)
      (fun a => (U m a).restrictScalars ℝ) (un m) ?_ (project m) C hc cv stable fixed _ inside
    intro n
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact contract m n w
  obtain ⟨D,cart,full⟩ := cartan_selection F v vanish P B Ω E expect.toFaithfulBimodule
    sep dense C central products
  exact ⟨D,⟨fac,hf,E,expect⟩,typ.1,fun _ => typ,cart,full⟩
end
end Relative
