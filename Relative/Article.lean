import Relative.RotationLemma
import Relative.Binary
import Relative.Discrete

/-! ## Theorems 1.1 and 3.1, by cases on reference models
The classification and representation results are external, specified
in REFERENCES.md. The three inputs in BaseData correspond respectively
to II∞, IIIλ (0 < λ ≤ 1), and III₀. -/
namespace Relative
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In the first case take any Cartan algebra of a coarse copy of R.
The MASA conclusion in Popa applies to every such diagonal. -/
inductive BaseData (B : VonNeumannAlgebra H) : Prop → Prop where
  | coarse (P D : VonNeumannAlgebra H) (f : ExpectedFactor B P)
    (typ : TypeIIone P) (cart : CartanIn D P) (diag : ∃ E, Expectation B D E)
    (masa : ∀ C : VonNeumannAlgebra H, CartanIn C P →
      ∀ x, x ∈ C.commutant ∧ x ∈ B ↔ x ∈ C) : BaseData B True
  | irreducible {ι : Type} (F : DiagonalFamily H ι) (v : ℕ → H)
    (P : VonNeumannAlgebra H) (Ω : H)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) (expect : Expectation B P E)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x Ω = y Ω → x = y)
    (dense : ∀ x ∈ B, x Ω - E x Ω ∈ closure (Set.range v))
    (C : ℕ → ℕ → ι → Set (H →L[ℂ] H))
    (central : ∀ m n, ∀ i ∈ F.s m n, ∀ x ∈ B,
      (∀ d ∈ C m n i, Commute d x) → F.q m n i (x Ω) = x Ω)
    (products : ∀ (j : ℕ → ℕ) (a : ℕ → ι), j 0 = 0 → StrictMono j →
      (∀ k, a k ∈ F.s (j k) (j (k+1))) →
      ∃ D : VonNeumannAlgebra H, CartanIn D P ∧ ∀ k, C (j k) (j (k+1)) (a k) ⊆ D)
    {I : ℕ → Type} (U : ∀ m, I m → H →L[ℂ] H)
    (un : ∀ m a w, ‖U m a w‖ = ‖w‖)
    (project : ∀ m a, ∀ᶠ n in atTop, ∀ w, F.Q m n (U m a w) = F.Q m n w)
    (contract : ∀ m n w, ‖F.Q m n w‖ ≤ ‖w‖)
    (disks : ∀ m i, ∃ C : Set H, IsClosed C ∧ Convex ℝ C ∧ v i ∈ C ∧
      (∀ a, Set.MapsTo (U m a) C C) ∧ (∀ w ∈ C, (∀ a, U m a w = w) → w = 0))
    (fac : ScalarCenter P) (hf : Hyperfinite P) (typ : TypeIIone P)
    (diag : ∀ D, CartanIn D P → ∃ E, Expectation B D E) : BaseData B True
  | discrete {R : Type} [Ring R] [TopologicalSpace R]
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
    (D₁ : VonNeumannAlgebra H)
    (j : B.toStarSubalgebra →+* R) (ident : ∀ x, j x ∈ D ↔ x.val ∈ D₁)
    (onto : ∀ z ∈ D, ∃ x, j x = z) {X : Type} [MeasurableSpace X] {μ : Measure X}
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
    (gen : ∀ N : VonNeumannAlgebra H, Q₀ ≤ N → w ∈ N → P ≤ N)
    (diag : ∃ E, Expectation B D₁ E) : BaseData B False

theorem base_position {B : VonNeumannAlgebra H} {semi : Prop} (h : BaseData B semi) :
    ∃ P D, Position B P D semi ∧ ∃ E, Expectation B D E := by
  cases h with
  | coarse P D f typ cart diag masa =>
    exact ⟨P,D,⟨f,typ.1,fun _ => typ,cart,masa _ cart⟩,diag⟩
  | irreducible F v P Ω E expect sep dense C central products U un project contract disks
      fac hf typ diag =>
    obtain ⟨D,pos⟩ := finite_position F v P B Ω E expect sep dense C central products U un project
      contract disks fac hf typ
    exact ⟨P,D,pos,diag _ pos.2.2.2.1⟩
  | discrete D Q closed incl E normal maps fix left right center join D₁ j ident onto a P Q₀
      fac diffuse hf exp irr split cart inc w mem iso coiso norm gen diag =>
    have full := core_to_ambient D Q closed incl E normal maps fix left right center join
      B D₁ j ident onto a
    exact ⟨P,D₁,discrete_position B P D₁ Q₀ fac diffuse hf exp irr split cart inc w mem
      iso coiso norm gen full,diag⟩

variable {G R : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedRing R] [StarRing R] [NormOneClass R] [NormedAlgebra ℂ R]

/-- The binary coordinates are taken in the standard representation of
B. The tensor type rule is invoked only after finding the base factor. -/
theorem proper_case (M : VonNeumannAlgebra H) (a : R)
    (B : VonNeumannAlgebra G) (semi : Prop) (data : BaseData B semi)
    (models : ∀ P D, Position B P D semi → (∃ f, Expectation B D f) →
      ∃ e, Expectation B P e ∧ Binary M B a e (TypeIIone P)) :
    ProperConclusion M a semi := by
  obtain ⟨P,D,pos,diag⟩ := base_position data
  obtain ⟨e,_,coordinates⟩ := models P D pos diag
  obtain ⟨ι,inj,maps,w,N,gen,fac,typ⟩ := binary_application coordinates
  exact ⟨ι,inj,maps,w,N,gen,fac,fun h => typ (pos.2.2.1 h)⟩

/-- The two routes use the same concrete ambient algebra throughout.
The finite source obstruction is in D. The proper source result in
Amplification is in the measured algebra, before the tensor embedding. -/
inductive ReferenceData (M : VonNeumannAlgebra H) : Prop where
  | finite {G X Y : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {d : Drops μ} {c : CircleTests d Y}
    (D : VonNeumannAlgebra H) (incl : D ≤ M)
    (x : M.toStarSubalgebra) (tr : FiniteTrace M.toStarSubalgebra)
    (polar : PolarLaw M.toStarSubalgebra)
    {ex : M.toStarSubalgebra → M.toStarSubalgebra}
    (src : RotationModel tr x c) (l : TensorLegs src {y | y.val ∈ D} ex G)
    (a : d.Scales) (mem : x.val ∈ D) (obs : TrivialLattice D x.val)
    (f : ExpectedFactor M D) : ReferenceData M
  | proper {G R : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedRing R] [StarRing R] [NormOneClass R] [NormedAlgebra ℂ R]
    (a : R) (B : VonNeumannAlgebra G) (semi : Prop) (data : BaseData B semi)
    (models : ∀ P D, Position B P D semi → (∃ f, Expectation B D f) →
      ∃ e, Expectation B P e ∧ Binary M B a e (TypeIIone P)) : ReferenceData M

theorem article_main (M : VonNeumannAlgebra H) (h : ReferenceData M) : MainConclusion M := by
  cases h with
  | finite D incl x tr polar src l a mem obs f =>
    exact ⟨D,f,x.val,mem,(finite_case M D incl x tr polar src l a mem obs).1⟩
  | proper a B semi data models =>
    exact (proper_case M a B semi data models).main
end
end Relative
