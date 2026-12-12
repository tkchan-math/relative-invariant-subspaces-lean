import Relative.Structure
import Relative.Coefficients

/-! ## Countable support and nonseparability, Proposition 6.1
A predual separation argument directly uses the functionals obtained
by pairing with the single-site flips. -/
namespace Relative
open Filter
open scoped Topology
variable {I : Type*} [Uncountable I]

theorem separated_predual {V : Type*} [NormedAddCommGroup V]
    (ω : I → V) (test : I → V → ℂ)
    (unit : ∀ i, test i (ω i) = 1)
    (off : ∀ i j, i ≠ j → test i (ω j) = 0)
    (bound : ∀ i a b, ‖test i a - test i b‖ ≤ ‖a-b‖) :
    ¬ TopologicalSpace.SeparableSpace V := by
  intro sep
  have dense := TopologicalSpace.exists_countable_dense V
  obtain ⟨S,ct,hd⟩ := dense
  have approx (i : I) : ∃ x : S, dist (ω i) x.val < 1/2 := by
    obtain ⟨x,hx,h⟩ := Metric.mem_closure_iff.mp (hd (ω i)) (1/2) (by norm_num)
    exact ⟨⟨x,hx⟩,h⟩
  choose f hf using approx
  have inj : Function.Injective f := by
    intro i j eq
    by_contra h
    have b := bound i (ω i) (ω j)
    rw [unit,off i j h,sub_zero,norm_one,← dist_eq_norm] at b
    have a := hf i
    rw [eq] at a
    have c := dist_triangle (ω i) (f j).val (ω j)
    rw [dist_comm (f j).val (ω j)] at c
    linarith only [a,b,c,hf j]
  let : Countable S := ct.to_subtype
  have cnt : Countable I := Function.Injective.countable inj
  exact not_countable cnt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Derive the countable support sequence from a dense algebraic tensor
core. No norm density of this core in the von Neumann algebra is required. -/
theorem tensor_reducing (M : VonNeumannAlgebra H)
    (site right : I → H →L[ℂ] H) (Ω : H)
    (localSite : ∀ i, site i ∈ M ∧ IsStarProjection (site i) ∧ site i ≠ 0 ∧ site i ≠ 1)
    (separates : ∀ a ∈ M, ∀ b ∈ M, a Ω = b Ω → a = b)
    (action : ∀ i, ∀ x ∈ M, right i (x Ω) = x (site i Ω))
    (core : Set H) (hd : Dense core)
    (finite : ∀ v ∈ core, ∃ S : Finset I, ∀ i ∉ S, site i v = right i v) :
    ∀ x ∈ M, ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧ Commute p x ∧
      (1-p)*x*p = 0 := by
  apply gns_reducing M site right Ω localSite separates action
  intro x _
  obtain ⟨v,hv,lim⟩ := mem_closure_iff_seq_limit.mp (hd (x Ω))
  choose S hS using fun n => finite (v n) (hv n)
  exact ⟨v,S,lim,hS⟩

/-- Factoriality from finite-stage scalar central images. The separating
condition is precisely the faithful product state in its GNS space. -/
theorem scalar_center (M : VonNeumannAlgebra H) (Ω : H)
    (separates : ∀ a ∈ M, ∀ b ∈ M, a Ω = b Ω → a = b)
    (finite : ∀ x ∈ M, (∀ y ∈ M, Commute x y) →
      ∀ ε : ℝ, 0 < ε → ∃ c : ℂ, dist (x Ω) (c • Ω) < ε) :
    ∀ x ∈ M, (∀ y ∈ M, Commute x y) → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) := by
  intro x hx cent
  let D := Submodule.span ℂ ({Ω} : Set H)
  have mem : x Ω ∈ closure (D : Set H) := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨c,hc⟩ := finite x hx cent ε he
    exact ⟨_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,hc⟩
  have closed : IsClosed (D : Set H) := by
    dsimp only [D]
    exact Submodule.closed_of_finiteDimensional _
  rw [closed.closure_eq] at mem
  change x Ω ∈ Submodule.span ℂ ({Ω} : Set H) at mem
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp mem
  refine ⟨c,separates x hx _ ?_ eq.symm⟩
  exact M.toStarSubalgebra.toSubalgebra.smul_mem (one_mem _) c

/-- A directed collection of finite-dimensional factors need not have a
countable cofinal subsystem. For one central element, it suffices to
approximate its GNS vector within an arbitrary tolerance. The maps Q
are the orthogonal projections associated to finite subproducts. -/
theorem scalar_from_corners {J : Type*} (M : VonNeumannAlgebra H) (Ω : H)
    (separates : ∀ a ∈ M, ∀ b ∈ M, a Ω = b Ω → a = b)
    (F : J → Set (H →L[ℂ] H)) (incl : ∀ j, F j ⊆ M)
    (Q : J → H →L[ℂ] H) (contract : ∀ j, ‖Q j‖ ≤ 1)
    (dense : Dense {v | ∃ j, Q j v = v})
    (exp : J → (H →L[ℂ] H) → H →L[ℂ] H)
    (image : ∀ j, ∀ x ∈ M, exp j x ∈ F j)
    (gns : ∀ j, ∀ x ∈ M, Q j (x Ω) = exp j x Ω)
    (left : ∀ j, ∀ a ∈ F j, ∀ x ∈ M, exp j (a*x) = a*exp j x)
    (right : ∀ j, ∀ a ∈ F j, ∀ x ∈ M, exp j (x*a) = exp j x*a)
    (center : ∀ j, ∀ a ∈ F j, (∀ b ∈ F j, Commute a b) →
      ∃ c : ℂ, a = c • (1 : H →L[ℂ] H)) :
    ∀ x ∈ M, (∀ y ∈ M, Commute x y) → ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) := by
  apply scalar_center M Ω separates
  intro x hx hcen ε he
  obtain ⟨v,⟨j,hv⟩,near⟩ := Metric.mem_closure_iff.mp (dense (x Ω)) (ε/2) (half_pos he)
  have comm (b : H →L[ℂ] H) (hb : b ∈ F j) : Commute (exp j x) b := by
    change exp j x*b = b*exp j x
    rw [← right j b hb x hx, (hcen b (incl j hb)).eq, left j b hb x hx]
  obtain ⟨c,hc⟩ := center j _ (image j x hx) comm
  have h : Q j (x Ω) = c • Ω := by rw [gns j x hx,hc]; rfl
  have rem : dist v (Q j (x Ω)) ≤ dist (x Ω) v := by
    calc
      _ = dist (Q j v) (Q j (x Ω)) := by rw [hv]
      _ ≤ dist (x Ω) v := by
        rw [dist_comm (x Ω), dist_eq_norm, dist_eq_norm, ← map_sub]
        exact ((Q j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (contract j))
  refine ⟨c,?_⟩
  rw [← h]
  linarith only [rem,near,dist_triangle (x Ω) v (Q j (x Ω))]
end Relative
