import Relative.Product
import Relative.Walsh
import Mathlib.Analysis.Normed.Group.Tannery

/-! ## GNS tests for Section 4 and the tensor example of Section 6 -/
namespace Relative
open Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem bounded_ultra {X : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hw : WeakLimit X A) (C : ℝ) (bound : ∀ n, ‖X n‖ ≤ C) : UltraLimit X A := by
  intro v w hv hw'
  have hc := (norm_nonneg _).trans (bound 0)
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n k => ⟪v k, X n (w k)⟫_ℂ) (g := fun k => ⟪v k, A (w k)⟫_ℂ)
    ((hv.add hw').mul_left C) (fun k => hw _ _) ?_
  refine Eventually.of_forall fun n k => ?_
  have b := ((X n).le_opNorm (w k)).trans (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _))
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  nlinarith [sq_nonneg (‖v k‖ - ‖w k‖)]

/-- A separating vector is cyclic for the commutant. Under this standard
identification a single-vector weak limit gives the ultraweak limit. -/
theorem gns_ultra (B : VonNeumannAlgebra H) (Ω : H)
    (cyclic : Dense {z | ∃ b ∈ B.commutant, b Ω = z})
    (X : ℕ → H →L[ℂ] H) (A : H →L[ℂ] H) (C : ℝ)
    (mem : ∀ n, X n ∈ B) (ha : A ∈ B) (bound : ∀ n, ‖X n‖ ≤ C)
    (vector : ∀ v, Tendsto (fun n => ⟪v, X n Ω⟫_ℂ) atTop (𝓝 ⟪v, A Ω⟫_ℂ)) :
    UltraLimit X A := by
  apply bounded_ultra _ C bound
  intro v w
  refine dense_limits (fun n z => ⟪v, X n z⟫_ℂ) (fun z => ⟪v, A z⟫_ℂ)
    (continuous_const.inner A.continuous) (‖v‖ * C) ?_ _ ?_ w (cyclic w)
  · intro n a b
    rw [← inner_sub_right, ← map_sub, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((X n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)))
      (norm_nonneg _))
  · rintro _ ⟨b,hb,rfl⟩
    have comm (x : H →L[ℂ] H) (hx : x ∈ B) : b (x Ω) = x (b Ω) :=
      congrArg (fun a : H →L[ℂ] H => a Ω) ((VonNeumannAlgebra.mem_commutant_iff.mp hb) x hx).symm
    simpa only [adjoint_inner_left, comm A ha, fun n => comm (X n) (mem n)] using vector (adjoint b v)

omit [CompleteSpace H] in
/-- On the complement the dense coefficient tests vanish. On the
subfactor the prefix core is eventually fixed. -/
theorem gns_split_limit (U : ℕ → H →L[ℂ] H) (contract : ∀ n, ‖U n‖ ≤ 1)
    (tests core : Set H)
    (vanish : ∀ v ∈ tests, ∀ w ∈ tests, Tendsto (fun n => ⟪v,U n w⟫_ℂ) atTop (𝓝 0))
    (orth : ∀ v ∈ core, ∀ w ∈ tests, ∀ n, ⟪v,U n w⟫_ℂ = 0)
    (fixes : ∀ w ∈ core, ∀ᶠ n in atTop, U n w = w)
    (total : Dense (Submodule.span ℂ (tests ∪ core) : Set H)) (P : H →L[ℂ] H)
    (zero : ∀ w ∈ tests, P w = 0) (one : ∀ w ∈ core, P w = w) :
    WeakLimit U P := by
  apply total_weak_limit U P 1 contract _ total
  intro v hv w hw
  rcases hw with h | h
  · rw [zero _ h, inner_zero_right]
    rcases hv with hv | hv
    · exact vanish v hv w h
    · simp only [orth v hv w h, tendsto_const_nhds]
  · rw [one w h]
    refine (tendsto_const_nhds (x := ⟪v,w⟫_ℂ)).congr' ?_
    filter_upwards [fixes w h] with n hn
    rw [hn]

/-- Proposition 6.1 in the GNS coordinates of a product of factors with
uncountably many tracial binary sites. The predual is represented by
its pairing with M. The proof needs just normal vector coefficients.
The supplied coordinates impose no condition on the support of x ∈ M. -/
theorem product_example {I V : Type*} [Uncountable I] [DecidableEq I] [NormedAddCommGroup V]
    (M : VonNeumannAlgebra H) (Ω : H) (pair : V → (H →L[ℂ] H) → ℂ)
    (vector : ∀ ξ : H, ∃ ω : V, ∀ x ∈ M, pair ω x = ⟪ξ,x Ω⟫_ℂ)
    (dual : ∀ x ∈ M, ‖x‖ ≤ 1 → ∀ ω η, ‖pair ω x - pair η x‖ ≤ ‖ω-η‖)
    (flip : I → H →L[ℂ] H) (unit : ∀ i, flip i ∈ M ∧ ‖flip i‖ ≤ 1)
    (gram : ∀ i j, ⟪flip i Ω,flip j Ω⟫_ℂ = if i = j then 1 else 0)
    (site right : I → H →L[ℂ] H)
    (localSite : ∀ i, site i ∈ M ∧ IsStarProjection (site i) ∧ site i ≠ 0 ∧ site i ≠ 1)
    (sep : ∀ a ∈ M, ∀ b ∈ M, a Ω = b Ω → a = b)
    (action : ∀ i, ∀ x ∈ M, right i (x Ω) = x (site i Ω))
    (core : Set H) (hd : Dense core)
    (finite : ∀ v ∈ core, ∃ S : Finset I, ∀ i ∉ S, site i v = right i v) :
    (¬ TopologicalSpace.SeparableSpace V) ∧
      ∀ x ∈ M, ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧ Commute p x ∧
        (1-p)*x*p = 0 := by
  refine ⟨?_,tensor_reducing M site right Ω localSite sep action core hd finite⟩
  choose ω coeff using fun i => vector (flip i Ω)
  apply separated_predual ω (fun i f => pair f (flip i)) _ _
    (fun i => dual _ (unit i).1 (unit i).2)
  · intro i
    rw [coeff i _ (unit i).1, gram, ite_eq_left rfl]
  · intro i j ne
    rw [coeff j _ (unit i).1, gram, ite_eq_right (Ne.symm ne)]
end Relative
