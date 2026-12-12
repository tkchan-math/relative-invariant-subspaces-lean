import Relative.Coefficients
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! ## Lemma 4.2 by the Hilbert space minimum principle

Use the underlying real Hilbert space. For x in ker E use the vectors
yΩ with y in ker E and ‖y‖ ≤ ‖x‖. This is a norm-closed convex set.
There is no need to construct a Haar integral or choose a subnet. -/
namespace Relative
open Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The GNS image of an ultraweakly compact disk is norm closed.
No norm continuity of the orbit map in the ultraweak topology is assumed. -/
theorem closed_vector_image {X : Type*} [TopologicalSpace X] (ev : X → H)
    (coeff : ∀ v : H, Continuous (fun y => ⟪v, ev y⟫_ℝ)) (s : Set X) (hs : IsCompact s) :
    IsClosed (ev '' s) := by
  let F := fun z : H => fun v : H => ⟪v, z⟫_ℝ
  have cont : Continuous F := continuous_pi fun _ => continuous_const.inner continuous_id
  have hf : Continuous (F ∘ ev) := continuous_pi coeff
  have inj : Function.Injective F := fun a b h => ext_inner_left ℝ fun v => congrFun h v
  have he : ev '' s = F ⁻¹' ((F ∘ ev) '' s) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,eq⟩; exact ⟨y,hy,inj eq⟩
  rw [he]
  exact (hs.image hf).isClosed.preimage cont

variable [CompleteSpace H] {ι : Type*}

theorem minimum_fixed (C : Set H) (ne : C.Nonempty) (closed : IsClosed C)
    (cv : Convex ℝ C) (U : ι → H →L[ℝ] H)
    (un : ∀ i v, ‖U i v‖ = ‖v‖) (stable : ∀ i, Set.MapsTo (U i) C C) :
    ∃ v ∈ C, ∀ i, U i v = v := by
  obtain ⟨v,hv,least⟩ := exists_norm_eq_iInf_of_complete_convex ne closed.isComplete cv 0
  refine ⟨v,hv,fun i => ?_⟩
  have test := (norm_eq_iInf_iff_real_inner_le_zero cv hv).mp least _ (stable i hv)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at test
  have h : ‖v - U i v‖^2 ≤ 0 := by
    rw [norm_sub_sq_real, un]
    linarith only [test]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm h (sq_nonneg _))))).symm

/-- U indexes all the finite-stage conjugations. For x in the kernel
disk, Q n x is unchanged by a conjugation once that unitary appears.
Only this identity and contractivity of the central projections are used. -/
theorem central_vanishing (Q : ℕ → H →L[ℝ] H) (U : ι → H →L[ℝ] H)
    (un : ∀ i v, ‖U i v‖ = ‖v‖) (contract : ∀ n, ‖Q n‖ ≤ 1)
    (project : ∀ i, ∀ᶠ n in atTop, ∀ z, Q n (U i z) = Q n z)
    (C : Set H) (closed : IsClosed C) (cv : Convex ℝ C)
    (stable : ∀ i, Set.MapsTo (U i) C C)
    (fixed : ∀ z ∈ C, (∀ i, U i z = z) → z = 0)
    (x : H) (hx : x ∈ C) : Tendsto (fun n => Q n x) atTop (𝓝 0) := by
  let S := {z ∈ C | ∀ᶠ n in atTop, Q n z = Q n x}
  have sx : x ∈ S := ⟨hx, Eventually.of_forall fun _ => rfl⟩
  have sub : closure S ⊆ C := closure_minimal (fun _ hz => hz.1) closed
  have conv : Convex ℝ S := by
    intro a ha b hb r s hr hs hrs
    refine ⟨cv ha.1 hb.1 hr hs hrs, ?_⟩
    filter_upwards [ha.2, hb.2] with n hn hn'
    rw [map_add, map_smul, map_smul, hn, hn', ← add_smul, hrs, one_smul]
  have maps (i : ι) : Set.MapsTo (U i) S S := by
    intro z hz
    refine ⟨stable i hz.1, ?_⟩
    filter_upwards [project i, hz.2] with n hn eq
    exact (hn z).trans eq
  obtain ⟨y,hy,hy'⟩ := minimum_fixed (closure S) ⟨x,subset_closure sx⟩ isClosed_closure
    conv.closure U un (fun i => (maps i).closure (U i).continuous)
  have h0 : (0 : H) ∈ closure S := (fixed y (sub hy) hy') ▸ hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z,hz,small⟩ := Metric.mem_closure_iff.mp h0 ε hε
  rw [dist_zero_left] at small
  filter_upwards [hz.2] with n hn
  rw [dist_zero_right, ← hn]
  exact (((Q n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (contract n))).trans_lt small

/-- Lemma 4.2. X carries the ultraweak topology, ev is y ↦ yΩ,
D is the set of vectors xΩ for x in ker E. Each disk is the intersection
of a closed operator ball with ker E. F' ∩ B ⊆ P and separation of Ω give
the fixed point condition, independently of any assertion of convergence. -/
theorem central_projections {X : Type*} [TopologicalSpace X]
    (ev : X → H) (coeff : ∀ v : H, Continuous (fun y => ⟪v, ev y⟫_ℝ))
    (D : Set H) (Q : ℕ → H →L[ℝ] H) (U : ι → H →L[ℝ] H)
    (un : ∀ i v, ‖U i v‖ = ‖v‖) (contract : ∀ n, ‖Q n‖ ≤ 1)
    (project : ∀ i, ∀ᶠ n in atTop, ∀ z, Q n (U i z) = Q n z)
    (disks : ∀ x ∈ D, ∃ s : Set X, IsCompact s ∧ x ∈ ev '' s ∧ Convex ℝ (ev '' s) ∧
      (∀ i, Set.MapsTo (U i) (ev '' s) (ev '' s)) ∧ ev '' s ⊆ D)
    (fixed : ∀ z ∈ D, (∀ i, U i z = z) → z = 0)
    (x : H) (hx : x ∈ closure D) : Tendsto (fun n => Q n x) atTop (𝓝 0) := by
  refine dense_limits (fun n z => Q n z) (fun _ => 0) continuous_const 1 ?_ D ?_ x hx
  · intro n v w
    rw [← map_sub, one_mul]
    exact ((Q n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (contract n))
  · intro z hz
    obtain ⟨s,compact,mem,cv,stable,sub⟩ := disks z hz
    exact central_vanishing Q U un contract project _ (closed_vector_image ev coeff s compact)
      cv stable (fun y hy => fixed y (sub hy)) z mem
end Relative
