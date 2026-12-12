import Relative.Realization
import Relative.Central
import Mathlib.Data.Nat.Pairing

/-! ## The cylinder estimate for Lemma 4.3

Group the two corners (a,b) and (b,a) into one orthogonal sector
indexed by the mask {a,b}. The empty sector is the pinching. All
remaining sectors vanish. Conjugation by the endpoint sign acts
isometrically within each sector. -/
namespace Relative
open Filter Finset ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Uniform absolute continuity on projections, proved on the commutant
orbit and then extended by approximation. No traciality is used. -/
theorem small_cuts (B : VonNeumannAlgebra H) (Ω : H)
    (cyclic : Dense {z | ∃ b ∈ B.commutant, b Ω = z})
    (L : ℕ → H →L[ℂ] H) (mem : ∀ n, L n ∈ B) (contract : ∀ n, ‖L n‖ ≤ 1)
    (mass : Tendsto (fun n => ‖L n Ω‖) atTop (𝓝 0)) (v : H) :
    Tendsto (fun n => ‖L n v‖) atTop (𝓝 0) := by
  refine dense_limits (fun n z => ‖L n z‖) (fun _ => 0) continuous_const 1 ?_ _ ?_ v (cyclic v)
  · intro n a b
    rw [one_mul, Real.norm_eq_abs]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [← map_sub]
    exact ((L n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (contract n))
  · rintro _ ⟨b,hb,rfl⟩
    have eq (n : ℕ) : L n (b Ω) = b (L n Ω) :=
      congrArg (fun a : H →L[ℂ] H => a Ω) (VonNeumannAlgebra.mem_commutant_iff.mp hb (L n) (mem n))
    simp_rw [eq]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => b.le_opNorm _)
      (by simpa using mass.const_mul ‖b‖)

structure Cylinder (B : VonNeumannAlgebra H) (Ω : H) (m n : ℕ)
    (W : Type*) [DecidableEq W] [Fintype W] where
  left : W → H →L[ℂ] H
  mem : ∀ i, left i ∈ B
  contract : ∀ i, ‖left i‖ ≤ 1
  fair : ∀ i, ‖left i Ω‖ ^ 2 ≤ (1/2 : ℝ) ^ (n-m)
  cut : Finset W → H →L[ℂ] H
  parts : ∀ v, ∑ a, cut a v = v
  mass : ∀ v, ∑ a, ‖cut a v‖^2 = ‖v‖^2
  support : ∀ a, a ≠ ∅ → ∃ i j, ∀ v, cut a v = cut a (left i v) + cut a (left j v)
  z : H →L[ℂ] H
  iso : ∀ v, ‖z v‖ = ‖v‖
  sector : ∀ a v w, ⟪v,z (cut a w)⟫_ℂ = ⟪cut a v,z (cut a w)⟫_ℂ
  U : (W → Bool) → H →L[ℂ] H
  signs : ∀ s a w, U s (cut a w) = (walsh s a : ℂ) • z (cut a w)

namespace Cylinder
variable {B : VonNeumannAlgebra H} {Ω : H} {m n : ℕ}
variable {W : Type*} [DecidableEq W] [Fintype W] (F : Cylinder B Ω m n W)

def coeff (v w : H) (a : Finset W) := ⟪v,F.z (F.cut a w)⟫_ℂ

theorem expansion (v w : H) (s : W → Bool) :
    ⟪v,F.U s w⟫_ℂ = ∑ a, walsh s a • F.coeff v w a := by
  conv_lhs => rw [← F.parts w, map_sum, inner_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [F.signs]
  exact inner_smul_real_right (𝕜 := ℂ) v _ (walsh s a)

theorem piece (a : Finset W) (v : H) : ‖F.cut a v‖ ≤ ‖v‖ := by
  have h := single_le_sum (f := fun b => ‖F.cut b v‖^2) (fun _ _ => sq_nonneg _) (mem_univ a)
  rw [F.mass] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

/-- The constant term is controlled by the pinching. Every other
sector has only two left supports. -/
theorem energy (v w : H) (i : W) (hi : ∀ j, ‖F.left j v‖ ≤ ‖F.left i v‖) :
    ∑ a, ‖F.coeff v w a‖^2 ≤ (‖F.cut ∅ v‖ + 2 * ‖F.left i v‖)^2 * ‖w‖^2 := by
  let K := ‖F.cut ∅ v‖ + 2 * ‖F.left i v‖
  have bound (a : Finset W) : ‖F.cut a v‖ ≤ K := by
    by_cases h : a = ∅
    · subst a
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨j,k,hjk⟩ := F.support a h
    rw [hjk]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((F.piece _ _).trans (hi j)) ((F.piece _ _).trans (hi k))).trans
    dsimp only [K]
    rw [two_mul]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [← F.mass w, mul_sum]
  apply sum_le_sum
  intro a _
  rw [coeff,F.sector,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_inner_le_norm _ _).trans
  rw [F.iso]
  exact mul_le_mul_of_nonneg_right (bound a) (norm_nonneg _)

theorem decay (cyclic : Dense {z | ∃ b ∈ B.commutant, b Ω = z})
    {A : ℕ → Type*} [∀ r, DecidableEq (A r)] [∀ r, Fintype (A r)] [∀ r, Nonempty (A r)]
    (G : ∀ r, Cylinder B Ω m r (A r)) (v w : H)
    (pinch : Tendsto (fun r => (G r).cut ∅ v) atTop (𝓝 0)) :
    Tendsto (fun r => ∑ a, ‖(G r).coeff v w a‖^2) atTop (𝓝 0) := by
  have largest (r : ℕ) : ∃ i, ∀ j, ‖(G r).left j v‖ ≤ ‖(G r).left i v‖ := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => ‖(G r).left j v‖) univ_nonempty
    exact ⟨i,fun j => hi j (mem_univ _)⟩
  choose i hi using largest
  have sub : Tendsto (fun r : ℕ => r-m) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+m)] with r hr
    omega
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).comp sub
  have mass : Tendsto (fun r => ‖(G r).left (i r) Ω‖) atTop (𝓝 0) := by
    have sq := squeeze_zero (fun r => sq_nonneg _) (fun r => (G r).fair (i r)) h
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using sq.sqrt
  have left := small_cuts B Ω cyclic (fun r => (G r).left (i r))
    (fun r => (G r).mem _) (fun r => (G r).contract _) mass v
  exact squeeze_zero (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun r => (G r).energy v w _ (hi r))
    (by simpa using ((pinch.norm.add (left.const_mul 2)).pow 2).mul_const (‖w‖^2))
end Cylinder
end
end Relative

/-! ## Selection and operator convergence in Lemma 4.3 -/
namespace Relative
open Filter Finset
open scoped Topology InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : VonNeumannAlgebra H} {Ω : H}
variable {W : ℕ → ℕ → Type*} [∀ m n, DecidableEq (W m n)]
  [∀ m n, Fintype (W m n)] [∀ m n, Nonempty (W m n)]

/-- Pinching is provided by Lemma 4.2 for each fixed tail. The test
vectors enumerate a countable total family in the complement. -/
theorem sign_tests (cyclic : Dense {z | ∃ b ∈ B.commutant, b Ω = z})
    (F : ∀ m n, Cylinder B Ω m n (W m n)) (v : ℕ → H)
    (pinch : ∀ m i, Tendsto (fun n => (F m n).cut ∅ (v i)) atTop (𝓝 0)) :
    ∃ (j n : ℕ → ℕ) (s : ∀ k, W (j k) (n k) → Bool),
      j 0 = 0 ∧ StrictMono j ∧ (∀ k, j (k+1) = 2 * (n k + 1)) ∧
      ∀ i l, Tendsto (fun k => ⟪v i,(F (j k) (n k)).U (s k) (v l)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨j,n,s,z,inc,step,lim⟩ := disjoint_signs (G := ℂ) W (fun _ _ => univ)
    (fun m r l => (F m r).coeff (v (Nat.unpair l).1) (v (Nat.unpair l).2))
    (fun m l => Cylinder.decay cyclic (F m) _ _ (pinch m _))
  refine ⟨j,n,s,z,inc,step,fun i l => ?_⟩
  simpa only [Nat.unpair_pair,Cylinder.expansion] using lim (Nat.pair i l)

noncomputable section

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

omit [∀ (m n : ℕ), Nonempty (W m n)] in
/-- Specialize the minimum principle to the empty masks. On each tail
the auxiliary conjugations are those by the finite diagonal unitaries.
The disk is the closed image of the bounded part of ker E containing
the corresponding test vector. -/
theorem cylinder_pinching (F : ∀ m n, Cylinder B Ω m n (W m n)) (v : ℕ → H)
    {I : ℕ → Type*} (U : ∀ m, I m → H →L[ℂ] H)
    (un : ∀ m a w, ‖U m a w‖ = ‖w‖)
    (project : ∀ m a, ∀ᶠ n in atTop, ∀ w, (F m n).cut ∅ (U m a w) = (F m n).cut ∅ w)
    (disks : ∀ m i, ∃ C : Set H, IsClosed C ∧ Convex ℝ C ∧ v i ∈ C ∧
      (∀ a, Set.MapsTo (U m a) C C) ∧ (∀ w ∈ C, (∀ a, U m a w = w) → w = 0)) :
    ∀ m i, Tendsto (fun n => (F m n).cut ∅ (v i)) atTop (𝓝 0) := by
  intro m i
  obtain ⟨C,hc,cv,inside,stable,fixed⟩ := disks m i
  refine central_vanishing (fun n => ((F m n).cut ∅).restrictScalars ℝ)
    (fun a => (U m a).restrictScalars ℝ) (un m) ?_ (project m) C hc cv stable fixed _ inside
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul]
  exact (F m n).piece ∅ w

/-- The model gives the endpoint times the sign on the preceding
cylinders, in the same representation as E. For a prefix vector w
the elementary commutation identity applies to all blocks after it.
No convergence of conjugations or sign error estimate is an input. -/
theorem sign_conjugations (cyclic : Dense {z | ∃ b ∈ B.commutant, b Ω = z})
    (F : ∀ m n, Cylinder B Ω m n (W m n)) (v : ℕ → H)
    {I : ℕ → Type*} (U : ∀ m, I m → H →L[ℂ] H)
    (un : ∀ m a w, ‖U m a w‖ = ‖w‖)
    (project : ∀ m a, ∀ᶠ n in atTop, ∀ w, (F m n).cut ∅ (U m a w) = (F m n).cut ∅ w)
    (disks : ∀ m i, ∃ C : Set H, IsClosed C ∧ Convex ℝ C ∧ v i ∈ C ∧
      (∀ a, Set.MapsTo (U m a) C C) ∧ (∀ w ∈ C, (∀ a, U m a w = w) → w = 0))
    (core : Set H) (total : Dense (Submodule.span ℂ (Set.range v ∪ core) : Set H))
    (P : H →L[ℂ] H) (zero : ∀ i, P (v i) = 0) (one : ∀ w ∈ core, P w = w)
    (contract : ∀ m n s, ‖(F m n).U s‖ ≤ 1)
    (orth : ∀ w ∈ core, ∀ i m n s, ⟪w,(F m n).U s (v i)⟫_ℂ = 0)
    (prefix_fix : ∀ w ∈ core, ∃ r, ∀ m ≥ r, ∀ n s, m < 2*(n+1) → (F m n).U s w = w)
    (u : ∀ m n, (W m n → Bool) → H →L[ℂ] H)
    (mem : ∀ m n s, u m n s ∈ B) (norm : ∀ m n s, ‖u m n s‖ ≤ 1)
    (action : ∀ x ∈ B, ∀ m n s, (F m n).U s (x Ω) = (u m n s * x * u m n s) Ω)
    (E : (H →L[ℂ] H) → H →L[ℂ] H)
    (exp : ∀ x ∈ B, E x ∈ B ∧ P (x Ω) = E x Ω) :
    ∃ (j n : ℕ → ℕ) (s : ∀ k, W (j k) (n k) → Bool),
      j 0 = 0 ∧ StrictMono j ∧ (∀ k, j (k+1) = 2 * (n k + 1)) ∧
      ∀ x ∈ B, UltraLimit (fun k => u (j k) (n k) (s k) * x * u (j k) (n k) (s k)) (E x) := by
  have pinch := cylinder_pinching F v U un project disks
  obtain ⟨j,n,s,start,inc,step,lim⟩ := sign_tests cyclic F v pinch
  have h : WeakLimit (fun k => (F (j k) (n k)).U (s k)) P := by
    refine gns_split_limit _ (fun _ => contract _ _ _) (Set.range v) core ?_ ?_ ?_ total P ?_ one
    · rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩
      exact lim i l
    · rintro w hw _ ⟨i,rfl⟩ k
      exact orth w hw i _ _ _
    · intro w hw
      obtain ⟨r,hr⟩ := prefix_fix w hw
      filter_upwards [inc.tendsto_atTop.eventually (eventually_ge_atTop r)] with k hk
      exact hr (j k) hk _ _ (by rw [← step k]; exact inc (Nat.lt_succ_self _))
    · rintro _ ⟨i,rfl⟩
      exact zero i
  refine ⟨j,n,s,start,inc,step,?_⟩
  intro x hx
  refine gns_ultra B Ω cyclic _ _ ‖x‖ ?_ (exp x hx).1 ?_ ?_
  · intro k
    exact B.mul_mem (B.mul_mem (mem _ _ _) hx) (mem _ _ _)
  · intro k
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (norm _ _ _)).trans
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm _ _ _))
  · intro y
    simpa only [action x hx,(exp x hx).2] using h y (x Ω)
end
end Relative
