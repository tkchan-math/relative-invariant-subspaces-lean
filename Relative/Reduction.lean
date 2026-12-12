import Relative.Split
import Relative.Coefficients

/-! ## Proposition 3.4
The infinite amplification is described by a total family of column maps.
Expectation and matrix entries are the usual spatial tensor product data.
Convergence for amplified operators is proved, not part of the data. -/

namespace Relative
open Filter Polynomial ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
variable {G H I : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : VonNeumannAlgebra H} {B : VonNeumannAlgebra G}

structure Slices (I : Type*) (M : VonNeumannAlgebra H) (B : VonNeumannAlgebra G)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) (e : (G →L[ℂ] G) → G →L[ℂ] G)
    (U : ℕ → H →L[ℂ] H) (u : ℕ → G →L[ℂ] G) where
  col : I → G →L[ℂ] H
  total : Dense (Submodule.span ℂ {z | ∃ i v, col i v = z} : Set H)
  entry : I → I → (H →L[ℂ] H) → G →L[ℂ] G
  eval : ∀ i j (x : H →L[ℂ] H) v w, ⟪col i v, x (col j w)⟫_ℂ = ⟪v, entry i j x w⟫_ℂ
  maps : ∀ i j, ∀ x ∈ M, entry i j x ∈ B
  exp : ∀ i j, ∀ x ∈ M, entry i j (E x) = e (entry i j x)
  mult : ∀ i j, ∀ x ∈ M, ∀ k, entry i j (U k * x * star (U k)) =
    u k * entry i j x * star (u k)

variable {E : (H →L[ℂ] H) → H →L[ℂ] H} {e : (G →L[ℂ] G) → G →L[ℂ] G}
    {U : ℕ → H →L[ℂ] H} {u : ℕ → G →L[ℂ] G}

theorem lift_conjugations (m : Slices I M B E e U u) (unit : ∀ n, ‖U n‖ ≤ 1)
    (base : ∀ x ∈ B, WeakLimit (fun k => u k * x * star (u k)) (e x)) :
    ∀ x ∈ M, WeakLimit (fun k => U k * x * star (U k)) (E x) := by
  intro x hx
  apply matrix_lift m.col m.total _ _ ‖x‖ _ m.entry m.eval
  · intro i j
    simp only [m.exp i j x hx, m.mult i j x hx]
    exact base _ (m.maps i j x hx)
  · intro k
    have hn : ‖star (U k)‖ = ‖U k‖ := adjoint.norm_map _
    refine (norm_mul_le _ _).trans ?_
    rw [hn]
    exact (mul_le_of_le_one_right (norm_nonneg _) (unit k)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit k)))

omit [CompleteSpace H] in
theorem reference_cutoff (r : ℕ → H →L[ℂ] H) (hr : ∀ n, ‖r n‖ ≤ 1)
    (D : Set H) (hd : Dense D) (fixes : ∀ v ∈ D, ∀ᶠ n in atTop, r n v = v) :
    ∀ v, Tendsto (fun n => r n v) atTop (𝓝 v) := by
  intro v
  refine dense_limits (fun n x => r n x) id continuous_id 1 ?_ D ?_ v (hd v)
  · intro n x y
    rw [← map_sub, one_mul]
    exact ((r n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hr n))
  · intro x hx
    exact (tendsto_const_nhds (x := x)).congr' ((fixes x hx).mono fun _ he => he.symm)

/-- The source is the measured representation of Chan §3. The subalgebra
pullback expresses normality only in the form needed to transfer generation.
No extension of the isomorphism to B(H) is required. -/
structure NormalCopy {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : VonNeumannAlgebra K) (P : VonNeumannAlgebra H)
    (φ : (K →L[ℂ] K) → H →L[ℂ] H) : Prop where
  onto : ∀ x ∈ P, ∃ y ∈ A, φ y = x
  inject : ∀ x ∈ A, ∀ y ∈ A, φ x = φ y → x = y
  maps : ∀ x ∈ A, φ x ∈ P
  zero : φ 0 = 0
  one : φ 1 = 1
  mul : ∀ x ∈ A, ∀ y ∈ A, φ (x*y) = φ x * φ y
  sub : ∀ x ∈ A, ∀ y ∈ A, φ (x-y) = φ x - φ y
  adj : ∀ x ∈ A, φ (star x) = star (φ x)
  norm : ∀ x ∈ A, ‖φ x‖ = ‖x‖
  pull : ∀ N : VonNeumannAlgebra H, ∃ D : VonNeumannAlgebra K, ∀ x ∈ A, x ∈ D ↔ φ x ∈ N

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : VonNeumannAlgebra K} {φ : (K →L[ℂ] K) → H →L[ℂ] H} {T : K →L[ℂ] K}

theorem copy_base (c : NormalCopy A P φ) (w : RelativeWitness A T)
    (gen : ∀ N : VonNeumannAlgebra K, T ∈ N → A ≤ N) :
    RelativeWitness P (φ T) ∧ (∀ N : VonNeumannAlgebra H, φ T ∈ N ↔ P ≤ N) := by
  obtain ⟨ht,nz,b,lim,lat⟩ := w
  have powers (n : ℕ) : φ (T^n) = (φ T)^n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, c.one]
    | succ n ih => rw [pow_succ, pow_succ, c.mul _ (pow_mem ht n) _ ht, ih]
  refine ⟨⟨c.maps T ht, fun bad => nz (c.inject _ ht _ (zero_mem _) (bad.trans c.zero.symm)),
    (c.norm T ht).le.trans b, ?_, ?_⟩, ?_⟩
  · exact lim.congr' (Eventually.of_forall (fun n => by dsimp only; rw [← powers, c.norm _ (pow_mem ht n)]))
  · intro p hp proj inv
    obtain ⟨q,hq,rfl⟩ := c.onto p hp
    have hq' : IsStarProjection q := by
      constructor
      · exact c.inject _ (mul_mem hq hq) q hq
          ((c.mul q hq q hq).trans proj.isIdempotentElem.eq)
      · exact c.inject _ (star_mem hq) q hq ((c.adj q hq).trans proj.isSelfAdjoint.star_eq)
    have hi : (1-q)*T*q = 0 := by
      have hm := sub_mem (one_mem A) hq
      apply c.inject _ (mul_mem (mul_mem hm ht) hq) _ (zero_mem _)
      rw [c.mul _ (mul_mem hm ht) _ hq, c.mul _ hm _ ht, c.sub _ (one_mem A) _ hq,
        c.one, inv, c.zero]
    rcases lat q hq hq' hi with h | h
    · exact Or.inl ((congrArg φ h).trans c.zero)
    · exact Or.inr ((congrArg φ h).trans c.one)
  · intro N
    refine ⟨fun hn x hx => ?_, fun le => le (c.maps T ht)⟩
    obtain ⟨D,hd⟩ := c.pull N
    obtain ⟨y,hy,rfl⟩ := c.onto x hx
    exact (hd y hy).mp (gen D ((hd T ht).mpr hn) hy)

set_option maxHeartbeats 600000 in
/-- Both conclusions of Proposition 3.4. The matrix maps, the tower and
the source witness need only be supplied once. U k denotes u k ⊗ 1,
where u k is the selected flip at site j k. -/
theorem reduce_to_flips {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℂ R]
    {a : R} {t first last : ℕ → R} {L τ : ℕ → ℝ} (tower : SplitTower a t first last L τ)
    (c : NormalCopy A P φ) (w : RelativeWitness A T)
    (gen : ∀ N : VonNeumannAlgebra K, T ∈ N → A ≤ N)
    (exp : FaithfulBimodule M P E) (m : Slices I M B E e U u)
    (unit : ∀ k, ‖U k‖ ≤ 1)
    (base : ∀ x ∈ B, WeakLimit (fun k => u k * x * star (u k)) (e x))
    (π : R →ₐ[ℂ] (H →L[ℂ] H)) (contract : ∀ x, ‖π x‖ ≤ ‖x‖) (rep : π a = φ T)
    (j : ℕ → ℕ) (inc : StrictMono j) (r D F : ℕ → H →L[ℂ] H)
    (hr : ∀ n, ‖r n‖ ≤ 1) (sa : ∀ n, adjoint (r n) = r n)
    (ref : Set H) (hd : Dense ref) (fixes : ∀ v ∈ ref, ∀ᶠ n in atTop, r n v = v)
    (plus : ∀ n, π (first n) + π (first n) = D n + F n)
    (minus : ∀ n, π (last n) + π (last n) = D n - F n)
    (flip : ∀ k, F (j k) = r (j k) * U k) :
    RelativeWitness M (φ T) ∧ (∀ N : VonNeumannAlgebra H, φ T ∈ N ↔ P ≤ N) := by
  obtain ⟨smaller,generated⟩ := copy_base c w gen
  obtain ⟨f,hf⟩ := represented_split (B := H →L[ℂ] H) tower
  refine ⟨amplified_transfer smaller E exp U (fun k => r (j k)) unit
    (fun k => hr _) ?_ (fun p hp _ => lift_conjugations m unit base p hp)
    (fun k => f (j k)) ?_, generated⟩
  · intro v
    simpa only [Function.comp_def, sa] using (reference_cutoff r hr ref hd fixes v).comp inc.tendsto_atTop
  · simpa only [Function.comp_def, rep, flip] using
      (hf π contract D F plus minus).comp inc.tendsto_atTop
end
end Relative
