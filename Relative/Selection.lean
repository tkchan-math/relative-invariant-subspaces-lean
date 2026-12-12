import Relative.Diagonal
import Relative.Structure
import Relative.Localization

/-! ## Successive matrix diagonals in Lemma 5.1 and moving projections in Remark 2.4 -/
namespace Relative
open Filter Finset
open scoped Topology InnerProductSpace
noncomputable section

/-- The weak limit tested on fixed projections does not give the same
conclusion for the moving choice pⱼ = eⱼ. -/
theorem moving_tests {R : Type*} [NormedRing R] [StarRing R]
    (τ : FiniteTrace R) (e : ℕ → R) (proj : ∀ j, IsStarProjection (e j))
    (mass : Tendsto (fun j => τ.tr (e j)) atTop (𝓝 (1/2))) :
    Tendsto (fun j => τ.tr (e j * e j) - (1/2)*τ.tr (e j)) atTop (𝓝 (1/4)) ∧
      ¬ Tendsto (fun j => τ.tr (e j * e j) - (1/2)*τ.tr (e j)) atTop (𝓝 0) := by
  have h : Tendsto (fun j => τ.tr (e j * e j) - (1/2)*τ.tr (e j)) atTop (𝓝 (1/4)) := by
    simp_rw [fun j => (proj j).isIdempotentElem.eq]
    convert mass.sub (mass.const_mul (1/2)) using 2
    norm_num
  exact ⟨h,fun g => (by norm_num : (1/4:ℝ) ≠ 0) (tendsto_nhds_unique h g)⟩

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance selectionRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The full-block projection Q and the candidate diagonal projections q
are in the same matrix bimodule. At a fixed starting site, the scalar
part vanishes by Lemma 4.2. The remaining diagonal spaces are
orthogonal, as for a complete set of mutually unbiased bases. -/
structure DiagonalFamily (H ι : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  s : ℕ → ℕ → Finset ι
  Q : ℕ → ℕ → H →L[ℂ] H
  q : ℕ → ℕ → ι → H →L[ℂ] H
  size : ∀ m, Tendsto (fun n => ((s m n).card : ℝ)) atTop atTop
  central : ∀ m n x, ⟪x,Q m n x⟫_ℝ = ‖Q m n x‖^2
  proj : ∀ m n, ∀ i ∈ s m n, ∀ x, ⟪x,q m n i x⟫_ℝ = ‖q m n i x‖^2
  cross : ∀ m n, ∀ i ∈ s m n, ∀ x, ⟪q m n i x,Q m n x⟫_ℝ = ‖Q m n x‖^2
  pair : ∀ m n, ∀ i ∈ s m n, ∀ j ∈ s m n, i ≠ j → ∀ x,
    ⟪q m n i x,q m n j x⟫_ℝ = ‖Q m n x‖^2
  contract : ∀ m n, ∀ i ∈ s m n, ‖q m n i‖ ≤ 1

omit [CompleteSpace H] in
theorem disjoint_diagonals (F : DiagonalFamily H ι) (v : ℕ → H)
    (vanish : ∀ m l, Tendsto (fun n => F.Q m n (v l)) atTop (𝓝 0)) :
    ∃ (j : ℕ → ℕ) (a : ℕ → ι), j 0 = 0 ∧ StrictMono j ∧
      (∀ k, a k ∈ F.s (j k) (j (k+1))) ∧
      ∀ x ∈ closure (Set.range v),
        Tendsto (fun k => F.q (j k) (j (k+1)) (a k) x) atTop (𝓝 0) := by
  let δ := fun k : ℕ => (1/2 : ℝ)^k
  have step (k m : ℕ) : ∃ n > m, ∃ i ∈ F.s m n,
      (∑ l ∈ range (k+1), ‖F.q m n i (v l)‖^2) < δ k ^ 2 :=
    choose_diagonal (F.s m) v (fun n => (F.Q m n).restrictScalars ℝ)
      (fun n i => (F.q m n i).restrictScalars ℝ) (F.size m) (vanish m)
      (F.central m) (F.proj m) (F.cross m) (F.pair m) m k _ (by dsimp [δ]; positivity)
  choose N gt ex using step
  choose i mem cost using ex
  let j : ℕ → ℕ := Nat.rec 0 (fun l m => N l m)
  let q := fun k => F.q (j k) (j (k+1)) (i k (j k))
  refine ⟨j,fun k => i k (j k),rfl,strictMono_nat_of_lt_succ (fun k => gt k _),
    fun k => mem k _,?_⟩
  have bound (k : ℕ) : ‖q k‖ ≤ 1 := F.contract _ _ _ (mem k (j k))
  intro x hx
  refine dense_limits (fun k w => q k w) (fun _ => 0) continuous_const 1 ?_ (Set.range v) ?_ x hx
  · intro k y z
    rw [← map_sub,one_mul]
    exact ((q k).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (bound k))
  · rintro _ ⟨l,rfl⟩
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
    filter_upwards [eventually_ge_atTop l] with k hk
    have h : ‖q k (v l)‖^2 < δ k ^ 2 :=
      lt_of_le_of_lt (single_le_sum (f := fun t => ‖q k (v t)‖^2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hk))) (cost k (j k))
    exact le_of_sq_le_sq h.le (by positivity)

/-- Uniformly for the product of the chosen diagonals, central vectors
for every block projection give no additional commutant in B. The
Cartan property in P is obtained by a change of basis at each block. -/
theorem relative_diagonal (F : DiagonalFamily H ι) (v : ℕ → H)
    (vanish : ∀ m l, Tendsto (fun n => F.Q m n (v l)) atTop (𝓝 0))
    (P B : VonNeumannAlgebra H) (inc : P ≤ B) (Ω : H)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) (maps : ∀ x ∈ B, E x ∈ P)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x Ω = y Ω → x = y)
    (dense : ∀ x ∈ B, x Ω - E x Ω ∈ closure (Set.range v)) :
    ∃ (j : ℕ → ℕ) (a : ℕ → ι), j 0 = 0 ∧ StrictMono j ∧
      (∀ k, a k ∈ F.s (j k) (j (k+1))) ∧
      ∀ D : Set (H →L[ℂ] H),
      (∀ x ∈ P, (∀ d ∈ D, Commute d x) → x ∈ D) →
      (∀ x ∈ B, (∀ d ∈ D, Commute d x) → ∀ k,
        F.q (j k) (j (k+1)) (a k) (x Ω - E x Ω) = x Ω - E x Ω) →
      ∀ x ∈ B, (∀ d ∈ D, Commute d x) → x ∈ D := by
  obtain ⟨j,a,z,inc',mem,h⟩ := disjoint_diagonals F v vanish
  refine ⟨j,a,z,inc',mem,fun D masa fixed => ?_⟩
  exact diagonal_maximal D P B inc Ω E (fun k => F.q (j k) (j (k+1)) (a k))
    maps sep masa (fun x hx => h _ (dense x hx)) fixed

/-- In the finite factor P, a normal trace-preserving expectation onto
a von Neumann subalgebra exists. These are the other Cartan conditions. -/
structure CartanIn (D P : VonNeumannAlgebra H) : Prop where
  incl : D ≤ P
  abelian : ∀ x ∈ D, ∀ y ∈ D, Commute x y
  maximal : ∀ x ∈ P, (∀ d ∈ D, Commute d x) → x ∈ D
  regular : ∀ N : VonNeumannAlgebra H, (∀ u ∈ P, star u * u = 1 → u * star u = 1 →
    (∀ x, x ∈ D ↔ u*x*star u ∈ D) → u ∈ N) → P ≤ N

/-- The input about products is entirely internal to P and applies to
*every* selection of finite diagonals on successive blocks. The output
concerns maximal abelianness in the larger algebra B. -/
theorem cartan_selection (F : DiagonalFamily H ι) (v : ℕ → H)
    (vanish : ∀ m l, Tendsto (fun n => F.Q m n (v l)) atTop (𝓝 0))
    (P B : VonNeumannAlgebra H) (Ω : H)
    (E : (H →L[ℂ] H) → H →L[ℂ] H) (expect : FaithfulBimodule B P E)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x Ω = y Ω → x = y)
    (dense : ∀ x ∈ B, x Ω - E x Ω ∈ closure (Set.range v))
    (C : ℕ → ℕ → ι → Set (H →L[ℂ] H))
    (central : ∀ m n, ∀ i ∈ F.s m n, ∀ x ∈ B,
      (∀ d ∈ C m n i, Commute d x) → F.q m n i (x Ω) = x Ω)
    (products : ∀ (j : ℕ → ℕ) (a : ℕ → ι), j 0 = 0 → StrictMono j →
      (∀ k, a k ∈ F.s (j k) (j (k+1))) →
      ∃ D : VonNeumannAlgebra H, CartanIn D P ∧ ∀ k, C (j k) (j (k+1)) (a k) ⊆ D) :
    ∃ D : VonNeumannAlgebra H, CartanIn D P ∧ (∀ x, x ∈ D.commutant ∧ x ∈ B ↔ x ∈ D) := by
  obtain ⟨j,a,z,inc,mem,applyD⟩ := relative_diagonal F v vanish P B expect.incl Ω E
    expect.maps sep dense
  obtain ⟨D,cart,inside⟩ := products j a z inc mem
  have full : ∀ x ∈ B, (∀ d ∈ D, Commute d x) → x ∈ D := by
    apply applyD D cart.maximal
    intro x hx comm k
    have ce (d) (hd : d ∈ C (j k) (j (k+1)) (a k)) : Commute d (E x) := by
      have h := cart.incl (inside k hd)
      change d*E x = E x*d
      rw [← expect.left d h x hx, (comm d (inside k hd)).eq, expect.right d h x hx]
    rw [map_sub,central _ _ _ (mem k) x hx (fun d h => comm d (inside k h)),
      central _ _ _ (mem k) _ (expect.incl (expect.maps x hx)) ce]
  refine ⟨D,cart,fun x => ⟨?_,?_⟩⟩
  · intro hx
    exact full x hx.2 (VonNeumannAlgebra.mem_commutant_iff.mp hx.1)
  · intro hx
    exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr (fun d hd => cart.abelian d hd x hx),
      expect.incl (cart.incl hx)⟩
end
end Relative
