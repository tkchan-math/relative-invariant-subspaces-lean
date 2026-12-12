import Relative.Charges
import Relative.Fourier
import Relative.Assembly

/-! ## The finite application, including the first free component
All the cut laws below hold on arbitrary measurable sets. In particular,
none mention the selected subsequence, the two bounds, or a weak limit. -/
namespace Relative
open MeasureTheory Filter
open scoped Topology InnerProductSpace
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] {d : Drops μ} {c : CircleTests d Y}
    {R : Type*} [NormedRing R] [StarRing R]

structure RotationModel (τ : FiniteTrace R) (T : R) (c : CircleTests d Y) where
  cut : Set X → R
  U : R
  h : ℕ → R
  unit : ∀ n : ℕ, star (U^n)*U^n = 1
  unit' : ∀ n : ℕ, U^n*star (U^n) = 1
  power : ∀ n : ℕ, T^n = U^n*h n
  proj : ∀ S, MeasurableSet S → IsStarProjection (cut S)
  comm : ∀ n S, MeasurableSet S → cut S*h n = h n*cut S
  cov : ∀ n S, MeasurableSet S → U^n * cut S * star (U^n) = cut (c.back n ⁻¹' S)
  faithful : T = 0 → ∀ᵐ x ∂μ, d.weight 1 x = 0
  dom : ∀ n a, (∀ᵐ x ∂μ, d.weight n x ≤ a) → ‖T^n‖ ≤ a
  order : ∀ n S a, MeasurableSet S → (∀ᵐ x ∂μ, x ∈ S → a ≤ d.weight n x) →
    ∀ x : R, a*τ.tr (star x*(cut S*x)) ≤ τ.tr (star x*(h n*cut S*x))
  restrict : ∀ n S b, MeasurableSet S → 0 ≤ b →
    (∀ᵐ x ∂μ, x ∉ S → d.weight n x ≤ b) → ‖h n*(1-cut S)‖ ≤ b
  normal : ∀ p, ∃ y : Y, (c.integral y).re = τ.tr p ∧
    ∀ S, MeasurableSet S → (c.test S y).re = τ.tr (p*cut S)

variable {τ : FiniteTrace R} {T : R} (m : RotationModel τ T c)

theorem RotationModel.trace_half {S : ℕ → Set X}
    (ms : ∀ j, MeasurableSet (S j)) (lim : c.Half S) (p : R) :
    Tendsto (fun j => τ.tr (p*m.cut (S j))) atTop (𝓝 ((1/2)*τ.tr p)) := by
  obtain ⟨y,hy,eq⟩ := m.normal p
  have h := (Complex.continuous_re.tendsto _).comp (lim y)
  change Tendsto (fun j => (c.test (S j) y).re) _ (𝓝 (((1/2 : ℂ)*c.integral y).re)) at h
  simp_rw [fun j => eq _ (ms j),Complex.mul_re,hy] at h
  norm_num [Complex.div_re,Complex.div_im] at h
  exact h

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
structure TensorLegs (m : RotationModel τ T c) (P : Set R) (E : R → R)
    (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  maps : ∀ p, E p ∈ P
  off : R → G
  norm : ∀ x, ‖off x‖ = τ.N (x - E x)
  contraction : ∀ x, ‖off x‖ ≤ τ.N x
  L : Set X → G →L[ℂ] G
  Rgt : Set X → G →L[ℂ] G
  bimodule : ∀ S, MeasurableSet S → ∀ x,
    off (x*m.cut S - m.cut S*x) = Rgt S (off x) - L S (off x)
  lc : ∀ S, MeasurableSet S → ‖L S‖ ≤ 1
  rc : ∀ S, MeasurableSet S → ‖Rgt S‖ ≤ 1
  lp : ∀ S, MeasurableSet S → IsStarProjection (L S)
  rp : ∀ S, MeasurableSet S → IsStarProjection (Rgt S)
  elementary : ∃ A : Set G, Dense (Submodule.span ℂ A : Set G) ∧
    ∀ v ∈ A, ∀ w ∈ A, ∃ a b : Y, ⟪v,w⟫_ℂ = c.integral a*c.integral b ∧
      ∀ S, MeasurableSet S →
        ⟪v,L S w⟫_ℂ = c.test S a*c.integral b ∧
        ⟪v,Rgt S w⟫_ℂ = c.integral a*c.test S b ∧
        ⟪v,L S (Rgt S w)⟫_ℂ = c.test S a*c.test S b

variable {P : Set R} {E : R → R}
theorem tensor_half (l : TensorLegs m P E G) {S : ℕ → Set X}
    (ms : ∀ j, MeasurableSet (S j)) (lim : c.Half S) :
    CoarseTest (fun j => l.L (S j)) (fun j => l.Rgt (S j)) (1/2) := by
  obtain ⟨A,dense,elem⟩ := l.elementary
  refine ⟨fun j => l.lc _ (ms j),fun j => l.rc _ (ms j),fun j => l.lp _ (ms j),
    fun j => l.rp _ (ms j),A,dense,?_⟩
  intro v hv w hw
  obtain ⟨a,b,e,h⟩ := elem v hv w hw
  refine ⟨c.integral a,c.integral b,fun j => c.test (S j) a,fun j => c.test (S j) b,
    e,fun j => (h _ (ms j)).1,fun j => (h _ (ms j)).2.1,fun j => (h _ (ms j)).2.2,?_,?_⟩
  · simpa using lim a
  · simpa using lim b

variable [IsProbabilityMeasure μ]

theorem selected_powers (l : TensorLegs m P E G) (a : d.Scales) :
    ∃ n : ℕ → ℕ, (∀ j, 0 < n j) ∧ Nonempty
      (CoarsePowers τ P T E n (fun j => d.high j (n j)) (1/2) G) := by
  obtain ⟨n,pos,lim,rot⟩ := c.both
  let S := fun j => (d.hits j (n j))ᶜ
  have ms (j) : MeasurableSet (S j) := (d.measurable_hits j (n j)).compl
  refine ⟨n,pos,⟨{
    h := fun j => m.h (n j)
    e := fun j => m.cut (S j)
    u := fun j => m.U^(n j)
    b := fun j => d.low j (n j)
    proj := fun j => m.proj _ (ms j)
    unit := fun j => m.unit _
    unit' := fun j => m.unit' _
    power := fun j => m.power _
    comm := fun j => m.comm _ _ (ms j)
    pos := fun _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)
    large := fun j => m.order _ _ _ (ms j) (Eventually.of_forall (d.on_good j (n j)))
    small := ?_
    tail := d.separation a n
    weak := m.trace_half ms lim
    rotated := ?_
    maps := l.maps
    off := l.off
    norm := l.norm
    contraction := l.contraction
    left := fun j => l.L (S j)
    right := fun j => l.Rgt (S j)
    bimodule := fun j => l.bimodule _ (ms j)
    coarse := tensor_half m l ms lim }⟩⟩
  · intro j
    refine m.restrict _ _ _ (ms j) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
    filter_upwards [d.finite_tail (n j)] with x hx
    exact fun bad => d.on_hit (not_not.mp bad) hx
  · intro p
    simp_rw [fun j => m.cov (n j) _ (ms j)]
    exact m.trace_half (fun j => (ms j).preimage (c.meas (n j))) rot p

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finite_case (M D : VonNeumannAlgebra H) (incl : D ≤ M)
    (x : M.toStarSubalgebra) (tr : FiniteTrace M.toStarSubalgebra)
    (polar : PolarLaw M.toStarSubalgebra)
    {ex : M.toStarSubalgebra → M.toStarSubalgebra}
    (src : RotationModel tr x c) (l : TensorLegs src {y | y.val ∈ D} ex G)
    (a : d.Scales) (mem : x.val ∈ D) (obs : TrivialLattice D x.val) :
    RelativeWitness M x.val ∧
      ∃ n : ℕ → ℕ, (∀ j, 0 < n j ∧ 0 < d.high j (n j)) ∧
        ∀ p : M.toStarSubalgebra, IsStarProjection p → ∀ r : ℝ, 0 ≤ r →
          r < 1/(2*Real.sqrt 2) * tr.N (p-ex p) →
          ∀ᶠ j in atTop, r < tr.N ((1-p) * x ^ n j * p) / d.high j (n j) := by
  obtain ⟨n,pos,⟨pow⟩⟩ := selected_powers src l a
  refine ⟨concrete_rotation M D incl x tr polar pow mem ?_ ?_ d.rate d.offset (d.growth a)
    ?_ obs,n,fun j => ⟨pos j,pow.pos j⟩,fun _ hp => half_defect polar pow hp⟩
  · intro hx
    obtain ⟨z,hz⟩ := (src.faithful (Subtype.ext hx)).exists
    exact (d.positive_weight 1 z).1.ne' hz
  · change ‖x‖ ≤ 1
    simpa only [pow_one] using src.dom 1 1 (Eventually.of_forall fun z =>
      (d.positive_weight 1 z).2)
  · intro s k
    have e : (x ^ k).val = x.val ^ k := map_pow M.toStarSubalgebra.subtype x k
    rw [← e]
    exact src.dom k _ (d.majorant s k)
end
end Relative
