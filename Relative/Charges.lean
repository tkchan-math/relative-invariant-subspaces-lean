import Relative.Visits

/-! ## Separation for the original measurable cocycle, Lemma 2.3 -/
namespace Relative
namespace Drops
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (d : Drops μ)

def charge (n : ℕ) (x : X) (s : ℕ) :=
  ∑ i ∈ d.J s, d.C s * (d.count n i x : ℝ)
def baseline (j n : ℕ) :=
  ∑ s ∈ range j, ∑ i ∈ d.J s, d.C s * (⌊(n : ℝ)*d.α i⌋ : ℝ)
def prior (j : ℕ) := ∑ s ∈ range j, ∑ _i ∈ d.J s, d.C s
def weight (n : ℕ) (x : X) := Real.exp (-(∑' s, d.charge n x s))
def high (j n : ℕ) := Real.exp (-d.baseline j n) * Real.exp (-d.prior j)
def low (j n : ℕ) := Real.exp (-d.baseline j n) * Real.exp (-d.C j)

theorem item (n i s : ℕ) (x : X) : 0 ≤ d.C s * (d.count n i x : ℝ) := by
  apply mul_nonneg (d.costs s)
  exact_mod_cast (show 0 ≤ d.count n i x from (Int.floor_nonneg.mpr
    (add_nonneg (d.bounds i x).1 (mul_nonneg (Nat.cast_nonneg _) (d.pos i).le))))

theorem nonnegative (n : ℕ) (x : X) (s : ℕ) : 0 ≤ d.charge n x s :=
  sum_nonneg (fun i _ => d.item n i s x)

theorem truncated {j n : ℕ} {x : X} (h : x ∉ d.hits j n) :
    ∑' s, d.charge n x s = ∑ s ∈ range j, d.charge n x s := by
  apply tsum_eq_sum
  intro s hs
  have ge := le_of_not_gt (mt mem_range.mpr hs)
  apply sum_eq_zero
  intro i hi
  have a : d.count n i x ≤ 0 := le_of_not_gt fun hh => h ⟨s,ge,i,hi,hh⟩
  exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos (d.costs s) (Int.cast_nonpos.mpr a))
    (d.item n i s x)

theorem prefix_bounds (j n : ℕ) (x : X) :
    d.baseline j n ≤ ∑ s ∈ range j, d.charge n x s ∧
    ∑ s ∈ range j, d.charge n x s ≤ d.baseline j n + d.prior j := by
  have h (s : ℕ) := prefix_range (d.J s) (fun i => d.v i x) (fun i => n * d.α i)
    (fun _ => d.C s) (fun i _ => d.bounds i x) (fun _ _ => d.costs s)
  unfold baseline prior
  rw [← sum_add_distrib]
  exact ⟨sum_le_sum (fun s _ => (h s).1),sum_le_sum (fun s _ => (h s).2)⟩

theorem on_good (j n : ℕ) (x : X) (h : x ∉ d.hits j n) :
    d.high j n ≤ d.weight n x := by
  rw [weight,d.truncated h,high,← Real.exp_add,Real.exp_le_exp,← neg_add,neg_le_neg_iff]
  exact (d.prefix_bounds j n x).2

theorem on_hit {j n : ℕ} {x : X} (h : x ∈ d.hits j n)
    (finite : ∃ k, x ∉ d.hits k n) : d.weight n x ≤ d.low j n := by
  obtain ⟨k,hk⟩ := finite
  obtain ⟨s,hs,i,hi,hit⟩ := h
  have lt : s < k := lt_of_not_ge fun hsk => hk ⟨s,hsk,i,hi,hit⟩
  have pay : d.C j ≤ d.charge n x s := by
    have one : (1 : ℝ) ≤ (d.count n i x : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ d.count n i x by omega)
    exact ((d.rising hs).trans (le_mul_of_one_le_right (d.costs s) one)).trans
      (single_le_sum (f := fun r => d.C s * (d.count n r x : ℝ))
        (fun r _ => d.item n r s x) hi)
  have sub : insert s (range j) ⊆ range k :=
    insert_subset (mem_range.mpr lt) (range_mono (by omega))
  have b := sum_le_sum_of_subset_of_nonneg (f := d.charge n x) sub
    (fun t _ _ => d.nonnegative n x t)
  rw [sum_insert (show s ∉ range j by simp [hs]),add_comm] at b
  rw [weight,d.truncated hk,low,← Real.exp_add,Real.exp_le_exp,← neg_add,neg_le_neg_iff]
  exact (add_le_add (d.prefix_bounds j n x).1 pay).trans b

theorem positive_weight (n : ℕ) (x : X) : 0 < d.weight n x ∧ d.weight n x ≤ 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (tsum_nonneg (d.nonnegative n x)))⟩

def rate (s : ℕ) := d.C s * d.budget s
def offset (s : ℕ) := (d.J s).card * d.C s

theorem majorant [IsProbabilityMeasure μ] (s n : ℕ) :
    ∀ᵐ x ∂μ, d.weight n x ≤ Real.exp (d.offset s - n*d.rate s) := by
  filter_upwards [d.finite_tail n] with x hx
  obtain ⟨k,hk⟩ := hx
  have stop : x ∉ d.hits (k+s+1) n := by
    rintro ⟨t,ht,a⟩
    exact hk ⟨t,by omega,a⟩
  have h : d.charge n x s ≤ ∑ t ∈ range (k+s+1), d.charge n x t :=
    single_le_sum (f := d.charge n x) (fun i _ => d.nonnegative n x i)
      (mem_range.mpr (by omega))
  have b : n*d.rate s - d.offset s ≤ d.charge n x s :=
    block_cost (d.J s) (fun i => d.v i x) d.α (fun i _ => (d.bounds i x).1) _
      (d.costs s) n
  rw [weight,d.truncated stop,Real.exp_le_exp,← neg_sub (n * d.rate s) (d.offset s)]
  exact neg_le_neg (b.trans h)

/-- The simple bounds on the parameters in (2.7)–(2.9) of the
rotation source. The previous block size is used only eventually. -/
structure Scales (d : Drops μ) where
  K : ℕ → ℝ
  grows : Tendsto K atTop atTop
  positive : ∀ j, 0 < K j
  lower : ∀ j, 1 / K j ≤ d.budget j
  cost : ∀ j, K j ^ 2 ≤ d.C j
  prev : ℕ → ℝ
  size : ∀ᶠ j : ℕ in atTop, (j : ℝ) + 1 ≤ prev j
  earlier : ∀ᶠ j : ℕ in atTop, ∀ s < j, ((d.J s).card : ℝ) ≤ prev j ∧ d.C s ≤ prev j ^ 2
  nextCost : ∀ᶠ j : ℕ in atTop, prev j ^ 3 ≤ K j

theorem growth (a : Scales d) : Tendsto d.rate atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) a.grows
  have eq : a.K j ^ 2 * (1 / a.K j) = a.K j := by
    have h := (a.positive j).ne'
    field_simp
  exact eq.symm.le.trans (mul_le_mul (a.cost j) (a.lower j)
    (div_nonneg zero_le_one (a.positive j).le) (d.costs j))

theorem gap (a : Scales d) : Tendsto (fun j => d.C j - d.prior j) atTop atTop := by
  refine cost_gap d.C d.prior a.prev a.size ?_ ?_
  · filter_upwards [a.size,a.nextCost] with j hj hb
    have p : 0 ≤ a.prev j := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [show 6 = 3*2 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg p _) hb 2).trans (a.cost j)
  · filter_upwards [a.size,a.earlier] with j hj hb
    have p : 0 ≤ a.prev j := by linarith [Nat.cast_nonneg (α := ℝ) j]
    calc
      d.prior j ≤ ∑ _s ∈ range j, a.prev j ^ 3 := by
        apply sum_le_sum
        intro s hs
        obtain ⟨sm,sc⟩ := hb s (mem_range.mp hs)
        rw [sum_const,nsmul_eq_mul,show a.prev j^3 = a.prev j * a.prev j^2 by ring]
        exact mul_le_mul sm sc (d.costs s) p
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem separation (a : Scales d) (n : ℕ → ℕ) :
    Tendsto (fun j => d.low j (n j) / d.high j (n j)) atTop (𝓝 0) :=
  cost_ratio (fun j => Real.exp (-d.baseline j (n j))) d.C d.prior
    (fun _ => Real.exp_pos _) (d.gap a)
end
end Drops
end Relative
