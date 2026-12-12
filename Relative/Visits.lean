import Relative.Arithmetic
import Mathlib.MeasureTheory.Measure.Real

/-! ## The stopping times of Lemma 2.3
The phase and the frequency are coordinates on the same probability space.
A positive floor counts at least one hit, by rotation_floor. -/
namespace Relative
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Coordinates of the original parameters. The jump bound is the Haar
length of a translated interval for a *single* frequency. -/
structure Drops (μ : Measure X) where
  J : ℕ → Finset ℕ
  C : ℕ → ℝ
  α : ℕ → ℝ
  v : ℕ → X → ℝ
  populated : ∀ j, (J j).Nonempty
  pos : ∀ i, 0 < α i
  bounds : ∀ i x, 0 ≤ v i x ∧ v i x < 1
  costs : ∀ s, 0 ≤ C s
  rising : Monotone C
  summable : Summable fun s => ∑ i ∈ J s, α i
  level : ∀ i (n : ℕ), MeasurableSet {x | 0 < ⌊v i x + n * α i⌋}
  jump : ∀ i (n : ℕ), μ.real {x | ⌊v i x + n * α i⌋ < ⌊v i x + (↑(n+1 : ℕ) : ℝ) * α i⌋} ≤ α i
  shift : ℕ → X → X
  divides : ∀ j s, j ≤ s → ∀ i ∈ J s, ∀ x, v i (shift j x) = v i x

namespace Drops
variable (d : Drops μ)
def count (n i : ℕ) (x : X) := ⌊d.v i x + n * d.α i⌋
def hits (j n : ℕ) : Set X := {x | ∃ s ≥ j, ∃ i ∈ d.J s, 0 < d.count n i x}
def budget (s : ℕ) := ∑ i ∈ d.J s, d.α i
def δ (j : ℕ) := ∑' r, d.budget (r+j)

theorem measurable_hits (j n : ℕ) : MeasurableSet (d.hits j n) := by
  have eq : d.hits j n = ⋃ s ≥ j, ⋃ i ∈ d.J s, {x | 0 < d.count n i x} := by
    ext x
    simp [hits]
  rw [eq]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => d.level i n

theorem periodic (j n : ℕ) (x : X) : d.shift j x ∈ d.hits j n ↔ x ∈ d.hits j n := by
  constructor <;> rintro ⟨s,hs,i,hi,h⟩ <;> refine ⟨s,hs,i,hi,?_⟩ <;>
    simpa only [count,d.divides j s hs i hi x] using h

theorem none (j : ℕ) : d.hits j 0 = ∅ := by
  ext x
  simp only [hits, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
  rintro ⟨s,hs,i,hi,h⟩
  simp only [count,Nat.cast_zero,zero_mul,add_zero,Int.floor_eq_zero_iff.mpr (d.bounds i x),
    lt_self_iff_false] at h

/-- One frequency suffices to cover the circle in finite time. -/
theorem cover (j : ℕ) : ∃ n, d.hits j n = Set.univ := by
  obtain ⟨i,hi⟩ := d.populated j
  obtain ⟨n,hn⟩ := exists_nat_ge (1 / d.α i)
  refine ⟨n,Set.eq_univ_of_forall fun x => ⟨j,le_rfl,i,hi,?_⟩⟩
  have h : (1 : ℤ) ≤ d.count n i x := by
    apply Int.le_floor.mpr
    rw [Int.cast_one]
    exact ((div_le_iff₀ (d.pos i)).mp hn).trans (le_add_of_nonneg_left (d.bounds i x).1)
  exact lt_of_lt_of_le zero_lt_one h

variable [IsProbabilityMeasure μ]

theorem step (j n : ℕ) :
    μ.real (d.hits j (n+1)) ≤ μ.real (d.hits j n) + d.δ j := by
  let A := fun i => {x | d.count n i x < d.count (n+1) i x}
  let B := fun r => ⋃ i ∈ d.J (r+j), A i
  have hB (r : ℕ) : μ.real (B r) ≤ d.budget (r+j) :=
    (measureReal_biUnion_finset_le _ A).trans (sum_le_sum fun i _ => d.jump i n)
  have sub : d.hits j (n+1) ⊆ d.hits j n ∪ ⋃ r, B r := by
    rintro x ⟨s,hs,i,hi,h⟩
    by_cases h0 : 0 < d.count n i x
    · exact Or.inl ⟨s,hs,i,hi,h0⟩
    right
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
    rw [add_comm] at hr
    exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion₂.mpr
      ⟨i,hr ▸ hi,lt_of_le_of_lt (le_of_not_gt h0) h⟩⟩
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  have sm : Summable (fun r => d.budget (r+j)) := (summable_nat_add_iff j).mpr d.summable
  have nn (r : ℕ) : 0 ≤ d.budget (r+j) := measureReal_nonneg.trans (hB r)
  have bd : μ (⋃ r, B r) ≤ ENNReal.ofReal (d.δ j) := by
    rw [δ, ENNReal.ofReal_tsum_of_nonneg nn sm]
    apply (measure_iUnion_le B).trans
    apply ENNReal.tsum_le_tsum
    intro r
    exact (ENNReal.ofReal_toReal (measure_ne_top μ (B r))).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hB r))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bd).trans
    (ENNReal.toReal_ofReal (tsum_nonneg nn)).le

theorem finite_tail (n : ℕ) : ∀ᵐ x ∂μ, ∃ j, x ∉ d.hits j n := by
  have bd (j k : ℕ) : μ.real (d.hits j k) ≤ k * d.δ j := by
    induction k with
    | zero => simp [d.none]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (d.step j k).trans (add_le_add ih le_rfl)
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  have lim : Tendsto (fun j => (n : ℝ) * d.δ j) atTop (𝓝 0) := by
    simpa only [δ,mul_zero] using (tendsto_sum_nat_add d.budget).const_mul (n : ℝ)
  apply ge_of_tendsto lim
  refine Eventually.of_forall fun j => le_trans ?_ (bd j n)
  exact measureReal_mono (fun x hx => Classical.byContradiction fun h => hx ⟨j,h⟩)

theorem stopping : ∃ n : ℕ → ℕ, (∀ j, 0 < n j) ∧
    Tendsto (fun j => μ.real (d.hits j (n j))ᶜ) atTop (𝓝 (1/2)) := by
  have hit (j : ℕ) : ∃ n, 1/2 ≤ μ.real (d.hits j n) := by
    obtain ⟨n,h⟩ := d.cover j
    exact ⟨n,by rw [h,probReal_univ]; norm_num⟩
  choose n pos _first lo hi using fun j =>
    half_crossing (fun k => μ.real (d.hits j k)) (d.δ j)
      (by rw [d.none,measureReal_empty]) (d.step j) (hit j)
  refine ⟨n,pos,half_limit _ d.δ (tendsto_sum_nat_add d.budget) ?_⟩
  intro j
  rw [measureReal_compl (d.measurable_hits _ _),probReal_univ]
  exact ⟨lo j,hi j⟩
end Drops
end
end Relative
