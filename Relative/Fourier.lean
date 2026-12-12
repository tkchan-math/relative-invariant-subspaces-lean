import Relative.Visits

/-! ## Fourier tests in Lemma 2.3
Use a single copy of the L¹ predual for both projections. -/
namespace Relative
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {d : Drops μ}

/-- Integration against a measurable cut of the circle. The translation
identity applies to every measurable set, before any stopping time. -/
structure CircleTests (d : Drops μ) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  χ : ℤ → Y
  dense : Dense (Submodule.span ℂ (Set.range χ) : Set Y)
  integral : Y →L[ℂ] ℂ
  const : integral (χ 0) = 1
  mean : ∀ k ≠ 0, integral (χ k) = 0
  test : Set X → Y →ₗ[ℂ] ℂ
  norm : ∀ S, MeasurableSet S → ∀ y, ‖test S y‖ ≤ ‖y‖
  mass : ∀ S, MeasurableSet S → test S (χ 0) = (μ.real S : ℂ)
  phase : ℕ → ℤ → ℂ
  q : ℕ → ℕ
  increasing : StrictMono q
  root : ∀ j k, phase j k = 1 → q j ∣ k.natAbs
  translate : ∀ j S, MeasurableSet S → ∀ k,
    phase j k * test S (χ k) = test (d.shift j ⁻¹' S) (χ k)
  back : ℕ → X → X
  meas : ∀ n, Measurable (back n)
  haar : ∀ n S, MeasurableSet S → μ.real (back n ⁻¹' S) = μ.real S
  commute : ∀ n j x, back n (d.shift j x) = d.shift j (back n x)

namespace CircleTests
variable (c : CircleTests d Y)

def Half (S : ℕ → Set X) : Prop := ∀ y,
  Tendsto (fun j => c.test (S j) y) atTop (𝓝 ((1/2 : ℂ) * c.integral y))

theorem half_of_period (S : ℕ → Set X) (meas : ∀ j, MeasurableSet (S j))
    (inv : ∀ j x, d.shift j x ∈ S j ↔ x ∈ S j)
    (mass : Tendsto (fun j => μ.real (S j)) atTop (𝓝 (1/2))) : c.Half S := by
  let g := (1/2 : ℂ) • c.integral
  have eq (y : Y) : g y = (1/2 : ℂ) * c.integral y := rfl
  intro y
  rw [← eq]
  refine periodic_limit (fun j => c.test (S j)) g c.χ c.dense
    (fun j => c.norm _ (meas j)) ?_ ?_ c.phase ?_ ?_ y
  · simp_rw [fun j => c.mass _ (meas j), eq, c.const, mul_one]
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      (Complex.continuous_ofReal.tendsto _).comp mass
  · intro k hk
    rw [eq,c.mean k hk,mul_zero]
  · intro j k
    rw [c.translate _ _ (meas j),show d.shift j ⁻¹' S j = S j by ext x; exact inv j x]
  · intro k hk
    filter_upwards [c.increasing.tendsto_atTop.eventually (eventually_gt_atTop k.natAbs)]
      with j hj
    exact fun bad => (not_le_of_gt hj)
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (c.root j k bad))

theorem both [IsProbabilityMeasure μ] :
    ∃ n : ℕ → ℕ, (∀ j, 0 < n j) ∧ c.Half (fun j => (d.hits j (n j))ᶜ) ∧
      c.Half (fun j => c.back (n j) ⁻¹' (d.hits j (n j))ᶜ) := by
  obtain ⟨n,pos,lim⟩ := d.stopping
  have meas (j) := (d.measurable_hits j (n j)).compl
  refine ⟨n,pos,c.half_of_period _ meas (fun j x => not_congr (d.periodic j (n j) x)) lim,
    c.half_of_period _ (fun j => (meas j).preimage (c.meas _)) ?_ ?_⟩
  · intro j x
    simp only [Set.mem_preimage,c.commute,Set.mem_compl_iff,d.periodic]
  · exact lim.congr' (Eventually.of_forall fun j => (c.haar _ _ (meas j)).symm)
end CircleTests
end
end Relative
