import Relative.Auxiliary

/-! ## Random signs in Lemma 4.3
Each unordered off-diagonal pair has character ε_a ε_b. The constant
diagonal is the empty mask. Sums use counting measure throughout. -/
namespace Relative
open scoped InnerProductSpace
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def bit (s : ι → Bool) (i : ι) : ℝ := if s i then -1 else 1
def toggle (i : ι) (s : ι → Bool) (j : ι) := if j = i then !(s j) else s j
def walsh (s : ι → Bool) (a : Finset ι) := ∏ i ∈ a, bit s i

theorem toggle_twice (i : ι) : Function.Involutive (toggle i) := by
  intro s
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem walsh_toggle (s : ι → Bool) (a : Finset ι) (i : ι) :
    walsh (toggle i s) a = if i ∈ a then -walsh s a else walsh s a := by
  have fixed (b : Finset ι) (hb : i ∉ b) : walsh (toggle i s) b = walsh s b := by
    apply prod_congr rfl
    intro j hj
    have h : j ≠ i := fun eq => hb (eq ▸ hj)
    simp [bit,toggle,h]
  split
  next hi =>
    have flip : bit (toggle i s) i = -bit s i := by
      cases h : s i <;> simp [bit, toggle, h]
    have eq (t : ι → Bool) : walsh t a = bit t i * walsh t (a.erase i) :=
      (mul_prod_erase _ _ hi).symm
    rw [eq, flip, fixed _ (notMem_erase _ _), neg_mul, ← eq]
  next hi => exact fixed a hi

omit [DecidableEq ι] in
theorem walsh_square (s : ι → Bool) (a : Finset ι) : walsh s a * walsh s a = 1 := by
  unfold walsh
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  cases h : s i <;> simp [bit,h]

variable [Fintype ι]

theorem walsh_cancel {a b : Finset ι} (ne : a ≠ b) :
    ∑ s : ι → Bool, walsh s a * walsh s b = 0 := by
  have dif : ∃ i, ¬ (i ∈ a ↔ i ∈ b) := by
    by_contra! h
    exact ne (Finset.ext h)
  obtain ⟨i,hi⟩ := dif
  let f (s : ι → Bool) := walsh s a * walsh s b
  have h : (∑ s, -f s) = ∑ s, f s := by
    apply Fintype.sum_bijective (toggle i) (toggle_twice i).bijective
    intro s
    dsimp only [f]
    rw [walsh_toggle, walsh_toggle]
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp_all
  rw [sum_neg_distrib] at h
  change ∑ s, f s = 0
  linarith only [h]

/-- Exact second moment, including the cross terms between the mean and
all off-diagonal pairs. Works with complex coefficients viewed over ℝ. -/
theorem sign_moment {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (masks : Finset (Finset ι)) (c : Finset ι → G) :
    (∑ s : ι → Bool, ‖∑ a ∈ masks, walsh s a • c a‖ ^ 2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ a ∈ masks, ‖c a‖^2 := by
  have calc_one (s : ι → Bool) :
      ‖∑ a ∈ masks, walsh s a • c a‖ ^ 2 =
      ∑ a ∈ masks, ∑ b ∈ masks, walsh s a * walsh s b * ⟪c a,c b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply sum_congr rfl
    intro a _
    rw [inner_sum]
    apply sum_congr rfl
    intro b _
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp_rw [calc_one]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm, sum_eq_single_of_mem a ha]
  · simp only [walsh_square, one_mul, real_inner_self_eq_norm_sq, sum_const,
      card_univ, nsmul_eq_mul]
  · intro b _ hb
    rw [← sum_mul, walsh_cancel (Ne.symm hb), zero_mul]

theorem sign_variance {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (masks : Finset (Finset ι)) (h : ∅ ∉ masks) (c : Finset ι → G) :
    (∑ s : ι → Bool, ‖(∑ a ∈ insert ∅ masks, walsh s a • c a) - c ∅‖ ^ 2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ a ∈ masks, ‖c a‖^2 := by
  have empty (s : ι → Bool) : walsh s ∅ = 1 := by simp [walsh]
  simpa only [sum_insert h, empty, one_smul, add_sub_cancel_left] using sign_moment masks c


/-- A simultaneous realization, with no independence assumptions beyond
the explicit uniform sign space. -/
theorem choose_signs {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (masks : Finset (Finset ι)) (c : ℕ → Finset ι → G) (k : ℕ) {δ : ℝ}
    (small : (∑ l ∈ range (k+1), ∑ a ∈ masks, ‖c l a‖^2) < δ) :
    ∃ s : ι → Bool, ∀ l ≤ k, ‖∑ a ∈ masks, walsh s a • c l a‖^2 < δ := by
  let cost := fun s : ι → Bool => ∑ l ∈ range (k+1), ‖∑ a ∈ masks, walsh s a • c l a‖^2
  have h : ∑ s, cost s < (univ : Finset (ι → Bool)).card * δ := by
    dsimp only [cost]
    rw [sum_comm]
    simp_rw [sign_moment, ← mul_sum, card_univ]
    exact mul_lt_mul_of_pos_left small (by positivity)
  obtain ⟨s,_,hs⟩ := select_cost _ _ h
  refine ⟨s,fun l hl => lt_of_le_of_lt ?_ hs⟩
  exact single_le_sum (f := fun i => ‖∑ a ∈ masks, walsh s a • c i a‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hl))

open Filter
open scoped Topology

/-- The endpoint 2(n+1) is always even. The word alphabet is allowed
to depend on both the previous endpoint and the candidate endpoint.
Only pointwise decay of the sum of squared coefficients is needed. -/
theorem disjoint_signs {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (W : ℕ → ℕ → Type*) [∀ m n, DecidableEq (W m n)] [∀ m n, Fintype (W m n)]
    (masks : ∀ m n, Finset (Finset (W m n))) (c : ∀ m n, ℕ → Finset (W m n) → G)
    (decay : ∀ m l, Tendsto (fun n => ∑ a ∈ masks m n, ‖c m n l a‖^2) atTop (𝓝 0)) :
    ∃ (j n : ℕ → ℕ) (s : ∀ k, W (j k) (n k) → Bool),
      j 0 = 0 ∧ StrictMono j ∧ (∀ k, j (k+1) = 2 * (n k + 1)) ∧
      ∀ l, Tendsto (fun k => ∑ a ∈ masks (j k) (n k),
        walsh (s k) a • c (j k) (n k) l a) atTop (𝓝 0) := by
  let δ := fun k : ℕ => (1/2 : ℝ)^k
  have pick (k m : ℕ) : ∃ n, m < 2 * (n+1) ∧ ∃ s : W m n → Bool,
      ∀ l ≤ k, ‖∑ a ∈ masks m n, walsh s a • c m n l a‖^2 < δ k ^ 2 := by
    have h : Tendsto (fun n => ∑ l ∈ range (k+1), ∑ a ∈ masks m n, ‖c m n l a‖^2)
        atTop (𝓝 0) := by
      simpa only [sum_const_zero] using tendsto_finsetSum (range (k+1)) (fun l _ => decay m l)
    obtain ⟨n,hn,small⟩ := ((eventually_ge_atTop m).and
      (h.eventually (gt_mem_nhds (show 0 < δ k ^ 2 by dsimp [δ]; positivity)))).exists
    exact ⟨n,by omega,choose_signs _ _ k small⟩
  choose N bound avail using pick
  choose S hs using avail
  let j : ℕ → ℕ := Nat.rec 0 (fun k m => 2 * (N k m + 1))
  refine ⟨j,fun k => N k (j k),fun k => S k (j k),rfl,
    strictMono_nat_of_lt_succ (fun k => bound k (j k)),fun _ => rfl,fun l => ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop l] with k hk
  exact le_of_not_gt fun bad => (hs k (j k) l hk).not_ge
    (pow_le_pow_left₀ (show 0 ≤ δ k by dsimp [δ]; positivity) bad.le 2)
end
end Relative
