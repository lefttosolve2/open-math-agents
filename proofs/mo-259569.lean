import OMAStatements.S_mo_259569
import Mathlib

-- With `a n = 2^n sin(π/2^n)`, the term `n` is `a (n+1) - a n` (`sin 2x = 2 sin x cos x`),
-- `a 0 = sin π = 0`, the terms are nonnegative and `a n → π` since `sin y / y → 1`.

namespace OMA.P259569

open Real Filter Topology

noncomputable def a (n : ℕ) : ℝ := 2 ^ n * sin (π / 2 ^ n)

theorem term (n : ℕ) : (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
    (1 - cos (π / 2 ^ (n + 1))) = a (n + 1) - a n := by
  unfold a
  have h : π / 2 ^ n = 2 * (π / 2 ^ (n + 1)) := by rw [pow_succ]; field_simp
  rw [h, sin_two_mul, pow_succ]
  ring

theorem nonneg (n : ℕ) : 0 ≤ (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
    (1 - cos (π / 2 ^ (n + 1))) := by
  have h1 : 0 ≤ sin (π / 2 ^ (n + 1)) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    exact div_le_self pi_pos.le this
  have h2 : 0 ≤ 1 - cos (π / 2 ^ (n + 1)) := by linarith [cos_le_one (π / 2 ^ (n + 1))]
  positivity

theorem lim : Tendsto a atTop (𝓝 π) := by
  have hd := (hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, sin_zero, sub_zero, cos_zero, smul_eq_mul] at hd
  have hy : Tendsto (fun n : ℕ => π / 2 ^ n) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul π
      simp only [mul_zero] at this
      refine this.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    · exact Eventually.of_forall fun n => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
  have h := (hd.comp hy).const_mul π
  rw [mul_one] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, a]
  field_simp

end OMA.P259569

open OMA.P259569 Real Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg nonneg]
  have e : ∀ N : ℕ, ∑ i ∈ Finset.range N, (2 : ℝ) ^ (i + 1) * sin (π / 2 ^ (i + 1)) *
      (1 - cos (π / 2 ^ (i + 1))) = a N := by
    intro N
    simp_rw [term]
    rw [Finset.sum_range_sub]
    simp [a]
  simp_rw [e]
  exact lim
