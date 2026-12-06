import OMAStatements.S_mse_2226933
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2226933.main := by
  intro a h1 hr
  have key : ∀ k : ℕ, 2 ≤ a (k + 1) ∧ a (k + 1) - 2 ≤ 2 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero =>
      show 2 ≤ a 1 ∧ a 1 - 2 ≤ 2 * (1 / 2) ^ 0
      rw [h1]
      norm_num
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      have hp : 0 < a (k + 1) := by linarith
      rw [hr (k + 1) (by omega)]
      have e : 3 - 2 / a (k + 1) - 2 = (a (k + 1) - 2) / a (k + 1) := by
        rw [sub_div, div_self hp.ne']
        ring
      constructor
      · have : 0 ≤ (a (k + 1) - 2) / a (k + 1) := div_nonneg (by linarith) hp.le
        linarith
      · rw [e, div_le_iff₀ hp, pow_succ]
        nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k) (sub_nonneg.mpr h2)]
  have ht : Filter.Tendsto (fun k : ℕ => a (k + 1)) Filter.atTop (nhds 2) := by
    have hg : Filter.Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hg
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(key k).1])]
    exact (key k).2
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp ht
