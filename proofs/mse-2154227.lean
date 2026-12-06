import OMAStatements.S_mse_2154227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2154227.main := by
  intro e h0 hr
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (e 0) 0 := ⟨_, rfl⟩
  have hm1 : -1 < m := by rw [hm]; exact lt_min h0 (by norm_num)
  have hme : m ≤ e 0 := by rw [hm]; exact min_le_left _ _
  have hm2 : (0 : ℝ) < m + 2 := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / (m + 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact div_pos one_pos hm2
  have hq1 : q < 1 := by rw [hq, div_lt_one hm2]; linarith
  have hqm : q * (m + 2) = 1 := by rw [hq]; exact one_div_mul_cancel hm2.ne'
  have key : ∀ n, m ≤ e n ∧ |e n| ≤ |e 0| * q ^ n := by
    intro n
    induction n with
    | zero => exact ⟨hme, by simp⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have hpos : m + 2 ≤ e n + 2 := by linarith
      have hp : 0 < e n + 2 := by linarith
      rw [hr n]
      constructor
      · rcases le_or_gt 0 (e n) with h | h
        · have : 0 ≤ e n / (e n + 2) := div_nonneg h hp.le
          have hm0 : m ≤ 0 := by rw [hm]; exact min_le_right _ _
          linarith
        · rw [le_div_iff₀ hp]
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) hp.le, mul_neg_of_neg_of_pos h (show 0 < e n + 1 by linarith)]
      · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, pow_succ]
        have hA : 0 ≤ |e 0| * q ^ n := mul_nonneg (abs_nonneg _) (pow_nonneg hq0.le _)
        have h3 : |e 0| * q ^ n * (q * (m + 2)) ≤ |e 0| * q ^ n * (q * (e n + 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos hq0.le) hA
        rw [hqm, mul_one] at h3
        have e3 : |e 0| * (q ^ n * q) * (e n + 2) = |e 0| * q ^ n * (q * (e n + 2)) := by ring
        rw [e3]
        linarith
  have ht : Filter.Tendsto (fun n : ℕ => |e 0| * q ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul |e 0|
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (key n).2) ht
