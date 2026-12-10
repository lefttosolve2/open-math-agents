import OMAStatements.S_oeis_a076902
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open OMA.S_oeis_a076902 Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a076902.main := by
  let err (n : ℕ) : ℝ := (a n : ℝ) - (n : ℝ) / 3
  have lb (n : ℕ) (hn : 0 < n) : |err n| < Real.log ((n : ℝ) + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h1 : n = 1
      · subst n; have ha : a 1 = 1 := by rw [a]; decide
        norm_num [err, ha]; linarith [Real.log_two_gt_d9]
      · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
        · have hm : 0 < m := by omega
          have he : err (2 * m) = -err m := by
            have ha : a (2 * m) = (m : ℤ) - a m := by rw [a, if_neg (by omega), show 2 * m / 2 = m by omega]
            dsimp [err]; rw [ha]; push_cast; ring
          rw [he, abs_neg]
          exact (ih m (by omega) hm).trans (Real.log_lt_log (by positivity) (by exact_mod_cast (show m + 1 < 2 * m + 1 by omega)))
        · have hm : 0 < m := by omega
          have ho : err (2 * m + 1) = -err m - 1 / 3 := by
            have ha : a (2 * m + 1) = (m : ℤ) - a m := by rw [a, if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
            dsimp [err]; rw [ha]; push_cast; ring
          have h := ih m (by omega) hm
          rw [ho]; push_cast; rw [show 2 * (m : ℝ) + 1 + 1 = 2 * ((m : ℝ) + 1) by ring, Real.log_mul (by norm_num) (by positivity)]
          calc |-err m - 1 / 3| ≤ |-err m| + |(1 : ℝ) / 3| := abs_sub _ _
            _ < Real.log 2 + Real.log ((m : ℝ) + 1) := by
              rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]; linarith [Real.log_two_gt_d9]
  have lr : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    have q := h.div (tendsto_natCast_div_add_atTop (1 : ℝ)) one_ne_zero
    rw [zero_div] at q
    refine q.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    change (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) / ((n : ℝ) / ((n : ℝ) + 1)) = _
    field_simp
  have er : Tendsto (fun n : ℕ => err n / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lr.neg) lr ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_lt.mp (lb n hn)).1.le (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_le_div_of_nonneg_right (abs_lt.mp (lb n hn)).2.le (by positivity)
  refine ⟨lb, ?_⟩
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (er.const_mul 3)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp [err]; field_simp; ring
