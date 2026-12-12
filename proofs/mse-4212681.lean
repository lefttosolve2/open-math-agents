import OMAStatements.S_mse_4212681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4212681.main := by
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hb : ∀ n : ℕ, |Real.sin (Real.sin n)| ≤ Real.sin 1 := by
    intro n
    have h1 := Real.neg_one_le_sin (n : ℝ)
    have h2 := Real.sin_le_one (n : ℝ)
    rw [abs_le]
    constructor
    · have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(Real.pi / 2) ≤ -1)
        (by linarith : Real.sin n ≤ Real.pi / 2) h1
      rw [Real.sin_neg] at h3
      linarith
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(Real.pi / 2) ≤ Real.sin n)
        (by linarith : (1 : ℝ) ≤ Real.pi / 2) h2
  have hs1 : Real.sin 1 < 1 := Real.sin_lt one_pos
  have hs0 : 0 ≤ Real.sin 1 := Real.sin_nonneg_of_nonneg_of_le_pi zero_le_one (by linarith [Real.pi_gt_three])
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hs0 hs1) (fun n => ?_)
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb n) n
