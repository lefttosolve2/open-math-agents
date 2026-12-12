import OMAStatements.S_mse_2802382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2802382.main := by
  intro f hc hd h0
  obtain ⟨c, hc01, hcmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_abs.comp_continuousOn hc)
  have hmax : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ |f c| := fun x hx => isMaxOn_iff.mp hcmax x hx
  rcases eq_or_lt_of_le hc01.1 with hc0 | hcpos
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun x hx => ?_⟩
    have := hmax x hx
    rw [← hc0, h0, abs_zero] at this
    exact le_trans this (abs_nonneg _)
  · obtain ⟨x₀, hx₀, hder⟩ := exists_deriv_eq_slope f hcpos
      (hc.mono (Set.Icc_subset_Icc le_rfl hc01.2)) (hd.mono (Set.Ioo_subset_Ioo le_rfl hc01.2))
    refine ⟨x₀, ⟨hx₀.1, lt_of_lt_of_le hx₀.2 hc01.2⟩, fun x hx => ?_⟩
    have hmx := hmax x hx
    rw [hder, h0, sub_zero, sub_zero, abs_div, abs_of_pos hcpos]
    have : |f c| ≤ |f c| / c := by
      rw [le_div_iff₀ hcpos]
      nlinarith [abs_nonneg (f c), hc01.2]
    linarith
