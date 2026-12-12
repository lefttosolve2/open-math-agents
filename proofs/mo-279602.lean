import OMAStatements.S_mo_279602

open OMA.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hn (r : ℝ) : ‖z ^ (r : ℂ)‖ = 1 := by
      rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
      simp [Complex.mul_re, Complex.log_re, hz]
    unfold S
    calc
      ‖∑ n ∈ Finset.Icc 1 N, z ^ (H n : ℂ)‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = N := by simp [hn]
  · simp [S]