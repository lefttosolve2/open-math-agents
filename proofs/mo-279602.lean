import OMAStatements.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    unfold OMA.S_mo_279602.S
    calc
      ‖∑ n ∈ Finset.Icc 1 N, z ^ (OMA.S_mo_279602.H n : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (OMA.S_mo_279602.H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hz0 : z ≠ 0 := by
          intro h
          rw [h, norm_zero] at hz
          norm_num at hz
        rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
        simp [Complex.mul_re, Complex.log_re, hz]
      _ = (N : ℝ) := by simp
  · unfold OMA.S_mo_279602.S
    have h1 : ∑ n ∈ Finset.Icc 1 N, (1 : ℂ) ^ (OMA.S_mo_279602.H n : ℂ) = (N : ℂ) := by
      simp [Complex.one_cpow]
    rw [h1, Complex.norm_natCast]
