import OMAStatements.S_arxiv_2501_00344

namespace OMA.P_arxiv_2501_00344

open OMA.S_arxiv_2501_00344

theorem solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ _
  have hnu_pos : 0 < nu τ := by
    unfold nu
    have hmax : (0 : ℝ) < max 1 (Real.log τ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  constructor
  · unfold profile
    rw [mul_zero, zero_add, ← Real.rpow_mul hnu_pos.le]
    norm_num
  · intro x hx
    let f : ℝ → ℝ := fun t => (3 / 2 : ℝ) * t + nu τ ^ (3 / 2 : ℝ)
    have hf_pos : 0 < f x := by
      dsimp only [f]
      have h1 : 0 < nu τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hnu_pos _
      linarith
    have hf_deriv : HasDerivAt f (3 / 2 : ℝ) x := by
      have h1 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t + nu τ ^ (3 / 2 : ℝ))
          ((3 / 2 : ℝ) * 1) x :=
        ((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).add_const (nu τ ^ (3 / 2 : ℝ))
      rw [mul_one] at h1
      exact h1
    have hpow := hf_deriv.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hf_pos.ne')
    have hprof : HasDerivAt (profile τ)
        ((3 / 2 : ℝ) * (2 / 3 : ℝ) * f x ^ ((2 / 3 : ℝ) - 1)) x := by
      change HasDerivAt (fun t => f t ^ (2 / 3 : ℝ) - nu τ) _ x
      exact hpow.sub_const (nu τ)
    refine hprof.congr_deriv ?_
    have hadd : nu τ + profile τ x = f x ^ (2 / 3 : ℝ) := by
      unfold profile
      dsimp only [f]
      ring
    rw [hadd, Real.sqrt_eq_rpow, ← Real.rpow_mul hf_pos.le]
    have hexp1 : (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 := by norm_num
    have hexp2 : (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) := by norm_num
    rw [hexp1, hexp2, Real.rpow_neg hf_pos.le]
    ring

end OMA.P_arxiv_2501_00344

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main :=
  OMA.P_arxiv_2501_00344.solution
