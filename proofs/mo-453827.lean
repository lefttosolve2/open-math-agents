import OMAStatements.S_mo_453827

open OMA.S_mo_453827

theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have hx_bounds : -1 < x ∧ x < 1 := abs_lt.mp hx
  have hdenom_pos : 0 < 1 - x ^ 2 := by
    have hpos : 0 < x + 1 := by linarith [hx_bounds.1]
    nlinarith [mul_pos (sub_pos.mpr hx_bounds.2) hpos]
  have hdenom_ne : 1 - x ^ 2 ≠ 0 := ne_of_gt hdenom_pos
  have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hden : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
    have hsub := (hasDerivAt_const x (1 : ℝ)).sub hpow
    refine hsub.congr_deriv ?_
    ring
  have hu : HasDerivAt (fun y : ℝ => -1 / (1 - y ^ 2))
      ((-2 * x) / (1 - x ^ 2) ^ 2) x := by
    have hdiv := (hasDerivAt_const x (-1 : ℝ)).div hden hdenom_ne
    refine hdiv.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-1 / (1 - y ^ 2)))
      ((-2 * x) / (1 - x ^ 2) ^ 2 * Real.exp (-1 / (1 - x ^ 2))) x := by
    have h := hu.exp
    refine h.congr_deriv ?_
    ring
  have hmoll_x : mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by
    simp [mollifier, hx]
  rw [hmoll_x]
  apply hexp.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
  simp [mollifier, hy]
