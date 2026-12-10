import OMAStatements.S_mo_453827

open OMA.S_mo_453827 in
theorem OMA.solution : type_of% @OMA.S_mo_453827.main := by
  intro x hx
  have hx2 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hx
  have hpos : (1 : ℝ) - x ^ 2 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have h2 := ((hasDerivAt_const x (-1 : ℝ)).div h1 hpos).exp
  have hU : {y : ℝ | |y| < 1} ∈ nhds x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have heq : mollifier =ᶠ[nhds x] fun y => Real.exp (-1 / (1 - y ^ 2)) := by
    filter_upwards [hU] with y hy
    simp [mollifier, hy]
  have hm : mollifier x = Real.exp (-1 / (1 - x ^ 2)) := by simp [mollifier, hx]
  rw [hm]
  have h3 : HasDerivAt mollifier (Real.exp (-1 / (1 - x ^ 2)) *
      ((0 * (1 - x ^ 2) - -1 * -(2 * x)) / (1 - x ^ 2) ^ 2)) x := h2.congr_of_eventuallyEq heq
  have hv : (-2 * x) / (1 - x ^ 2) ^ 2 * Real.exp (-1 / (1 - x ^ 2)) = Real.exp (-1 / (1 - x ^ 2)) *
      ((0 * (1 - x ^ 2) - -1 * -(2 * x)) / (1 - x ^ 2) ^ 2) := by ring
  rw [hv]
  exact h3
