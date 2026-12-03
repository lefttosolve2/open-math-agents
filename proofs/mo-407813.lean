import OMAStatements.S_mo_407813

namespace OMA.P_mo_407813
open OMA.S_mo_407813

theorem solution : ∀ (x : ℝ),
    HasDerivAt Real.tanh (1 - (Real.tanh x)^2) x ∧
    HasDerivAt (fun y : ℝ => 1 - (Real.tanh y)^2)
      (-(2 * Real.tanh x * (1 - (Real.tanh x)^2))) x := by
  intro x
  have h1 : HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
    have hfun : Real.tanh = fun y : ℝ => Real.sinh y / Real.cosh y := by
      ext y; exact Real.tanh_eq_sinh_div_cosh y
    rw [hfun]
    have hc : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
    have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
    have hval : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        1 - (Real.sinh x / Real.cosh x) ^ 2 := by
      field_simp [hc]
    rwa [hval] at hd
  refine ⟨h1, ?_⟩
  have h2 := (hasDerivAt_const x (1 : ℝ)).sub (h1.pow 2)
  have hval : (0 : ℝ) - (2 : ℕ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2) =
      -(2 * Real.tanh x * (1 - Real.tanh x ^ 2)) := by
    norm_num
  rwa [hval] at h2

end OMA.P_mo_407813

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := OMA.P_mo_407813.solution
