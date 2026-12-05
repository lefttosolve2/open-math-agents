import OMAStatements.S_mo_426457

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  refine ⟨fun x y => x ^ 2 - y ^ 2, ?_, ?_, ?_⟩
  · fun_prop
  · intro x y
    have h : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
      funext t
      simp [deriv_fun_pow]
    simp [h, deriv_fun_sub, deriv_fun_pow]
  · refine ⟨(1 / 2, 0), (-(1 / 2), 0), ?_⟩
    norm_num