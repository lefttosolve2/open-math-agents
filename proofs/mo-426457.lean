import OMAStatements.S_mo_426457

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  have hd (c : ℝ) : deriv (fun t : ℝ => t ^ 2 - c) = fun x => 2 * x := by
    funext x
    simpa using (((hasDerivAt_id x).pow 2).sub_const c).deriv
  have he (c : ℝ) : deriv (fun t : ℝ => c - t ^ 2) = fun x => -(2 * x) := by
    funext x
    simpa using (((hasDerivAt_id x).pow 2).const_sub c).deriv
  have hf (x : ℝ) : deriv (fun t : ℝ => 2 * t) x = 2 := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv
  have hg (x : ℝ) : deriv (fun t : ℝ => -(2 * t)) x = -2 := by
    simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).neg).deriv
  refine ⟨fun x y => x ^ 2 - y ^ 2, by fun_prop, ?_, ?_⟩
  · intro x y
    rw [hd, he, hf, hg, add_neg_cancel]
  · refine ⟨((1 : ℝ) / 2, 0), (-(1 : ℝ) / 2, 0), ?_⟩
    norm_num
