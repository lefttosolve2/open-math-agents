import OMAStatements.S_mo_37968

theorem OMA.solution : type_of% @OMA.S_mo_37968.main := by
  intro E _ _ x y z
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  have h : (x + y) - (x + z) = y - z := by abel
  rw [h, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring
