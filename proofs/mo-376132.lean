import OMAStatements.S_mo_376132

theorem OMA.solution : type_of% @OMA.S_mo_376132.main :=
  ⟨0, 0, 0, contDiff_const, HasCompactSupport.zero, fun _ => by simp, fun _ _ => by simp, fun _ _ => by simp,
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num), fun h => by simpa using h.subset (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)⟩
