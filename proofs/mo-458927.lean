import OMAStatements.S_mo_458927

open OMA.S_mo_458927

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, hzero, hbound⟩
  let b : ℝ → ℝ → Set ℝ := fun _ _ => Set.Icc (-1) 1
  have h₁ : Solves b {0} id := by
    refine ⟨rfl, fun t _ => ⟨differentiableAt_id, ?_⟩⟩
    norm_num [b, deriv_id']
  have h₂ : Solves b {0} (fun t : ℝ => -t) := by
    refine ⟨by simp, fun t _ => ⟨differentiableAt_id.neg, ?_⟩⟩
    norm_num [b, deriv.neg]
  have h := hbound b b {0} {0} id (fun t => -t) h₁ h₂ 1 0 zero_le_one le_rfl
    (fun _ _ => by simp)
  simp [hzero 1 zero_le_one, Real.dist_eq] at h
