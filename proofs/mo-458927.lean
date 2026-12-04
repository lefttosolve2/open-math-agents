import OMAStatements.S_mo_458927

open OMA.S_mo_458927 Set

theorem OMA.solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound,h0,hbound⟩
  let b : ℝ → ℝ → Set ℝ := fun _ _ => Icc 0 1
  let Z : Set ℝ := {0}
  have h₁ : Solves b Z (fun _ => 0) := by
    refine ⟨by simp [Z],fun t _ => ⟨differentiableAt_const _,?_⟩⟩
    simp [b]
  have h₂ : Solves b Z id := by
    refine ⟨by simp [Z],fun t _ => ⟨differentiableAt_id,?_⟩⟩
    simp [b,deriv_id]
  have h := hbound b b Z Z (fun _ => 0) id h₁ h₂ 1 0 zero_le_one le_rfl (by simp)
  simp [h0 1 zero_le_one] at h
  linarith
