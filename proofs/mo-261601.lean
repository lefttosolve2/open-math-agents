import OMAStatements.S_mo_261601

open OMA.S_mo_261601 in
theorem OMA.solution : type_of% @OMA.S_mo_261601.main := by
  intro τ h
  have hne : star τ - τ ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    simp at h1
    linarith
  generalize star τ = c at hne ⊢
  obtain ⟨d, rfl⟩ : ∃ d, c = τ + d := ⟨c - τ, by ring⟩
  have hd : d ≠ 0 := by simpa using hne
  intro a b A B η
  have key : (τ + d - τ)⁻¹ • (wedge a A + wedge b B - wedge a B - wedge b A)
      = ![1, 0, -1, 1, 0, 1] := by
    rw [add_sub_cancel_left]
    funext i
    fin_cases i <;>
      simp [a, b, A, B, wedge, z₁, z₂, Matrix.vecHead, Matrix.vecTail] <;>
      field_simp
  rw [key]
  simp [pair, diagIntegral]
  ring
