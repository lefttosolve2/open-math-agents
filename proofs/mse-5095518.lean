import OMAStatements.S_mse_5095518

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mse_5095518

private lemma main_aux : ∀ [Fact (Nat.Prime 2)] (a b c d : ℚ_[2]) (T : ℚ_[2] → ℚ_[2]),
    ‖a‖ = 1 → ‖b‖ = 1 →
    ∃ x : ℚ_[2], ‖x‖ = 1 ∧ a * x + b = 0 ∧ (a * x + b) / (c * T x + d) = 0 := by
  intro _ a b c d T ha hb
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    norm_num at ha
  refine ⟨-b / a, ?_, ?_, ?_⟩
  · rw [norm_div, norm_neg, hb, ha, div_one]
  · field_simp [ha0]
    ring
  · have hnum : a * (-b / a) + b = 0 := by
      field_simp [ha0]
      ring
    rw [hnum, zero_div]

end OMA.S_mse_5095518

theorem OMA.solution : type_of% @OMA.S_mse_5095518.main := OMA.S_mse_5095518.main_aux
