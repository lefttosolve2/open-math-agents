import OMAStatements.S_mo_376132

namespace OMA.P_mo_376132
open OMA.S_mo_376132

theorem solution : ∃ u up un : ℝ → ℝ,
    ContDiff ℝ ⊤ u ∧ HasCompactSupport u ∧
    (∀ x, 0 ≤ up x ∧ 0 ≤ un x ∧ u x = up x + un x) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, -deriv (deriv u) x = (up x)^3) ∧
    (∀ x ∈ Set.Ioo (-2 : ℝ) 2 \ Set.Icc (-1 : ℝ) 1,
      -deriv (deriv u) x = (un x)^3) ∧
    Set.Ioo (-1 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 ∧
    Set.Ioo (-1 : ℝ) 1 ≠ {x | u x > 0} := by
  refine ⟨0, 0, 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x _
    have h1 : deriv (0 : ℝ → ℝ) = 0 := by ext y; exact deriv_const y (0 : ℝ)
    rw [h1]
    simp [deriv_const]
  · intro x _
    have h1 : deriv (0 : ℝ → ℝ) = 0 := by ext y; exact deriv_const y (0 : ℝ)
    rw [h1]
    simp [deriv_const]
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro heq
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [heq] at h0
    simp at h0

end OMA.P_mo_376132

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := OMA.P_mo_376132.solution
