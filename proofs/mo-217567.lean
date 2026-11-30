import OMAStatements.S_mo_217567

open OMA.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h₀ h₁
  have hx : x ≠ 0 := h₀.ne'
  have h1x : 1 - x ≠ 0 := by linarith
  have hx' : (1 - x) ≠ 0 := h1x
  constructor
  · unfold g
    simp only
    rw [show (1 : ℝ) - (1 - x) = x by ring]
    field_simp
    ring
  · unfold g
    simp only
    field_simp
    ring
