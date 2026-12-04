import OMAStatements.S_mo_439826

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h₁ h₂
    rw [h₁, h₂]
    have h : 2*(v 0*(2*v 0)+v 2*(-2*v 2)) = 4*(v 0^2-v 2^2) := by ring
    rw [h]
    omega
  · intro m hm v h₁ h₂
    constructor
    · exact mul_left_cancel₀ hm (h₁.trans (by ring))
    · exact mul_left_cancel₀ hm (h₂.trans (by ring))
