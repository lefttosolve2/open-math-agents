import OMAStatements.S_mo_286840

open OMA.S_mo_286840

namespace OMA.P_mo_286840

end OMA.P_mo_286840

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ hp hp1
  have hq : 0 < 1 - p := by linarith
  have e1 : a₁ + b₂ - 2 = (a₁ - 1) + (b₂ - 1) := by ring
  have e2 : b₁ + a₂ - 2 = (b₁ - 1) + (a₂ - 1) := by ring
  show p ^ (a₁-1) * (1-p) ^ (b₁-1) * ((1-p) ^ (a₂-1) * p ^ (b₂-1)) = p ^ (a₁+b₂-2) * (1-p) ^ (b₁+a₂-2)
  rw [e1, e2, Real.rpow_add hp, Real.rpow_add hq]
  ring
