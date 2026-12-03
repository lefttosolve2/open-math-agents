import OMAStatements.S_mo_123038

namespace OMA.P_mo_123038

open OMA.S_mo_123038

theorem solution : ∀ x y : ℝ, x^2+y^2 < 1 →
    (((1-y^2)*(1-x^2)-(x*y)^2) / (1-x^2-y^2)^3) /
      (1+(x^2+y^2)/(1-x^2-y^2))^2 = 1 := by
  intro x y hxy
  have hpos : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
  have hne : 1 - x ^ 2 - y ^ 2 ≠ 0 := hpos.ne'
  have hden : 1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) = 1 / (1 - x ^ 2 - y ^ 2) := by
    field_simp [hne]
    ring
  rw [hden]
  field_simp [hne]
  ring

end OMA.P_mo_123038

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := OMA.P_mo_123038.solution
