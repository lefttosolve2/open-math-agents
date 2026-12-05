import OMAStatements.S_mo_214586
import Mathlib

open OMA.S_mo_214586 in
theorem OMA.solution : type_of% @OMA.S_mo_214586.main := by
  intro a z hD hz
  have hD4 : (D a) ^ 4 ≠ 0 := pow_ne_zero 4 hD
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 139968 - 1119744 * a + 3359232 * a ^ 2 - 5225472 * a ^ 3
      + 4245696 * a ^ 4 - 5116608 * a ^ 6 + 7791552 * a ^ 7 - 6823440 * a ^ 8 + 3994272 * a ^ 9
      - 1623888 * a ^ 10 + 462672 * a ^ 11 - 91476 * a ^ 12 + 12096 * a ^ 13 - 972 * a ^ 14
      + 36 * a ^ 15 := ⟨_, rfl⟩
  have key : Q a * P ^ 2 = (N a) ^ 4 - 12 * (N a) ^ 3 * D a + 36 * (N a) ^ 2 * (D a) ^ 2
      - 24 * N a * (D a) ^ 3 := by
    rw [hP]
    simp only [Q, N, D]
    ring
  refine ⟨z * P / (D a) ^ 2, ?_⟩
  have hw : (z * P / (D a) ^ 2) * (D a) ^ 2 = z * P := div_mul_cancel₀ _ (pow_ne_zero 2 hD)
  have hx : (N a / D a) * D a = N a := div_mul_cancel₀ _ hD
  have e1 : (z * P / (D a) ^ 2) ^ 2 * (D a) ^ 4 = ((z * P / (D a) ^ 2) * (D a) ^ 2) ^ 2 := by ring
  have e2 : Q (N a / D a) * (D a) ^ 4 = ((N a / D a) * D a) ^ 4
      - 12 * ((N a / D a) * D a) ^ 3 * D a + 36 * ((N a / D a) * D a) ^ 2 * (D a) ^ 2
      - 24 * ((N a / D a) * D a) * (D a) ^ 3 := by
    generalize N a / D a = x
    generalize D a = d
    simp only [Q]
    ring
  have h3 : (z * P / (D a) ^ 2) ^ 2 * (D a) ^ 4 = Q (N a / D a) * (D a) ^ 4 := by
    rw [e1, hw, e2, hx, ← key, mul_pow, hz]
  exact mul_right_cancel₀ hD4 h3
