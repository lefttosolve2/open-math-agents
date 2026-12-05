import OMAStatements.S_mse_994458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_994458.main := by
  refine ⟨⟨1, by norm_num, by norm_num⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hx0 : x ≠ 0 := hx.ne'
  have hD : 0 < (x + 1 / x) ^ 3 + x ^ 3 + 1 / x ^ 3 := by positivity
  have e : ((x + 1 / x) ^ 6 - (x ^ 6 + 1 / x ^ 6) - 2) / ((x + 1 / x) ^ 3 + x ^ 3 + 1 / x ^ 3) = 3 * (x + 1 / x) := by
    rw [div_eq_iff hD.ne']
    first | (field_simp; ring) | field_simp
  have h2 : 2 ≤ x + 1 / x := by
    have e2 : x + 1 / x - 2 = (x - 1) ^ 2 / x := by first | (field_simp; ring) | field_simp
    have : 0 ≤ (x - 1) ^ 2 / x := by positivity
    linarith
  show 6 ≤ _
  rw [e]
  linarith
