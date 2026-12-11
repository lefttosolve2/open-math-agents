import OMAStatements.S_mse_1697689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1697689.main := by
  intro a b c n ha hb hc h hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hba : b < a := by nlinarith
  have hca : c < a := by nlinarith
  have h1 : b ^ (m + 1) < a ^ (m + 1) := by
    first | gcongr | exact pow_lt_pow_left₀ hba hb.le (by omega)
  have h2 : c ^ (m + 1) < a ^ (m + 1) := by
    first | gcongr | exact pow_lt_pow_left₀ hca hc.le (by omega)
  have e1 : b ^ (m + 3) = b ^ 2 * b ^ (m + 1) := by ring
  have e2 : c ^ (m + 3) = c ^ 2 * c ^ (m + 1) := by ring
  have e3 : a ^ (m + 3) = (b ^ 2 + c ^ 2) * a ^ (m + 1) := by rw [← h]; ring
  rw [e1, e2, e3]
  nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < b ^ 2), mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < c ^ 2)]
