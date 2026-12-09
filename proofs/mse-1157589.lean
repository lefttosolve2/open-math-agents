import OMAStatements.S_mse_1157589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1157589.main := by
  intro K V _ _ _ P hP μ v hv h
  have h2 : P (P v) = P v := LinearMap.congr_fun hP v
  rw [h, map_smul, h, smul_smul] at h2
  have h3 : (μ * μ - μ) • v = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : μ * (μ - 1) = 0 := by
      rw [mul_sub, mul_one]
      exact h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (sub_eq_zero.mp h6)
  · exact absurd h4 hv
