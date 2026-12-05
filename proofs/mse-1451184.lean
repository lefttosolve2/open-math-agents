import OMAStatements.S_mse_1451184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1451184.main := by
  intro a q i1 _ _ _ h1 h2
  have hprod : a * ((2 * q - 1) * (q - 2) * (5 * q ^ 2 + 2 * q + 5)) = 0 := by linear_combination 10 * h1 - 31 * h2
  have ha : a ≠ 0 := by
    rintro rfl
    norm_num at h1
  have hpos : 0 < 5 * q ^ 2 + 2 * q + 5 := by nlinarith [sq_nonneg (q + 1 / 5)]
  have hq : (2 * q - 1) * (q - 2) = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd h ha
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · linarith
  rcases mul_eq_zero.mp hq with h | h
  · have hq2 : q = 1 / 2 := by linarith
    subst hq2
    exfalso
    linarith
  · have hq2 : q = 2 := by linarith
    subst hq2
    exact ⟨by linarith, rfl⟩
