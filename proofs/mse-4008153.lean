import OMAStatements.S_mse_4008153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4008153.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - 1) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.mp hfac with h | h
    · have hx2 : x ^ 2 = y ^ 2 := by linarith
      have hx : x ^ 2 = 4 := by
        have h3 : (x ^ 2 - 4) * (x ^ 2 + 5) = 0 := by linear_combination h1 + (x ^ 2 + y ^ 2) * hx2
        rcases mul_eq_zero.mp h3 with h4 | h4
        · linarith
        · nlinarith [sq_nonneg x]
      have hy : y ^ 2 = 4 := by linarith
      constructor
      · have h5 : (x - 2) * (x + 2) = 0 := by linear_combination hx
        rcases mul_eq_zero.mp h5 with h6 | h6
        · left
          linarith
        · right
          linarith
      · have h5 : (y - 2) * (y + 2) = 0 := by linear_combination hy
        rcases mul_eq_zero.mp h5 with h6 | h6
        · left
          linarith
        · right
          linarith
    · exfalso
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      have hy4 : y ^ 4 ≤ 1 := by nlinarith [sq_nonneg y]
      linarith
  · rintro ⟨hx | hx, hy | hy⟩ <;> rw [hx, hy] <;> norm_num
