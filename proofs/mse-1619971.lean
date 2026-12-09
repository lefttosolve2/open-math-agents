import OMAStatements.S_mse_1619971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1619971.main := by
  intro p hp
  constructor
  · rintro ⟨x, hx⟩
    have h1 : 2 * p ^ 2 + p < 2 * x := by
      have : (2 * p ^ 2 + p) * (2 * p ^ 2 + p) < (2 * x) * (2 * x) := by nlinarith [hx]
      exact Nat.mul_self_lt_mul_self_iff.mp this
    have h2 : 2 * x < 2 * p ^ 2 + p + 2 := by
      have : (2 * x) * (2 * x) < (2 * p ^ 2 + p + 2) * (2 * p ^ 2 + p + 2) := by nlinarith [hx, hp.two_le]
      exact Nat.mul_self_lt_mul_self_iff.mp this
    have h3 : 2 * x = 2 * p ^ 2 + p + 1 := by omega
    have h3' : (2 * x) * (2 * x) = (2 * p ^ 2 + p + 1) * (2 * p ^ 2 + p + 1) := by rw [h3]
    have h4 : p ^ 2 = 2 * p + 3 := by nlinarith [hx, h3']
    have hp2 := hp.two_le
    have hp3 : p ≤ 3 := by nlinarith
    interval_cases p <;> simp_all
  · rintro rfl
    exact ⟨11, by norm_num⟩
