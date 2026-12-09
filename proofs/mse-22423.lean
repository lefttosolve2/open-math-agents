import OMAStatements.S_mse_22423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_22423.main := by
  intro r hr h
  have e : r * (1 / r) = 1 := by field_simp
  have h2 : r ^ 2 - 5 * r - 1 = 0 := by linear_combination r * h + e
  have hpos : 0 < 2 * r - 5 := by nlinarith
  have hs : Real.sqrt 29 = 2 * r - 5 := by
    rw [show (29 : ℝ) = (2 * r - 5) ^ 2 by nlinarith]
    exact Real.sqrt_sq hpos.le
  have h29 : Irrational (Real.sqrt 29) := by
    have := (show Nat.Prime 29 by norm_num).irrational_sqrt
    simpa using this
  rintro ⟨q, hq⟩
  exact h29 ⟨2 * q - 5, by push_cast; rw [hs, hq]⟩
