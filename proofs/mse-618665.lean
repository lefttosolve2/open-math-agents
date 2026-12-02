import OMAStatements.S_mse_618665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_618665.main := by
  have h : Irrational (Real.sqrt ((13 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr (by
    rintro ⟨r, hr⟩
    have h4 : r ≤ 4 := by
      by_contra hc
      push_neg at hc
      nlinarith
    interval_cases r <;> omega)
  simpa using h
