import OMAStatements.S_mse_2693328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2693328.main := by
  intro x
  constructor
  · intro h
    have h1 : (x - 1) ∣ 1 := by
      have := dvd_sub h (dvd_refl (x - 1))
      simpa using this
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h1) with h2 | h2 <;> omega
  · rintro (rfl | rfl) <;> norm_num
