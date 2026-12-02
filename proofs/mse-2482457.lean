import OMAStatements.S_mse_2482457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2482457.main := by
  intro r h
  have hirr : Irrational (Real.sqrt ((3 : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr (by
    rintro ⟨k, hk⟩
    have h2 : k ≤ 2 := by
      by_contra hc
      push_neg at hc
      nlinarith
    interval_cases k <;> omega)
  apply hirr
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast h
