import OMAStatements.S_mse_1216619
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1216619.main := by
  rintro ⟨e⟩
  have hX : e.symm Polynomial.X ≠ 0 := by
    intro h
    have h2 := congrArg e h
    rw [RingEquiv.apply_symm_apply, map_zero] at h2
    exact Polynomial.X_ne_zero h2
  have hu : IsUnit (e.symm Polynomial.X) := hX.isUnit
  have h3 := hu.map e
  rw [RingEquiv.apply_symm_apply] at h3
  exact Polynomial.not_isUnit_X h3
