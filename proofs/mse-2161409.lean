import OMAStatements.S_mse_2161409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2161409.main := by
  intro A hA
  have h1 : Cardinal.mk A < Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact lt_of_le_of_lt hA.le_aleph0 Cardinal.aleph0_lt_continuum
  have h2 : Cardinal.mk ↥(Aᶜ) = Cardinal.mk ℝ := Cardinal.mk_compl_of_infinite A h1
  rw [← Set.compl_eq_univ_diff]
  exact Cardinal.eq.mp h2.symm
