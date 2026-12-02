import OMAStatements.S_mse_1395734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1395734.main := by
  intro x y hx h
  have hy : y ≠ 0 := by
    rintro rfl
    nlinarith [h]
  have hF : FermatLastTheoremWith ℤ 3 := (fermatLastTheoremWith_nat_int_rat_tfae 3).out 0 1 |>.mp fermatLastTheoremThree
  exact hF x y (x + 2) hx.ne' hy (by omega) (by linear_combination (-1 : ℤ) * h)
