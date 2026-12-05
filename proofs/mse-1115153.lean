import OMAStatements.S_mse_1115153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1115153.main := by
  intro R _ _ _ I hne hp
  have hm : I.IsMaximal := Ideal.IsPrime.isMaximal hp hne
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mp hm
