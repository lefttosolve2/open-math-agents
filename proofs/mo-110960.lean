import OMAStatements.S_mo_110960
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  rw [abs_le]
  have hbd := abs_le.mp (h b d)
  have had := abs_le.mp (h a d)
  have hbc := abs_le.mp (h b c)
  have hac := abs_le.mp (h a c)
  constructor <;> linarith
