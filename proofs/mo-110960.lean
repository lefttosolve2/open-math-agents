import OMAStatements.S_mo_110960
import Mathlib

/-!
Regroup the expression as a signed sum of the four differences F - G at the corners;
each is bounded by δ in absolute value, so the sum is bounded by 4δ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  have h1 := abs_le.1 (h b d)
  have h2 := abs_le.1 (h a d)
  have h3 := abs_le.1 (h b c)
  have h4 := abs_le.1 (h a c)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
