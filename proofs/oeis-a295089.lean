import OMAStatements.S_oeis_a295089
import Mathlib

-- Disproof: at n = 2 the left side is 3 * 4 + 2 + 3 = 17, while a131649 5 counts the binary
-- bracelets of length 7, which number 18, so the right side is 19.

namespace OMA.P_oeis_a295089

theorem a_five : OMA.S_oeis_a295089.a131649 5 = 18 := by decide

end OMA.P_oeis_a295089

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a295089.main) := by
  intro h
  have h2 := h 2 (le_refl 2)
  rw [OMA.P_oeis_a295089.a_five] at h2
  norm_num at h2
