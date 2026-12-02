import OMAStatements.S_oeis_a295089

/-!
Disproof. At `n = 2` the statement asserts `3 * 2 ^ 2 + 2 + 3 = a131649 5 + 1`, i.e. `17 = a131649 5 + 1`.
But `a131649 5` counts the binary words of length `7` that are least among all rotations of the word
and of its reversal (binary bracelets of length 7), and a direct kernel evaluation gives `a131649 5 = 18`.
-/

namespace OMA.S_oeis_a295089.Pf
open OMA.S_oeis_a295089

set_option maxRecDepth 100000 in
lemma val5 : a131649 5 = 18 := by decide +kernel

end OMA.S_oeis_a295089.Pf

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a295089.main) := by
  intro h
  have h2 := h 2 le_rfl
  rw [OMA.S_oeis_a295089.Pf.val5] at h2
  exact absurd h2 (by decide)
