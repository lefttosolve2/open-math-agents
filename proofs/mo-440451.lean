import OMAStatements.S_mo_440451

namespace OMA.P_mo_440451

theorem solution : type_of% @OMA.S_mo_440451.main := by
  constructor
  · intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · have h1 : (1 : ℤ) ≤ b - a := by omega
      have h2 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by exact_mod_cast h1
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 : (1 : ℤ) ≤ a - b := by omega
      have h2 : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by exact_mod_cast h1
      rw [abs_of_pos (by linarith)]
      linarith
  · intro a
    push_cast
    simp

end OMA.P_mo_440451

theorem OMA.solution : type_of% @OMA.S_mo_440451.main :=
  OMA.P_mo_440451.solution
