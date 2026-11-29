import OMAStatements.S_oeis_a144437

open OMA.S_oeis_a144437

theorem OMA.solution : type_of% @OMA.S_oeis_a144437.main := by
  intro n _
  unfold a
  rw [show (n + 3) % 3 = n % 3 by omega]