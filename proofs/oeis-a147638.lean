import OMAStatements.S_oeis_a147638

open OMA.S_oeis_a147638

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147638.main) := by
  intro h
  have hsum := (h (6 : Fin 7)).1.2.1
  change 1701 + 1701 = (1048576 : ℕ) at hsum
  exact (by decide : ¬ 1701 + 1701 = (1048576 : ℕ)) hsum
