import OMAStatements.S_oeis_a206815

open OMA.S_oeis_a206815

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a206815.main) := by
  intro h
  have h35 : squareSolutions 35 = 8 := by decide +kernel
  have hbound := (h 35 (by decide)).1
  rw [h35] at hbound
  exact (by decide : 8 ∉ ({1,2,3} : Finset ℕ)) hbound
