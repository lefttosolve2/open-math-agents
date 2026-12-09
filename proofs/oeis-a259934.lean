import OMAStatements.S_oeis_a259934

open OMA.S_oeis_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a _ h k hap
  have h1 := h (k + 1) (by omega)
  have h2 := h (k + 2) (by omega)
  have e1 : k + 1 - 1 = k := by omega
  have e2 : k + 2 - 1 = k + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have hd : d (a (k + 2)) = d (a (k + 1)) := by omega
  have ha : a (k + 1) + d (a (k + 1)) = a (k + 2) := by omega
  rw [ha, hd]
