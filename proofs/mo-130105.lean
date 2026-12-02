import OMAStatements.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  classical
  intro n x y h
  obtain ⟨j, hj, heq⟩ := h
  have hs : (∑ i ∈ (Finset.univ.erase j), x i) =
      ∑ i ∈ (Finset.univ.erase j), y i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact heq i (Finset.mem_erase.mp hi).1
  have hx := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
    x (Finset.mem_univ j)
  have hy := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
    y (Finset.mem_univ j)
  rcases hj with hj | hj <;> omega