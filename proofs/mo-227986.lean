import OMAStatements.S_mo_227986

theorem OMA.solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  let t : ℝ := max C 0 + 1
  have hmax : max C 0 < t := lt_add_of_pos_right _ zero_lt_one
  have ht : 0 < t := lt_of_le_of_lt (le_max_right C 0) hmax
  have hCt : C < t := lt_of_le_of_lt (le_max_left C 0) hmax
  refine ⟨t, ht, (div_lt_iff₀ ht).2 ?_⟩
  simpa only [one_mul] using hCt
