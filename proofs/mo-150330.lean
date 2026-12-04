import OMAStatements.S_mo_150330

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hsq := sq_nonneg t
  have hden : 0 < 2 * t ^ 2 + 3 := by linarith only [hsq]
  have hpos : 0 < (t ^ 2 + 1) / (2 * t ^ 2 + 3) :=
    div_pos (by linarith only [hsq]) hden
  have hlt : (t ^ 2 + 1) / (2 * t ^ 2 + 3) < 1 :=
    (div_lt_one hden).2 (by linarith only [hsq])
  refine ⟨hpos, hlt, ?_⟩
  intro z hz
  rw [hz] at hpos hlt
  have hzpos : 0 < z := by exact_mod_cast hpos
  have hzlt : z < 1 := by exact_mod_cast hlt
  omega
