import OMAStatements.S_mo_150330

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hd : 0 < 2 * t ^ 2 + 3 := by positivity
  have hlo : 0 < (t^2+1)/(2*t^2+3) := div_pos (by positivity) hd
  have hhi : (t^2+1)/(2*t^2+3) < 1 :=
    (div_lt_one hd).mpr (by nlinarith [sq_nonneg t])
  refine ⟨hlo, hhi, fun z hz => ?_⟩
  rw [hz] at hlo hhi
  have hlow : (0 : ℤ) < z := by exact_mod_cast hlo
  have hhigh : z < (1 : ℤ) := by exact_mod_cast hhi
  omega
