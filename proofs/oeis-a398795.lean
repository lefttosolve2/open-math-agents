import OMAStatements.S_oeis_a398795

open OMA.S_oeis_a398795

theorem OMA.solution : type_of% @OMA.S_oeis_a398795.main := by
  constructor
  · intro q x y h
    have he : meanChange q x y = ((1 + (q : ℚ))/4) * (y-x) := by
      simp [meanChange, branch]
      ring
    refine ⟨he, ?_⟩
    rw [he]
    constructor
    · intro he'
      have hh : ((1 + (q : ℚ)) / 4 - 1) * (y-x) = 0 := by linarith
      have hq := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr h.symm)
      have : (q : ℚ) = 3 := by linarith
      exact_mod_cast this
    · rintro rfl
      norm_num
  · exact ⟨4, by decide +kernel⟩
