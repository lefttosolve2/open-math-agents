import OMAStatements.S_mo_459869

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  constructor
  · intro u v hu hv hp
    rw [div_le_iff₀ hp]
    constructor <;> intro h <;> linarith
  · constructor
    · rw [intervalIntegral.integral_div]
      have hh : (∫ v in (0:ℝ)..1, v) = 1/2 := by
        simpa using (intervalIntegral.integral_pow (a := (0:ℝ)) (b := 1) (n := 1))
      rw [hh]
      norm_num
    · norm_num