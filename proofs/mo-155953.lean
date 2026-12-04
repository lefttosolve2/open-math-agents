import OMAStatements.S_mo_155953

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun n hn => Nat.not_lt_of_ge (Nat.le_of_lt_succ hn)⟩
  · have h : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h
