import OMAStatements.S_mo_211449

open OMA.S_mo_211449 in
theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  intro F _ n C K _ _ _ _ _ _ dC dK _ _ D
  refine ⟨fun f => ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    constructor
    · intro h i
      have := congrFun h i
      exact sub_eq_zero.mp this
    · intro h
      funext i
      exact sub_eq_zero.mpr (h i)
  · have h := LinearMap.finrank_range_add_finrank_ker D
    rw [Module.finrank_pi_fintype] at h
    simp only [Module.finrank_linearMap] at h
    omega
