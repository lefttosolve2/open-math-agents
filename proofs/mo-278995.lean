import OMAStatements.S_mo_278995

open OMA.S_mo_278995

theorem OMA.solution : type_of% @OMA.S_mo_278995.main := by
  intro K _ V _ _ d curv h
  refine ⟨?_, ?_, ?_⟩
  · intro k x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [h k, LinearMap.comp_apply] at hx
    rw [h (k+1), LinearMap.comp_apply, hx, map_zero]
  · intro k x hx
    rw [LinearMap.mem_ker, h k, LinearMap.comp_apply] at hx
    exact hx
  · intro S _ hS k x hx
    rw [LinearMap.mem_ker, h k, LinearMap.comp_apply]
    exact hS k x hx
