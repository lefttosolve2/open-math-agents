import OMAStatements.S_mo_211449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211449.main := by
  intro F _ n C K _ _ _ _ _ _ dC dK _ _ D
  refine ⟨?_, ?_⟩
  · intro f
    rw [LinearMap.mem_ker]
    constructor
    · intro h i
      have h' : (dK i).comp (f i.succ) - (f i.castSucc).comp (dC i) = 0 := congrFun h i
      exact sub_eq_zero.mp h'
    · intro h
      funext i
      show (dK i).comp (f i.succ) - (f i.castSucc).comp (dC i) = 0
      exact sub_eq_zero.mpr (h i)
  · have h := LinearMap.finrank_range_add_finrank_ker D
    rw [Module.finrank_pi_fintype] at h
    simp only [Module.finrank_linearMap] at h
    omega
