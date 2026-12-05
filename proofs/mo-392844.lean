import OMAStatements.S_mo_392844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ e
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x₀, hx₀⟩ := hq (f 1)
    refine ⟨ContinuousLinearMap.toSpanSingleton R x₀, fun m => ?_⟩
    rw [ContinuousLinearMap.toSpanSingleton_apply, map_smul, hx₀, ← map_smul, smul_eq_mul, mul_one]
  · intro h
    haveI := h d hd.ne'
    have h1 : e.symm 1 = e.symm 0 := Subsingleton.elim _ _
    exact one_ne_zero (e.symm.injective h1)
