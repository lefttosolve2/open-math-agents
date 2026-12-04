import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  obtain ⟨C, hC⟩ := (h Set.univ).exists_norm_le
  refine LinearMap.ext fun v => ?_
  by_contra hfv
  have hfv' : f v ≠ 0 := by simpa using hfv
  have key := hC (f (((|C| + 1) / f v) • v)) (Set.mem_image_of_mem f (Set.mem_univ _))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv', Real.norm_eq_abs,
    abs_of_pos (by positivity)] at key
  linarith [le_abs_self C]
