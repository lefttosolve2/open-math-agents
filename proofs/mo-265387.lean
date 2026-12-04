import OMAStatements.S_mo_265387
import Mathlib

-- The range of f is bounded by some C. If f v were nonzero, scaling v by
-- (|C| + 1) / f v would give a value |C| + 1 > C in the range.

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (h Set.univ)
  ext v
  rw [LinearMap.zero_apply]
  by_contra hv
  have h1 : f (((|C| + 1) / f v) • v) = |C| + 1 := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have h2 := hC _ ⟨((|C| + 1) / f v) • v, Set.mem_univ _, h1⟩
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
  linarith [le_abs_self C]
