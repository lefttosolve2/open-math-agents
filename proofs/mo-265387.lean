import OMAStatements.S_mo_265387
import Mathlib

-- The image of `univ` is bounded, but if `f v ≠ 0` then `f (((C + 1) / f v) • v) = C + 1`.

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  ext v
  by_contra hv
  simp only [LinearMap.zero_apply] at hv
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 (h Set.univ)
  have h1 := hC (f (((|C| + 1) / f v) • v)) ⟨_, Set.mem_univ _, rfl⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at h1
  linarith [le_abs_self C]
