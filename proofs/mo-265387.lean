import OMAStatements.S_mo_265387
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  ext v
  by_contra hv
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 (h Set.univ)
  have hC0 : 0 ≤ C := by
    have := hC ⟨0, Set.mem_univ _, map_zero f⟩
    simpa using this
  have hfv : f v ≠ 0 := hv
  have hmem : f (((C + 1) / f v) • v) ∈ f '' Set.univ := ⟨_, Set.mem_univ _, rfl⟩
  have := hC hmem
  rw [Metric.mem_closedBall, dist_zero_right, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv,
    Real.norm_eq_abs, abs_of_pos (by linarith)] at this
  linarith
