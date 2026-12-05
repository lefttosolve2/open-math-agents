import OMAStatements.S_mo_265387
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hbdd
  ext v
  simp only [LinearMap.zero_apply]
  by_contra hfv
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp (hbdd Set.univ)
  let c : ℝ := (|C| + 1) / f v
  have hmem : f (c • v) ∈ f '' Set.univ := ⟨c • v, Set.mem_univ _, rfl⟩
  have hdist : dist (f (c • v)) 0 ≤ C := hC hmem
  rw [map_smul, smul_eq_mul] at hdist
  have hval : c * f v = |C| + 1 := by
    dsimp only [c]
    exact div_mul_cancel₀ _ hfv
  rw [hval, Real.dist_eq, sub_zero, abs_of_pos (by linarith [abs_nonneg C])] at hdist
  linarith [le_abs_self C]
