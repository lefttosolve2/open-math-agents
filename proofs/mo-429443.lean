import OMAStatements.S_mo_429443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  show (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace =
      (inferInstance : UniformSpace ℝ).toTopologicalSpace ∧
      UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ) ≠ (inferInstance : UniformSpace ℝ)
  refine ⟨?_, ?_⟩
  · rw [UniformSpace.toTopologicalSpace_comap]
    exact Real.isOpenEmbedding_exp.isEmbedding.eq_induced.symm
  · intro h
    have hu : UniformContinuous Real.exp := by
      rw [uniformContinuous_iff]; exact h.ge
    rw [Metric.uniformContinuous_iff] at hu
    obtain ⟨δ, hδ, hd⟩ := hu 1 one_pos
    have hx : Real.exp (Real.log (2 / δ)) = 2 / δ := Real.exp_log (by positivity)
    have := hd (a := Real.log (2 / δ) + δ / 2) (b := Real.log (2 / δ)) (by
      rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq, Real.exp_add, hx, abs_of_pos] at this
    · have h1 := Real.add_one_le_exp (δ / 2)
      have h2 : 2 / δ * (δ / 2) = 1 := by field_simp
      nlinarith [div_pos two_pos hδ]
    · have := Real.add_one_lt_exp (show δ / 2 ≠ 0 by positivity)
      have : 0 < 2 / δ := by positivity
      nlinarith
