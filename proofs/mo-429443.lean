import OMAStatements.S_mo_429443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  show (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace
        = (inferInstance : UniformSpace ℝ).toTopologicalSpace ∧
      UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ) ≠ (inferInstance : UniformSpace ℝ)
  refine ⟨?_, ?_⟩
  · exact Real.isOpenEmbedding_exp.isInducing.eq_induced.symm
  · intro h
    have huc : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ))
        (inferInstance : UniformSpace ℝ) Real.exp := uniformContinuous_comap
    rw [h] at huc
    have huc' : UniformContinuous Real.exp := huc
    rw [Metric.uniformContinuous_iff] at huc'
    obtain ⟨δ, hδ, H⟩ := huc' 1 one_pos
    have hd : dist (2 / δ) (2 / δ + δ / 2) < δ := by
      rw [Real.dist_eq]
      have e : (2 / δ) - (2 / δ + δ / 2) = -(δ / 2) := by ring
      rw [e, abs_neg, abs_of_pos (by positivity)]
      linarith
    have hlt := H hd
    rw [Real.dist_eq, abs_lt] at hlt
    have h1 : Real.exp (2 / δ + δ / 2) = Real.exp (2 / δ) * Real.exp (δ / 2) := Real.exp_add _ _
    have h2 := Real.add_one_le_exp (2 / δ)
    have h3 := Real.add_one_le_exp (δ / 2)
    have h4 : (2 / δ) * (δ / 2) = 1 := by field_simp
    have h5 : 0 < 2 / δ := by positivity
    have h6 : 0 < Real.exp (2 / δ) := Real.exp_pos _
    nlinarith [mul_nonneg h6.le (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (half_pos hδ).le]
