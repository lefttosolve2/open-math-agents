import OMAStatements.S_arxiv_2604_17599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_17599.main := by
  intro p q hp hq hpq
  have h := InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle p q
  rw [hp, hq] at h
  set θ := InnerProductGeometry.angle p q
  have hθ : θ ≠ 0 := by
    intro h0
    rw [InnerProductGeometry.angle_eq_zero_iff] at h0
    obtain ⟨hp0, r, hr, rfl⟩ := h0
    rw [norm_smul, hp, Real.norm_of_nonneg hr.le] at hq
    apply hpq; rw [show r = 1 by linarith, one_smul]
  have hc := Real.one_sub_sq_div_two_lt_cos hθ
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg p q
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (p - q)]
