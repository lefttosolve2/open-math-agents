import OMAStatements.S_mo_431828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hκ ht
  have hκ0 : 0 < κ := lt_of_lt_of_le hε hκ
  have hpos : 0 < 1 + t * κ := by nlinarith
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => 1 + s * κ) κ t := by
      simpa using ((hasDerivAt_id t).mul_const κ).const_add 1
    have h2 := (hasDerivAt_const t κ).div h1 hpos.ne'
    have h3 : HasDerivAt (fun s : ℝ => κ / (1 + s * κ)) ((0 * (1 + t * κ) - κ * κ) / (1 + t * κ) ^ 2) t := h2
    have hv : (0 * (1 + t * κ) - κ * κ) / (1 + t * κ) ^ 2 = -(κ / (1 + t * κ)) ^ 2 := by
      rw [div_pow]; ring
    rw [hv] at h3
    exact h3
  · unfold OMA.S_mo_431828.parallel
    have hd : 0 < t + 1 / ε := by positivity
    rw [show κ / (1 + t * κ) = (t + 1 / κ)⁻¹ by field_simp; ring]
    apply inv_anti₀ (by positivity)
    have : 1 / κ ≤ 1 / ε := one_div_le_one_div_of_le hε hκ
    linarith
