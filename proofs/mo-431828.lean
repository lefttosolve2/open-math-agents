import OMAStatements.S_mo_431828
import Mathlib

open OMA.S_mo_431828 in
theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hκ ht
  have hκ0 : 0 < κ := lt_of_lt_of_le hε hκ
  have hden : 0 < 1 + t * κ := by nlinarith
  constructor
  · have h1 : HasDerivAt (fun s => 1 + s * κ) κ t := by
      simpa using ((hasDerivAt_id' t).mul_const κ).const_add 1
    have h2 := (hasDerivAt_const t κ).div h1 hden.ne'
    unfold parallel
    refine h2.congr_deriv ?_
    field_simp
    ring
  · unfold parallel
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
    rw [div_le_iff₀ hκ0]
    have : 1 / ε * κ ≥ 1 := by rw [div_mul_eq_mul_div, one_mul, ge_iff_le, le_div_iff₀ hε]; linarith
    nlinarith
