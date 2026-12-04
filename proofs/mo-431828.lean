import OMAStatements.S_mo_431828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hκ ht
  have hκpos : 0 < κ := lt_of_lt_of_le hε hκ
  have hpos : 0 < 1 + t * κ := by positivity
  have hne : 1 + t * κ ≠ 0 := ne_of_gt hpos
  refine ⟨?_, ?_⟩
  · show HasDerivAt (fun s : ℝ => κ / (1 + s * κ)) (-(κ / (1 + t * κ)) ^ 2) t
    have hden : HasDerivAt (fun s : ℝ => 1 + s * κ) κ t := by
      simpa using ((hasDerivAt_id t).mul_const κ).const_add 1
    have h := (hasDerivAt_const t κ).div hden hne
    refine h.congr_deriv ?_
    field_simp
    ring
  · show (t + 1 / ε)⁻¹ ≤ κ / (1 + t * κ)
    have hpos2 : 0 < t + 1 / ε := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hpos2 hpos]
    have h1 : 1 ≤ κ / ε := (one_le_div hε).mpr hκ
    have h2 : κ * (t + 1 / ε) = κ * t + κ / ε := by ring
    rw [h2]
    linarith
