import OMAStatements.S_mo_431828
import Mathlib

open OMA.S_mo_431828

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hκ ht
  have hκpos : 0 < κ := lt_of_lt_of_le hε hκ
  have hden : 0 < 1 + t * κ := by positivity
  have hder : HasDerivAt (fun x : ℝ => 1 + x * κ) κ t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const κ) using 1 <;> first | rfl | (ext <;> rfl) | simp
  have hnum : HasDerivAt (fun _ : ℝ => κ) 0 t := hasDerivAt_const t κ
  constructor
  · have hq := hnum.div hder hden.ne'
    have hv : (0 * (1 + t * κ) - κ * κ) / (1 + t * κ)^2 = -(parallel κ t)^2 := by
      dsimp [parallel]
      field_simp [hden.ne']
      ring
    rw [hv] at hq
    change HasDerivAt (fun x : ℝ => κ / (1 + x * κ)) (-(κ / (1 + t * κ))^2) t
    exact hq
  · have hl : (t + 1 / ε)⁻¹ = ε / (1 + t * ε) := by
      field_simp [hε.ne']
      ring
    rw [hl]
    apply (div_le_div_iff₀ (by positivity) hden).2
    nlinarith
