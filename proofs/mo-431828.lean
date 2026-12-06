import OMAStatements.S_mo_431828

open OMA.S_mo_431828

/-- Proof of the Riccati derivative identity `k' = -k²` and the lower comparison bound
`(t + 1/ε)⁻¹ ≤ κ / (1 + tκ)` for `0 < ε ≤ κ` and `0 ≤ t`. -/
theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := lt_of_lt_of_le hε hεκ
  have hden : 0 < 1 + t * κ := by nlinarith
  have hden' : 1 + t * κ ≠ 0 := ne_of_gt hden
  constructor
  · have hid : HasDerivAt (fun s : ℝ => 1 + s * κ) (1 * κ) t :=
      ((hasDerivAt_id t).mul_const κ).const_add 1
    have hdiv : HasDerivAt (parallel κ)
        ((0 * (1 + t * κ) - κ * (1 * κ)) / (1 + t * κ) ^ 2) t :=
      (hasDerivAt_const t κ).div hid hden'
    have hder : (0 * (1 + t * κ) - κ * (1 * κ)) / (1 + t * κ) ^ 2 = -(parallel κ t) ^ 2 := by
      dsimp [parallel]
      field_simp
      ring
    rw [← hder]
    exact hdiv
  · have hεden : 0 < t + 1 / ε := by positivity
    dsimp [parallel]
    rw [← one_div, div_le_div_iff₀ hεden hden]
    have h1 : 1 ≤ κ * (1 / ε) := by
      have hmul : ε * (1 / ε) ≤ κ * (1 / ε) :=
        mul_le_mul_of_nonneg_right hεκ (by positivity)
      rwa [mul_one_div_cancel (ne_of_gt hε)] at hmul
    nlinarith
