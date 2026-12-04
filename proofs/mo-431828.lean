import OMAStatements.S_mo_431828

namespace OMA.P_mo_431828
open OMA.S_mo_431828

theorem solution : ∀ ε κ t : ℝ, 0 < ε → ε ≤ κ → 0 ≤ t →
  HasDerivAt (parallel κ) (-(parallel κ t)^2) t ∧
  (t + 1/ε)⁻¹ ≤ parallel κ t := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := lt_of_lt_of_le hε hεκ
  have hden : 0 < 1 + t * κ := by nlinarith
  have hden0 : 1 + t * κ ≠ 0 := ne_of_gt hden
  constructor
  · have hd : HasDerivAt (fun s : ℝ => κ / (1 + s * κ))
        ((0 * (1 + t * κ) - κ * (0 + 1 * κ)) / (1 + t * κ) ^ 2) t :=
      (hasDerivAt_const t κ).div
        ((hasDerivAt_const t 1).add ((hasDerivAt_id t).mul_const κ)) hden0
    exact hd.congr_deriv (by dsimp only [parallel]; field_simp [hden0]; ring)
  · dsimp only [parallel]
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hdenε : 0 < t + 1 / ε := by positivity
    rw [inv_le_comm₀ hdenε (div_pos hκ hden)]
    rw [inv_div]
    have : (1 + t * κ) / κ = t + 1 / κ := by field_simp [ne_of_gt hκ]; ring
    rw [this]
    have hinv : 1 / κ ≤ 1 / ε := one_div_le_one_div_of_le hε hεκ
    linarith

end OMA.P_mo_431828

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := OMA.P_mo_431828.solution
