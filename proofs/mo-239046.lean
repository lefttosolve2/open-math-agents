import OMAStatements.S_mo_239046
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have e : ∀ r : ℝ, 0 < r → (2 * Real.sinh (r / 2) / Real.sinh r) ^ 4 = ((Real.cosh (r / 2))⁻¹) ^ 4 := by
    intro r hr
    have h2 : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
      rw [← Real.sinh_two_mul]; ring_nf
    have hs : 0 < Real.sinh (r / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hc : 0 < Real.cosh (r / 2) := Real.cosh_pos _
    rw [h2]
    congr 1
    field_simp
  have hc : Tendsto (fun r : ℝ => Real.cosh (r / 2)) atTop atTop := by
    have low : ∀ y : ℝ, (y + 1) / 2 ≤ Real.cosh y := by
      intro y
      rw [Real.cosh_eq]
      have := Real.add_one_le_exp y
      have := Real.exp_pos (-y)
      linarith
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨4 * b, fun a ha => ?_⟩
    have := low (a / 2)
    linarith
  have hlim : Tendsto (fun r : ℝ => ((Real.cosh (r / 2))⁻¹) ^ 4) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hc).pow 4
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (e r hr).symm
