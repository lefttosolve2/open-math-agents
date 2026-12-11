import OMAStatements.S_mo_415175
import Mathlib

/-!
Taking `x = √s - s` the two arguments of `Φ` are `1` and `2`, so a bound `θ` would satisfy
`Φ 2 - Φ 1 ≤ θ s` for every `s > 0`. The left side is the integral of the positive continuous
density over `[1, 2]`, hence positive, while `θ s → θ 0 = 0` as `s → 0`: contradiction.
-/

open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_415175.main := by
  rintro ⟨θ, hθ, hθ0, hb⟩
  have hdpos : ∀ u, 0 < OMA.S_mo_415175.density u := fun u =>
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hdc : Continuous OMA.S_mo_415175.density := by
    have h1 : Continuous fun u : ℝ => -u ^ 2 / 2 :=
      ((continuous_id.pow 2).neg).div_const 2
    exact (Real.continuous_exp.comp h1).div_const _
  have hδ : 0 < OMA.S_mo_415175.Φ 2 - OMA.S_mo_415175.Φ 1 := by
    have e : OMA.S_mo_415175.Φ 2 - OMA.S_mo_415175.Φ 1
        = ∫ u in (1 : ℝ)..2, OMA.S_mo_415175.density u := by
      unfold OMA.S_mo_415175.Φ
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (hdc.intervalIntegrable _ _) (hdc.intervalIntegrable _ _)]
    rw [e]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hdc.intervalIntegrable _ _)
      (fun x _ => hdpos x) (by norm_num)
  obtain ⟨η, hη, hη2⟩ := Metric.continuousAt_iff.mp (hθ.continuousAt (x := 0)) _ hδ
  have hη' : (0 : ℝ) < η / 2 := by positivity
  obtain ⟨s, hsη⟩ : ∃ s : ℝ≥0, (s : ℝ) = η / 2 := ⟨⟨η / 2, hη'.le⟩, rfl⟩
  have hs : 0 < s := NNReal.coe_pos.mp (by rw [hsη]; exact hη')
  have hd : dist s 0 < η := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, hsη, abs_of_pos hη']
    linarith
  have h1 := hη2 hd
  rw [hθ0, NNReal.dist_eq, NNReal.coe_zero, sub_zero] at h1
  have h2 := hb s hs (Real.sqrt (s : ℝ) - s)
  have hsq : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hs)).ne'
  have a1 : (Real.sqrt (s : ℝ) - s + s) / Real.sqrt (s : ℝ) = 1 := by
    rw [sub_add_cancel]
    exact div_self hsq
  have a2 : 2 * (Real.sqrt (s : ℝ) - s + s) / Real.sqrt (s : ℝ) = 2 := by
    rw [sub_add_cancel]
    exact mul_div_cancel_right₀ 2 hsq
  rw [a1, a2] at h2
  have h3 := le_abs_self (θ s : ℝ)
  have h4 : |OMA.S_mo_415175.Φ 1 - OMA.S_mo_415175.Φ 2|
      = OMA.S_mo_415175.Φ 2 - OMA.S_mo_415175.Φ 1 := by
    rw [abs_sub_comm]
    exact abs_of_pos hδ
  rw [h4] at h2
  linarith
