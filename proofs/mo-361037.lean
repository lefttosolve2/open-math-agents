import OMAStatements.S_mo_361037

open MeasureTheory Set Filter

private theorem reweight {S : Set ℝ} (hS : MeasurableSet S)
    (f u v r : ℝ → ℝ)
    (hr : ∀ s ∈ S, u s * r s = v s)
    (hC : (∫ s in S, f s * u s) ≠ 0)
    (s : ℝ) (hs : s ∈ S) :
    f s * v s / (∫ x in S, f x * v x) =
      (f s * u s / (∫ x in S, f x * u x) * r s) /
        (∫ x in S, f x * u x / (∫ z in S, f z * u z) * r x) := by
  let c := ∫ x in S, f x * u x
  have h (x : ℝ) (hx : x ∈ S) :
      f x * u x / c * r x = (f x * v x) / c := by
    rw [div_mul_eq_mul_div, mul_assoc, hr x hx]
  have hi : (∫ x in S, f x * u x / c * r x) = (∫ x in S, f x * v x) / c := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact h x hx
  change _ = (f s * u s / c * r s) / _
  rw [h s hs, hi, div_div_div_cancel_right₀ hC]

theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  dsimp only
  intro f
  constructor
  · intro l k _ hc s hs
    apply reweight measurableSet_Ioo _ _ _ _ _ hc s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    simp only [pow_one]
    field_simp
  · intro n k _ _ hc s hs
    apply reweight measurableSet_Ioo _ _ _ _ _ hc s hs
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    simp only [pow_one]
    field_simp
