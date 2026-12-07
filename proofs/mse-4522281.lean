import OMAStatements.S_mse_4522281
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4522281.main := by
  intro y
  have hpi := Real.pi_gt_three
  have hN : |y| ≤ (⌈|y|⌉₊ : ℝ) := Nat.le_ceil _
  have hN0 : (0 : ℝ) ≤ (⌈|y|⌉₊ : ℝ) := Nat.cast_nonneg _
  have h2 : (⌈|y|⌉₊ : ℝ) ≤ (⌈|y|⌉₊ : ℝ) * (2 * Real.pi) := by nlinarith
  set a : ℝ := Real.pi / 2 + (⌈|y|⌉₊ : ℝ) * (2 * Real.pi) with ha
  have hsa : Real.sin a = 1 := by rw [ha, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsb : Real.sin (a + Real.pi) = -1 := by rw [Real.sin_add_pi, hsa]
  have hay : |y| ≤ a := by rw [ha]; linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have hy1 := le_abs_self y
  have hy2 := neg_abs_le y
  have hc : Continuous (fun x : ℝ => x * Real.sin x) := by fun_prop
  have hmem : y ∈ Set.Icc ((a + Real.pi) * Real.sin (a + Real.pi)) (a * Real.sin a) := by
    rw [hsa, hsb]
    constructor <;> linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (show a ≤ a + Real.pi by linarith) hc.continuousOn hmem
  exact ⟨x, by linarith [hx.1], hfx⟩
