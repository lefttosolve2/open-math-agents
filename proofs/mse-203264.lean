import OMAStatements.S_mse_203264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_203264.main := by
  have hc : Continuous (fun x : ℝ => x ^ 3 - 15 * x + 1) := by fun_prop
  have m1 : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 3 - 15 * x + 1) (-4)) ((fun x : ℝ => x ^ 3 - 15 * x + 1) 0) := by
    constructor <;> norm_num
  have m2 : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 3 - 15 * x + 1) 1) ((fun x : ℝ => x ^ 3 - 15 * x + 1) 0) := by
    constructor <;> norm_num
  have m3 : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 3 - 15 * x + 1) 1) ((fun x : ℝ => x ^ 3 - 15 * x + 1) 4) := by
    constructor <;> norm_num
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := intermediate_value_Ioo (show (-4 : ℝ) ≤ 0 by norm_num) hc.continuousOn m1
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn m2
  obtain ⟨c, ⟨hc1, hc2⟩, hcc⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 4 by norm_num) hc.continuousOn m3
  have ha' : a ^ 3 - 15 * a + 1 = 0 := ha
  have hb' : b ^ 3 - 15 * b + 1 = 0 := hb
  have hc' : c ^ 3 - 15 * c + 1 = 0 := hcc
  exact ⟨a, b, c, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
