import OMAStatements.S_mse_989566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_989566.main := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2 - 3 * x + 7) (Set.Icc 1 2) :=
    (by fun_prop : Continuous fun x : ℝ => x ^ 3 - 3 * x ^ 2 - 3 * x + 7).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 - 3 * x + 7) 2) ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 - 3 * x + 7) 1) := by
    constructor <;> norm_num
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hc hmem
  exact ⟨x, by linarith [hx.1], hx0⟩
