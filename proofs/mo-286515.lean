import OMAStatements.S_mo_286515
import Mathlib

open OMA.S_mo_286515 in
theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hc : ContinuousOn (F k) (Set.Icc 1 2) := by
      show ContinuousOn (fun x : ℝ => x ^ (k + 3) - 2 * x ^ (k + 2) + x - 1) _
      fun_prop
    have h0 : (0 : ℝ) ∈ Set.Ioo (F k 1) (F k 2) := by
      constructor
      · show (1 : ℝ) ^ (k + 3) - 2 * 1 ^ (k + 2) + 1 - 1 < 0
        norm_num
      · show (0 : ℝ) < 2 ^ (k + 3) - 2 * 2 ^ (k + 2) + 2 - 1
        have : (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
        linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc h0
    exact ⟨x, hx.1, hx.2, hfx⟩
  · have hc : ContinuousOn (G k) (Set.Icc 1 2) := by
      show ContinuousOn (fun x : ℝ => x ^ (k + 4) - 2 * x ^ (k + 3) + x ^ (k + 2) - 1) _
      fun_prop
    have h0 : (0 : ℝ) ∈ Set.Ioo (G k 1) (G k 2) := by
      constructor
      · show (1 : ℝ) ^ (k + 4) - 2 * 1 ^ (k + 3) + 1 ^ (k + 2) - 1 < 0
        norm_num
      · show (0 : ℝ) < 2 ^ (k + 4) - 2 * 2 ^ (k + 3) + 2 ^ (k + 2) - 1
        have e1 : (2 : ℝ) ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
        have e2 : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
        have e3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        linarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc h0
    exact ⟨x, hx.1, hx.2, hfx⟩
