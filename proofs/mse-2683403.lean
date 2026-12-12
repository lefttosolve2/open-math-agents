import OMAStatements.S_mse_2683403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2683403.main := by
  have hmono : StrictMono (fun x : ℝ => 3 * x - 2 * Real.sin x + 7) := by
    intro x y hxy
    show 3 * x - 2 * Real.sin x + 7 < 3 * y - 2 * Real.sin y + 7
    have h := Real.abs_sin_sub_sin_le y x
    rw [abs_of_pos (sub_pos.mpr hxy)] at h
    have h' := le_abs_self (Real.sin y - Real.sin x)
    linarith
  have hcont : Continuous (fun x : ℝ => 3 * x - 2 * Real.sin x + 7) := by fun_prop
  obtain ⟨c, _, hfc⟩ : ∃ c ∈ Set.Icc (-5 : ℝ) 0, 3 * c - 2 * Real.sin c + 7 = 0 := by
    have hivt := intermediate_value_Icc (by norm_num : (-5 : ℝ) ≤ 0) hcont.continuousOn
    have h0 : (0 : ℝ) ∈ Set.Icc (3 * (-5) - 2 * Real.sin (-5) + 7) (3 * 0 - 2 * Real.sin 0 + 7) := by
      constructor
      · have := Real.neg_one_le_sin (-5)
        linarith
      · norm_num
    exact hivt h0
  refine ⟨c, hfc, fun y hy => hmono.injective ?_⟩
  show 3 * y - 2 * Real.sin y + 7 = 3 * c - 2 * Real.sin c + 7
  rw [hy, hfc]
