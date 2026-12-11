import OMAStatements.S_mse_2744071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2744071.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hs2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hαsq : Real.sqrt (2 + Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hαpos : 0 < Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_pos.mpr (by positivity)
  have hβ : Real.sqrt (2 - Real.sqrt 2) = (Real.sqrt (2 + Real.sqrt 2) ^ 2 - 2) / Real.sqrt (2 + Real.sqrt 2) := by
    rw [eq_div_iff hαpos.ne', hαsq,
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 - Real.sqrt 2 by linarith) (2 + Real.sqrt 2),
      show (2 - Real.sqrt 2) * (2 + Real.sqrt 2) = (2 : ℝ) by linear_combination -hs2]
    ring
  rw [hβ]
  have hmem : Real.sqrt (2 + Real.sqrt 2) ∈ IntermediateField.adjoin ℚ {Real.sqrt (2 + Real.sqrt 2)} :=
    IntermediateField.subset_adjoin ℚ {Real.sqrt (2 + Real.sqrt 2)} (Set.mem_singleton _)
  have h2 : (2 : ℝ) ∈ IntermediateField.adjoin ℚ {Real.sqrt (2 + Real.sqrt 2)} := by
    have := IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {Real.sqrt (2 + Real.sqrt 2)}) (2 : ℚ)
    simpa using this
  exact div_mem (sub_mem (pow_mem hmem 2) h2) hmem
