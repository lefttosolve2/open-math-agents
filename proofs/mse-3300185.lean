import OMAStatements.S_mse_3300185
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3300185.main := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ico]
  constructor
  · rintro ⟨n, h0, h1⟩
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
    exact ⟨n, h0, by linarith⟩
