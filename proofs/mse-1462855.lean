import OMAStatements.S_mse_1462855
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1462855.main := by
  refine ⟨fun n => (n : ℝ) + 1 / ((n : ℝ) + 1), fun n => (n : ℝ), ?_, ?_, ?_, ?_⟩
  · intro n
    show (n : ℝ) + 1 / ((n : ℝ) + 1) ≠ (n : ℝ)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    intro h
    linarith
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h1 : (n : ℝ) + 1 / ((n : ℝ) + 1) ≤ M := hM (Set.mem_range_self n)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h1 : (n : ℝ) ≤ M := hM (Set.mem_range_self n)
    linarith
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => ?_)
    show 1 / ((n : ℝ) + 1) = (n : ℝ) + 1 / ((n : ℝ) + 1) - n
    ring
