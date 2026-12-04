import OMAStatements.S_mse_305424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_305424.main := by
  intro h
  have hanti : Antitone (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := fun a b hab =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  obtain ⟨L, hL⟩ := hanti.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M, hM⟩ := h (fun n => (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1))) ⟨L, hL⟩
  have hs : (fun N => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1)))) =
      fun N => ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) := by
    funext N
    apply Finset.sum_congr rfl
    intro n _
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hs] at hM
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop M hM
