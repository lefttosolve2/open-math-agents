import OMAStatements.S_mse_1638349
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1638349.main := by
  intro a ⟨L, hL⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hL)
  have hb : ∀ N, ‖∑ n ∈ Finset.range N, ((n : ℝ) + 1) * a (n + 1)‖ ≤ C := fun N => hC _ ⟨N, rfl⟩
  have hanti : Antitone (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := fun x y hxy =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hxy 1)
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded tendsto_one_div_add_atTop_nhds_zero_nat hb
  refine cauchySeq_tendsto_of_complete ?_
  convert hc using 1
  funext N
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul, one_div, ← mul_assoc, inv_mul_cancel₀ (by positivity : ((i : ℝ) + 1) ≠ 0), one_mul]
