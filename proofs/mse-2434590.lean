import OMAStatements.S_mse_2434590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2434590.main := by
  intro a q hM hq
  obtain ⟨M, hM⟩ := hM
  have hg : Summable (fun k : ℕ => M * |q| ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left (M * |q|)).congr (fun k => by ring)
  have hs : Summable (fun k : ℕ => a (k + 1) * q ^ (k + 1)) := by
    refine Summable.of_norm_bounded hg (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  exact ⟨_, hs.hasSum.tendsto_sum_nat⟩
