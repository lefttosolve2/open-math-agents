import OMAStatements.S_mse_2486790
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2486790.main := by
  intro hc
  have hpos : ∀ n : ℕ, 0 < Real.pi / 2 + n * (2 * Real.pi) := fun n => by positivity
  have hx : Filter.Tendsto (fun n : ℕ => 1 / (Real.pi / 2 + n * (2 * Real.pi))) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (one_div_pos.mpr (hpos n)).le) (fun n => ?_)
    have hpi := Real.pi_gt_three
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_div_iff₀ (hpos n) (by positivity)]
    nlinarith
  have h2 := (hc.tendsto 0).comp hx
  have h3 : ∀ n : ℕ, ((fun x : ℝ => if x = 0 then 0 else Real.sin (1 / x)) ∘ (fun n : ℕ => 1 / (Real.pi / 2 + n * (2 * Real.pi)))) n = 1 := by
    intro n
    show (if 1 / (Real.pi / 2 + n * (2 * Real.pi)) = 0 then 0 else Real.sin (1 / (1 / (Real.pi / 2 + n * (2 * Real.pi))))) = 1
    rw [if_neg (one_div_ne_zero (hpos n).ne'), one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have h4 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds ((fun x : ℝ => if x = 0 then 0 else Real.sin (1 / x)) 0)) := h2.congr h3
  have h5 := tendsto_nhds_unique h4 tendsto_const_nhds
  simp at h5
