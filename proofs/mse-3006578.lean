import OMAStatements.S_mse_3006578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3006578.main := by
  intro u hs _
  have h2 := hs.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine (summable_nat_add_iff N).mp ?_
  have hg : Summable (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ (n + N + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) (N + 1)).mpr
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hg
  · have hu := hN (n + N) (by omega)
    have hlt : u (n + N + 1) < 1 / 2 := by nlinarith [sq_nonneg (u (n + N + 1))]
    have h3 : 0 < (1 / 3 : ℝ) ^ (n + N + 1) := by positivity
    apply div_nonneg (by positivity)
    linarith
  · have hu := hN (n + N) (by omega)
    have hlt : u (n + N + 1) < 1 / 2 := by nlinarith [sq_nonneg (u (n + N + 1))]
    have h3 : 0 < (1 / 3 : ℝ) ^ (n + N + 1) := by positivity
    have hD : 1 / 2 ≤ 1 + (1 / 3 : ℝ) ^ (n + N + 1) - u (n + N + 1) := by linarith
    rw [div_le_iff₀ (by linarith)]
    have h4 : 0 ≤ (1 / 2 : ℝ) ^ (n + N + 1) := by positivity
    nlinarith
