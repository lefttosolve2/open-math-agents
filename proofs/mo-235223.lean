import OMAStatements.S_mo_235223
import Mathlib

namespace OMA.S_mo_235223

open MeasureTheory
open scoped Pointwise

private theorem w_main :
    ∀ n d : ℕ,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤ volume (config n d) ∧
        (1 / 2 : ENNReal) ^ (n * d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ n ≤
          volume (config n d) := by
  intro n d
  have hsub : Set.univ.pi (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ⊆
      config n d := by
    intro x hx
    have hxi : ∀ i : Fin n, ‖x i‖ < 1 / 2 := by
      intro i
      simpa [Metric.mem_ball, dist_zero_right] using hx i (Set.mem_univ i)
    refine ⟨fun i => by linarith [hxi i], fun i j => ?_⟩
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le (x i) (x j)
      _ < 1 / 2 + 1 / 2 := add_lt_add (hxi i) (hxi j)
      _ = 1 := by norm_num
  have hpi : volume (Set.univ.pi (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n := by
    rw [volume_pi_pi]
    simp
  have h1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤ volume (config n d) := by
    rw [← hpi]
    exact measure_mono hsub
  refine ⟨h1, le_trans ?_ h1⟩
  have hsmul : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) =
      (1 / 2 : ℝ) • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [smul_ball (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    simp [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hsmul, Measure.addHaar_smul, Module.finrank_euclideanSpace_fin,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ d),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [mul_pow, ← pow_mul, mul_comm d n]

end OMA.S_mo_235223

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := OMA.S_mo_235223.w_main
