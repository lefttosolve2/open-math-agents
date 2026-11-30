import OMAStatements.S_mo_235223

-- Problem: probability that n random points of the unit ball have diameter < 1 (MathOverflow 235223)
-- Upstream: statements/mo-235223.lean (declaration OMA.S_mo_235223.main)
-- The product of the balls of radius 1/2 lies in the configuration set; then scale the ball.

namespace OMA.P235223

open MeasureTheory OMA.S_mo_235223

theorem pi_sub (n d : ℕ) :
    Set.univ.pi (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ⊆
      config n d := by
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff] at hx
  refine ⟨fun i => by linarith [hx i], fun i j => ?_⟩
  calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add (hx i) (hx j)
    _ = 1 := by norm_num

theorem part1 (n d : ℕ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤ volume (config n d) := by
  calc volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n
      = volume (Set.univ.pi
          (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) := by
        rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ volume (config n d) := measure_mono (pi_sub n d)

theorem ball_half (d : ℕ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      (1 / 2 : ENNReal) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.addHaar_ball_of_pos _ _ (by norm_num : (0 : ℝ) < 1 / 2), finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow (by norm_num)]
  congr 2
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

end OMA.P235223

open OMA.P235223 in
theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  refine ⟨part1 n d, ?_⟩
  have h := part1 n d
  rw [ball_half, mul_pow, ← pow_mul, mul_comm d n] at h
  exact h
