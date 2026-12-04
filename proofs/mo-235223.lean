import OMAStatements.S_mo_235223
import Mathlib

lemma OMA.aux_part1_mo_235223 (n d : ℕ) :
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n ≤
      MeasureTheory.volume (OMA.S_mo_235223.config n d) := by
  have hsub : Set.univ.pi (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ⊆
      OMA.S_mo_235223.config n d := by
    intro x hx
    rw [Set.mem_univ_pi] at hx
    have h : ∀ i, ‖x i‖ < 1 / 2 := fun i => mem_ball_zero_iff.mp (hx i)
    refine ⟨fun i => by linarith [h i], fun i j => ?_⟩
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ < 1 := by linarith [h i, h j]
  calc MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n
      = MeasureTheory.volume
          (Set.univ.pi (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) := by
        rw [MeasureTheory.volume_pi_pi]; simp
    _ ≤ _ := MeasureTheory.measure_mono hsub

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  refine ⟨OMA.aux_part1_mo_235223 n d, ?_⟩
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  have hball : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      (1 / 2 : ENNReal) ^ d * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume
      (0 : EuclideanSpace ℝ (Fin d)) (by norm_num : (0 : ℝ) < 1 / 2),
      finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by norm_num), hhalf]
  calc (1 / 2 : ENNReal) ^ (n * d) *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ n
      = MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n := by
        rw [hball, mul_pow, ← pow_mul, mul_comm d n]
    _ ≤ _ := OMA.aux_part1_mo_235223 n d
