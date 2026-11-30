import OMAStatements.S_mo_438626
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

-- ρ₀ = (1 + √3)/2. The vertex (0, 2) is at distance 2 - ρ₀ = (3 - √3)/2 > 1/2 from the disk
-- of radius ρ₀, while the disk of radius 3/2 is within Hausdorff distance 1/2 of T: T lies in
-- the disk of radius 2 (p ↦ 3/4 p), and (2/3) q lies in the incircle, which is inside T.

namespace OMA.P438626

open OMA.S_mo_438626

theorem nsq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem rho0_eq : ρ₀ = (1 + Real.sqrt 3) / 2 := by
  rw [ρ₀, show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cot_eq_cos_div_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

theorem norm_le_two (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ T) : ‖p‖ ≤ 2 := by
  obtain ⟨ha, hb, hc⟩ := hp
  have h : p 0 ^ 2 + p 1 ^ 2 ≤ 4 := by
    have h1 : 0 ≤ p 1 + 1 := by linarith
    have h2 : 0 ≤ 2 - Real.sqrt 3 * p 0 - p 1 := by linarith
    have h3 : 0 ≤ 2 + Real.sqrt 3 * p 0 - p 1 := by linarith
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3, s3]
  have := nsq p
  nlinarith [norm_nonneg p]

theorem mem_T_of_norm_le_one (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ 1) : y ∈ T := by
  have h : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    rw [← nsq]; nlinarith [norm_nonneg y]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 + 1)]
  · nlinarith [sq_nonneg (y 0 - Real.sqrt 3 * y 1), s3, sq_nonneg (Real.sqrt 3 * y 0 + y 1 - 2)]
  · nlinarith [sq_nonneg (y 0 + Real.sqrt 3 * y 1), s3, sq_nonneg (-(Real.sqrt 3 * y 0) + y 1 - 2)]

theorem T_bdd : Bornology.IsBounded T :=
  (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
    fun p hp => by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_two p hp

theorem T_ne : T.Nonempty := ⟨0, mem_T_of_norm_le_one 0 (by simp)⟩

theorem upper : Metric.hausdorffDist T (Metric.closedBall 0 (3 / 2)) ≤ 1 / 2 := by
  refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) (fun p hp => ?_) (fun q hq => ?_)
  · have h2 := norm_le_two p hp
    refine ⟨(3 / 4 : ℝ) • p, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      linarith
    · rw [dist_eq_norm, show p - (3 / 4 : ℝ) • p = (1 / 4 : ℝ) • p by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
  · rw [Metric.mem_closedBall, dist_zero_right] at hq
    refine ⟨(2 / 3 : ℝ) • q, mem_T_of_norm_le_one _ ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith
    · rw [dist_eq_norm, show q - (2 / 3 : ℝ) • q = (1 / 3 : ℝ) • q by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      linarith

theorem lower : (3 - Real.sqrt 3) / 2 ≤ Metric.hausdorffDist T (Metric.closedBall 0 ρ₀) := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2 with hv
  have hv0 : v 0 = 0 := by simp [hv]
  have hv1 : v 1 = 2 := by simp [hv]
  have hvT : v ∈ T := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hv0, hv1] <;> norm_num
  have hvn : ‖v‖ = 2 := by
    have := nsq v
    rw [hv0, hv1] at this
    nlinarith [norm_nonneg v]
  have hr : 0 ≤ ρ₀ := by rw [rho0_eq]; linarith [s3pos]
  have hfin : Metric.hausdorffEDist T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) ≠ ⊤ :=
    Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded T_ne
      ⟨0, Metric.mem_closedBall_self hr⟩ T_bdd Metric.isBounded_closedBall
  refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hvT hfin)
  rw [Metric.le_infDist ⟨0, Metric.mem_closedBall_self hr⟩]
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, rho0_eq] at hy
  have := norm_sub_norm_le v y
  rw [dist_eq_norm]
  linarith

end OMA.P438626

open OMA.S_mo_438626 OMA.P438626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438626.main) := by
  intro h
  have h1 := h (3 / 2) (by norm_num)
  have h2 := upper
  have h3 := lower
  have h4 : Real.sqrt 3 < 2 := by nlinarith [s3, s3pos]
  linarith
