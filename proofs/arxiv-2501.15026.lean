import OMAStatements.S_arxiv_2501_15026
import Mathlib

namespace W5A
open MeasureTheory Metric Set

lemma radial (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∫ y in Ioi (0 : ℝ), y ^ n • (Iio R).indicator
      (fun r => OMA.S_arxiv_2501_15026.deflection (n + 1) R r) y =
    R ^ (n + 5) / (((n : ℝ) + 1) ^ 2 * (n + 3) ^ 2 * (n + 5)) := by
  have h1 : ∀ y, y ^ n • (Iio R).indicator
      (fun r => OMA.S_arxiv_2501_15026.deflection (n + 1) R r) y =
      (Iio R).indicator (fun r => r ^ n * OMA.S_arxiv_2501_15026.deflection (n + 1) R r) y := by
    intro y
    by_cases hy : y ∈ Iio R <;> simp [indicator, hy]
  simp_rw [h1]
  rw [setIntegral_indicator measurableSet_Iio]
  have h2 : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := Ioi_inter_Iio
  rw [h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  unfold OMA.S_arxiv_2501_15026.deflection
  have hc : (8 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2)) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun y =>
    (R ^ 4 * y ^ (n + 1) / (n + 1) - 2 * R ^ 2 * y ^ (n + 3) / (n + 3) + y ^ (n + 5) / (n + 5)) /
      (8 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2))
  have hF : ∀ y, HasDerivAt F (y ^ n * ((R ^ 2 - y ^ 2) ^ 2 /
      (8 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2)))) y := by
    intro y
    have := ((((hasDerivAt_pow (n + 1) y).const_mul (R ^ 4)).div_const ((n : ℝ) + 1)).sub
      (((hasDerivAt_pow (n + 3) y).const_mul (2 * R ^ 2)).div_const ((n : ℝ) + 3))).add
      ((hasDerivAt_pow (n + 5) y).div_const ((n : ℝ) + 5))
    have h3 := this.div_const (8 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2))
    refine h3.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)]
  · simp only [F]
    push_cast
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem solve : ∀ (n : ℕ) (R : ℝ), 0 < R →
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      OMA.S_arxiv_2501_15026.deflection (n + 1) R ‖x‖) =
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
      (R ^ (n + 5) / (((n : ℝ) + 1) ^ 2 * (n + 3) ^ 2 * (n + 5))) := by
  intro n R hR
  rw [← integral_indicator measurableSet_ball]
  have h1 : (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R).indicator
      (fun x => OMA.S_arxiv_2501_15026.deflection (n + 1) R ‖x‖) =
      fun x => (Iio R).indicator (fun r => OMA.S_arxiv_2501_15026.deflection (n + 1) R r) ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ < R
    · have : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by simpa using hx
      simp [indicator, this, hx]
    · have : x ∉ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by simpa using hx
      simp [indicator, this, hx]
  rw [h1, integral_fun_norm_addHaar, Measure.toSphere_real_apply_univ]
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  rw [radial n R hR, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

end W5A

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15026.main := W5A.solve
