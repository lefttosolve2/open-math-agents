import OMAStatements.S_arxiv_2103_15249
namespace OMA.X_arxiv_2103_15249
open Real

theorem cos_sq_integral (m : ℕ) :
    ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ m = (1 / ((m : ℝ) + 2)) * ∫ θ in (0)..π, sin θ ^ m := by
  have h1 : ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ m =
      (∫ θ in (0)..π, sin θ ^ m) - ∫ θ in (0)..π, sin θ ^ (m + 2) := by
    rw [← intervalIntegral.integral_sub]
    · congr 1; ext θ; rw [cos_sq']; ring
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [h1, integral_sin_pow]
  simp only [sin_zero, sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero, zero_div, zero_add]
  have : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem lower_pt (θ : ℝ) : cos θ ^ 2 ≤ (π / 2 - θ) ^ 2 := by
  have h := abs_sin_le_abs (x := π / 2 - θ)
  rw [sin_pi_div_two_sub] at h
  have := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  nlinarith [abs_nonneg (cos θ), abs_nonneg (π / 2 - θ), sq_abs (cos θ), sq_abs (π / 2 - θ),
    mul_self_le_mul_self (abs_nonneg _) h]

theorem upper_pt (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ π) : (π / 2 - θ) ^ 2 ≤ π ^ 2 / 4 * cos θ ^ 2 := by
  have hpi := pi_pos
  rcases le_total θ (π / 2) with h | h
  · have hj := mul_le_sin (x := π / 2 - θ) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub] at hj
    have hnn : 0 ≤ 2 / π * (π / 2 - θ) := by positivity
    have := mul_self_le_mul_self hnn hj
    have e : π ^ 2 / 4 * cos θ ^ 2 = (π / 2) ^ 2 * cos θ ^ 2 := by ring
    rw [e]
    have : (π / 2 - θ) = π / 2 * (2 / π * (π / 2 - θ)) := by field_simp
    rw [this, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  · have hj := mul_le_sin (x := θ - π / 2) (by linarith) (by linarith)
    have hs : sin (θ - π / 2) = - cos θ := by rw [sin_sub_pi_div_two]
    rw [hs] at hj
    have hnn : 0 ≤ 2 / π * (θ - π / 2) := by
      apply mul_nonneg (by positivity); linarith
    have := mul_self_le_mul_self hnn hj
    have : (π / 2 - θ) = -(π / 2 * (2 / π * (θ - π / 2))) := by field_simp; ring
    rw [this, neg_sq, mul_pow]
    have e : π ^ 2 / 4 * cos θ ^ 2 = (π / 2) ^ 2 * (-cos θ) ^ 2 := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith

end OMA.X_arxiv_2103_15249

open OMA.X_arxiv_2103_15249 Real in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249.main := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hm : m + 2 - 2 = m := by omega
  rw [hm]
  have hpi := pi_pos
  set Z := ∫ θ in (0)..π, sin θ ^ m with hZ
  have hZpos : 0 < Z := integral_sin_pow_pos m
  have hJ := cos_sq_integral m
  rw [← hZ] at hJ
  have hd' : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  rw [hd']
  have hint1 : IntervalIntegrable (fun θ => ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ m) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint2 : IntervalIntegrable (fun θ => 1 / (4 * π ^ 2) * (cos θ ^ 2 * sin θ ^ m)) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint3 : IntervalIntegrable (fun θ => 1 / 16 * (cos θ ^ 2 * sin θ ^ m)) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable; fun_prop
  have hlow : (1 / (4 * π ^ 2)) * (Z / ((m : ℝ) + 2)) ≤
      ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ m := by
    have : (1 / (4 * π ^ 2)) * (Z / ((m : ℝ) + 2)) =
        ∫ θ in (0)..π, 1 / (4 * π ^ 2) * (cos θ ^ 2 * sin θ ^ m) := by
      rw [intervalIntegral.integral_const_mul, hJ]; ring
    rw [this]
    refine intervalIntegral.integral_mono_on hpi.le hint2 hint1 (fun θ hθ => ?_)
    have hs : 0 ≤ sin θ ^ m := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) m
    have := lower_pt θ
    have e : ((π / 2 - θ) / (2 * π)) ^ 2 = 1 / (4 * π ^ 2) * (π / 2 - θ) ^ 2 := by
      field_simp; ring
    rw [e, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right this hs
  have hup : ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ m ≤
      (1 / 16) * (Z / ((m : ℝ) + 2)) := by
    have : (1 / 16) * (Z / ((m : ℝ) + 2)) =
        ∫ θ in (0)..π, 1 / 16 * (cos θ ^ 2 * sin θ ^ m) := by
      rw [intervalIntegral.integral_const_mul, hJ]; ring
    rw [this]
    refine intervalIntegral.integral_mono_on hpi.le hint1 hint3 (fun θ hθ => ?_)
    have hs : 0 ≤ sin θ ^ m := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) m
    have := upper_pt θ hθ.1 hθ.2
    have e : ((π / 2 - θ) / (2 * π)) ^ 2 = 1 / (4 * π ^ 2) * (π / 2 - θ) ^ 2 := by
      field_simp; ring
    rw [e]
    have h2 : 1 / (4 * π ^ 2) * (π / 2 - θ) ^ 2 ≤ 1 / 16 * cos θ ^ 2 := by
      have e2 : 1 / 16 * cos θ ^ 2 = 1 / (4 * π ^ 2) * (π ^ 2 / 4 * cos θ ^ 2) := by
        field_simp; ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 hs
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  constructor
  · have : 1 / (4 * π ^ 2 * ((m : ℝ) + 2)) = (1 / Z) * ((1 / (4 * π ^ 2)) * (Z / ((m : ℝ) + 2))) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  · have : 1 / (16 * ((m : ℝ) + 2)) = (1 / Z) * ((1 / 16) * (Z / ((m : ℝ) + 2))) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hup (by positivity)
