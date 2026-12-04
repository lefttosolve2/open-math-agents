import OMAStatements.S_arxiv_2212_11461
import Mathlib

/-!
With k = d - 3, sin ^ (k + 1) / (k + 1) is an antiderivative of cos * sin ^ k, and sin vanishes
at 0 and π, so the first integral is 0. The second integral is then minus the integral of
cos ^ 2 * sin ^ k, which is nonnegative on [0, π] and positive on (π/6, π/3).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11461.main := by
  intro d _
  generalize d - 3 = k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ θ ∈ Set.uIcc 0 Real.pi, HasDerivAt (fun t => Real.sin t ^ (k + 1) / ((k : ℝ) + 1))
      (Real.cos θ * Real.sin θ ^ k) θ := by
    intro θ _
    refine (((Real.hasDerivAt_sin θ).fun_pow (k + 1)).div_const ((k : ℝ) + 1)).congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.cast_succ, div_eq_iff hk]
    ring
  have hc1 : Continuous (fun θ : ℝ => Real.cos θ * Real.sin θ ^ k) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ => Real.cos θ ^ 2 * Real.sin θ ^ k) := by fun_prop
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ k) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable _ _),
      Real.sin_pi, Real.sin_zero, sub_self]
  refine ⟨h1, ?_⟩
  have heq : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ k * (1 - Real.cos θ))
      = (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ k)
        - ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ k := by
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    congr 1
    funext θ
    ring
  rw [heq, h1, zero_sub, neg_lt_zero]
  have hpi := Real.pi_pos
  have hnn : ∀ u ∈ Set.Icc 0 Real.pi, 0 ≤ Real.cos u ^ 2 * Real.sin u ^ k := fun u hu =>
    mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2) _)
  have s1 := intervalIntegral.integral_add_adjacent_intervals
    (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 6)) (hc2.intervalIntegrable (Real.pi / 6) (Real.pi / 3))
  have s2 := intervalIntegral.integral_add_adjacent_intervals
    (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 3)) (hc2.intervalIntegrable (Real.pi / 3) Real.pi)
  have n1 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi / 6, Real.cos θ ^ 2 * Real.sin θ ^ k :=
    intervalIntegral.integral_nonneg (by linarith) fun u hu =>
      hnn u ⟨hu.1, by linarith [hu.2]⟩
  have n2 : 0 ≤ ∫ θ in Real.pi / 3..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ k :=
    intervalIntegral.integral_nonneg (by linarith) fun u hu =>
      hnn u ⟨by linarith [hu.1], hu.2⟩
  have p : 0 < ∫ θ in Real.pi / 6..Real.pi / 3, Real.cos θ ^ 2 * Real.sin θ ^ k := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc2.intervalIntegrable _ _)
      (fun u hu => ?_) (by linarith)
    have hcos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsin : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
    exact mul_pos (pow_pos hcos 2) (pow_pos hsin k)
  linarith
