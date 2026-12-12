import OMAStatements.S_mse_2764989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2764989.main := by
  have hid : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 2 → θ * Real.tan θ = θ / Real.tan θ - 2 * θ / Real.tan (2 * θ) := by
    intro θ h0 h1
    have hpi := Real.pi_gt_three
    have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith)
    have hc : 7 / 8 ≤ Real.cos θ := by
      have := Real.one_sub_sq_div_two_le_cos (x := θ)
      nlinarith
    have hs : Real.sin θ ≤ 1 / 2 := (Real.sin_le h0.le).trans h1
    have ht1 : Real.tan θ < 1 := by
      rw [Real.tan_eq_sin_div_cos, div_lt_one (by linarith)]
      linarith
    have h1t : 1 - Real.tan θ ^ 2 ≠ 0 := (by nlinarith : (0 : ℝ) < 1 - Real.tan θ ^ 2).ne'
    have ht0 := ht.ne'
    rw [Real.tan_two_mul]
    first
    | (field_simp; ring)
    | (field_simp; done)
  have g1 : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 n, 1 / (2 : ℝ) ^ r * Real.tan (1 / (2 : ℝ) ^ r) =
      1 / (2 : ℝ) ^ n / Real.tan (1 / (2 : ℝ) ^ n) - 1 / Real.tan 1 := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hp : (0 : ℝ) < 1 / 2 ^ (m + 1) := by positivity
      have hle : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ 2 ^ (m + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact one_div_le_one_div_of_le (by norm_num) h2
      rw [hid _ hp hle, show 2 * (1 / (2 : ℝ) ^ (m + 1)) = 1 / 2 ^ m by rw [pow_succ]; ring]
      ring
  have hz : Filter.Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hq : Filter.Tendsto (fun t : ℝ => Real.cos t / Real.sinc t) (nhds 0) (nhds 1) := by
    have h := (Real.continuous_cos.tendsto 0).div (Real.continuous_sinc.tendsto 0) (by rw [Real.sinc_zero]; norm_num)
    rw [Real.cos_zero, Real.sinc_zero, div_one] at h
    exact h
  have hg : Filter.Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n / Real.tan (1 / (2 : ℝ) ^ n)) Filter.atTop (nhds 1) := by
    refine (hq.comp hz).congr (fun n => ?_)
    have hne : (1 : ℝ) / 2 ^ n ≠ 0 := by positivity
    simp only [Function.comp]
    rw [Real.sinc_of_ne_zero hne, Real.tan_eq_sin_div_cos, div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  refine (hg.sub_const (1 / Real.tan 1)).congr (fun n => ?_)
  rw [g1 n]
