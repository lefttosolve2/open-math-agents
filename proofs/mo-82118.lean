import OMAStatements.S_mo_82118

open MeasureTheory Finset OMA.S_mo_82118
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A
  dsimp only
  have hb (m : ℕ) : |response second r γ m| ≤ 1 := by
    by_cases hm : m = 0
    · simp [response, hm]
    let z := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)
    let w := (m : ℝ) / ((m : ℝ) + 1)
    have hz₀ : 0 < z := Real.exp_pos _
    have hz₁ : z ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      change -((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ ≤ 0
      have hx : (1 : ℝ) ≤ 2 ^ (((m : ℝ) + 1) / m * r) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hx)) hγ.le
    have hw₀ : 0 ≤ w := by dsimp [w]; positivity
    have hw₁ : w ≤ 1 := by
      dsimp only [w]
      apply (div_le_one (by positivity)).mpr
      linarith
    have hm' : m - 1 + 1 = m := by omega
    have hd₀ : 0 ≤ z^(m-1) - z^m := by
      apply sub_nonneg.mpr
      conv_lhs => rw [← hm', pow_succ]
      simpa using (mul_le_mul_of_nonneg_left hz₁ (pow_nonneg hz₀.le (m-1)))
    have hd₁ : z^(m-1) - z^m ≤ 1 :=
      (sub_le_self _ (pow_nonneg hz₀.le m)).trans (pow_le_one₀ hz₀.le hz₁)
    have hb' (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : |w*x| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hw₀ hx₀)]
      exact (mul_le_of_le_one_left hx₀ hw₁).trans hx₁
    rw [response, if_neg hm]
    cases second
    · exact hb' z hz₀.le hz₁
    · exact hb' _ hd₀ hd₁
  let t (m : Fin (n+1)) := weight n p hp m * response second r γ m
  have he : (∫ m : Fin (n+1), response second r γ m ∂(PMF.binomial p hp n).toMeasure) =
      ∑ m, t m := by
    rw [PMF.integral_eq_sum]
    simp only [smul_eq_mul, t, weight]
  refine ⟨he, ?_⟩
  rw [he]
  change |(∑ m, t m) - ∑ m ∈ A, t m| ≤ ∑ m ∈ Aᶜ, weight n p hp m
  have hd : (∑ m, t m) - ∑ m ∈ A, t m = ∑ m ∈ Aᶜ, t m := by
    linarith [Finset.sum_compl_add_sum A t]
  rw [hd]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro m _
  dsimp only [t]
  have hw : 0 ≤ weight n p hp m := ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (hb m)
