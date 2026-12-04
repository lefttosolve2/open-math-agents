import OMAStatements.S_arxiv_2403_03158

open OMA.S_arxiv_2403_03158

namespace OMA.P_arxiv_2403_03158

noncomputable def Cst (α : ℝ) : ℝ :=
  if 1 ≤ α then 0 else if α ≤ 1 / 2 then α * (1 - α) * (3 * α) else α * (1 - α) * (7 * α - 2)

theorem Cst_lt (α : ℝ) (hα0 : 0 < α) : Cst α < 3 * α ^ 2 := by
  unfold Cst
  split_ifs with h1 h2
  · positivity
  · nlinarith [pow_pos hα0 3]
  · nlinarith [sq_nonneg (7 * α - 3), mul_pos hα0 hα0, pow_pos hα0 3,
      mul_pos hα0 (mul_pos hα0 hα0), sq_nonneg (α - 1)]

theorem core (α r u : ℝ) (hα0 : 0 < α) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hu1 : 1 ≤ u) (hur : α ≤ 1 → u ≤ r) :
    -(Cst α) ≤ α * (α - 1) * (u / r ^ 3) * ((4 * α - 2) * u + 2 - α) := by
  have hr3 : 0 < r ^ 3 := by positivity
  have hv0 : 0 < u / r ^ 3 := div_pos (by linarith) hr3
  unfold Cst
  by_cases h1 : 1 ≤ α
  · rw [if_pos h1]
    have hb : 0 ≤ (4 * α - 2) * u + 2 - α := by nlinarith
    have := mul_nonneg (mul_nonneg (mul_nonneg hα0.le (sub_nonneg.2 h1)) hv0.le) hb
    linarith
  · rw [if_neg h1]
    push_neg at h1
    have hv1 : u / r ^ 3 ≤ 1 := by
      rw [div_le_one hr3]
      have := hur h1.le
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr1),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr1)) (by linarith : (0:ℝ) ≤ r)]
    have hur' := hur h1.le
    have hgen : ∀ B : ℝ, 0 < B → (4 * α - 2) * u + 2 - α ≤ B →
        -(α * (1 - α) * B) ≤ α * (α - 1) * (u / r ^ 3) * ((4 * α - 2) * u + 2 - α) := by
      intro B hB hb
      generalize (4 * α - 2) * u + 2 - α = b at hb ⊢
      generalize u / r ^ 3 = v at hv0 hv1 ⊢
      have hvb : v * b ≤ B := by
        by_cases hb0 : 0 ≤ b
        · nlinarith
        · push_neg at hb0
          nlinarith
      have := mul_le_mul_of_nonneg_left hvb (mul_nonneg hα0.le (by linarith : (0:ℝ) ≤ 1 - α))
      linarith
    by_cases h2 : α ≤ 1 / 2
    · rw [if_pos h2]
      exact hgen _ (by linarith) (by nlinarith)
    · rw [if_neg h2]
      push_neg at h2
      exact hgen _ (by linarith) (by nlinarith)

end OMA.P_arxiv_2403_03158

open OMA.P_arxiv_2403_03158 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03158.main := by
  intro α hα0 hα2
  have hpt : ∀ r ∈ Set.Icc (1:ℝ) 2, -(Cst α) * (2 - r) ^ 2 ≤
      (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2 := by
    rintro r ⟨hr1, hr2⟩
    have hr0 : 0 < r := by linarith
    have e1 : r ^ (α - 1) = r ^ α / r := by rw [Real.rpow_sub hr0, Real.rpow_one]
    have e2 : r ^ (α - 2) = r ^ α / r ^ 2 := by
      rw [Real.rpow_sub hr0]; congr 1; exact_mod_cast Real.rpow_natCast r 2
    have e3 : r ^ (α - 3) = r ^ α / r ^ 3 := by
      rw [Real.rpow_sub hr0]; congr 1; exact_mod_cast Real.rpow_natCast r 3
    have hu1 : 1 ≤ r ^ α := Real.one_le_rpow hr1 hα0.le
    have hur : α ≤ 1 → r ^ α ≤ r := fun h => by
      simpa using Real.rpow_le_rpow_of_exponent_le hr1 h
    have hc := core α r (r ^ α) hα0 hr1 hr2 hu1 hur
    rw [e1, e2, e3]
    generalize r ^ α = u at *
    have e4 : (3 * (α * (u / r)) * (α * (α - 1) * (u / r ^ 2)) -
        (1 - u) * (α * (α - 1) * (α - 2) * (u / r ^ 3)))
        = α * (α - 1) * (u / r ^ 3) * ((4 * α - 2) * u + 2 - α) := by
      field_simp; ring
    rw [e4]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hc : ∀ p : ℝ, ContinuousOn (fun r : ℝ => r ^ p) (Set.uIcc 1 2) := fun p =>
    ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hx0 : (0:ℝ) < x := by linarith [hx.1]
      exact ne_of_gt hx0))
  have hI1 : IntervalIntegrable (fun r : ℝ => -(Cst α) * (2 - r) ^ 2) volume 1 2 :=
    (by fun_prop : Continuous (fun r : ℝ => -(Cst α) * (2 - r) ^ 2)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun r : ℝ =>
      (3 * (α * r ^ (α - 1)) * (α * (α - 1) * r ^ (α - 2)) -
        (1 - r ^ α) * (α * (α - 1) * (α - 2) * r ^ (α - 3))) * (2 - r) ^ 2) volume 1 2 :=
    ContinuousOn.intervalIntegrable
      ((((continuousOn_const.mul (continuousOn_const.mul (hc _))).mul
        (continuousOn_const.mul (hc _))).sub
        ((continuousOn_const.sub (hc _)).mul (continuousOn_const.mul (hc _)))).mul
        ((continuousOn_const.sub continuousOn_id).pow 2))
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hI1 hI2 hpt
  have hval : ∫ r in (1:ℝ)..2, -(Cst α) * (2 - r) ^ 2 = -(Cst α) / 3 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) 2, integral_pow]
    norm_num
    ring
  rw [hval] at hmono
  have hlt := Cst_lt α hα0
  linarith
