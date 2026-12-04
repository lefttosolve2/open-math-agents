import OMAReductions.R_mo_83550_R1

-- Credit: @Oceanswave

/-!
# Proof of `mo-83550.R1.H1`

For each natural number `n`, choosing `m = round (n / π)` places `n - m * π` in `[-π / 2, π / 2]`.
By Jordan's inequality (`Real.mul_abs_le_abs_sin`) and `|sin (n - m * π)| = |sin n|`, we obtain
`2 / π * |n - m * π| ≤ |sin n|`, converting the Diophantine bound into `n^2 * |sin n| → ∞`.
-/

namespace OMA.P_mo_83550_R1_H1

lemma bridge : OMA.R_mo_83550_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := h (Real.pi / 2 * b)
  refine ⟨N, fun n hn => ?_⟩
  let m : ℤ := round ((n : ℝ) / Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdist : |(n : ℝ) - (m : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have hr : |(n : ℝ) / Real.pi - (m : ℝ)| ≤ 1 / 2 := abs_sub_round ((n : ℝ) / Real.pi)
    have heq : (n : ℝ) - (m : ℝ) * Real.pi = ((n : ℝ) / Real.pi - (m : ℝ)) * Real.pi := by
      rw [sub_mul, div_mul_cancel₀ _ hpi.ne']
    rw [heq, abs_mul, abs_of_pos hpi]
    linarith [mul_le_mul_of_nonneg_right hr hpi.le]
  have hsin : 2 / Real.pi * |(n : ℝ) - (m : ℝ) * Real.pi| ≤ |Real.sin n| := by
    have h1 := Real.mul_abs_le_abs_sin hdist
    rwa [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at h1
  have hbound : Real.pi / 2 * b ≤ (n : ℝ) ^ 2 * |(n : ℝ) - (m : ℝ) * Real.pi| := hN n hn m
  have hinv : 2 / Real.pi * (Real.pi / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 : ℝ) Real.pi,
      div_self (mul_ne_zero hpi.ne' (by norm_num : (2 : ℝ) ≠ 0))]
  calc b = 2 / Real.pi * (Real.pi / 2 * b) := by rw [← mul_assoc, hinv, one_mul]
    _ ≤ 2 / Real.pi * ((n : ℝ) ^ 2 * |(n : ℝ) - (m : ℝ) * Real.pi|) :=
      mul_le_mul_of_nonneg_left hbound (div_nonneg (by norm_num) hpi.le)
    _ = (n : ℝ) ^ 2 * (2 / Real.pi * |(n : ℝ) - (m : ℝ) * Real.pi|) := by ring
    _ ≤ (n : ℝ) ^ 2 * |Real.sin n| := mul_le_mul_of_nonneg_left hsin (sq_nonneg _)

end OMA.P_mo_83550_R1_H1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 :=
  OMA.P_mo_83550_R1_H1.bridge
