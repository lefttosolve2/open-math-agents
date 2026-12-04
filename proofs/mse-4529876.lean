import OMAStatements.S_mse_4529876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4529876.main := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNr : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hNr
  obtain ⟨j, k, hk0, _, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (Real.sqrt 2) hNpos
  have hsmall : 1 / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hε] at hN
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hhalf : 1 / ((N : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hd := abs_le.1 hjk
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hne : (k : ℝ) * Real.sqrt 2 - j ≠ 0 := by
    intro h0
    apply irrational_sqrt_two
    refine ⟨(j : ℚ) / k, ?_⟩
    push_cast
    rw [div_eq_iff hk]
    linear_combination -h0
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-k, ?_⟩
    have hfl : ⌊Real.sqrt 2 * ((-k : ℤ) : ℝ)⌋ = -j := by
      rw [Int.floor_eq_iff]
      push_cast
      rw [show Real.sqrt 2 * -(k : ℝ) = -((k : ℝ) * Real.sqrt 2) by ring]
      constructor <;> linarith [hd.1, hd.2]
    rw [hfl]
    push_cast
    rw [show -(Real.sqrt 2 * -(k : ℝ)) + -(j : ℝ) = (k : ℝ) * Real.sqrt 2 - j by ring]
    exact lt_of_le_of_lt hjk hsmall
  · refine ⟨k, ?_⟩
    have hfl : ⌊Real.sqrt 2 * (k : ℝ)⌋ = j := by
      rw [Int.floor_eq_iff, show Real.sqrt 2 * (k : ℝ) = (k : ℝ) * Real.sqrt 2 by ring]
      constructor <;> linarith [hd.1, hd.2]
    rw [hfl, show -(Real.sqrt 2 * (k : ℝ)) + (j : ℝ) = -((k : ℝ) * Real.sqrt 2 - j) by ring, abs_neg]
    exact lt_of_le_of_lt hjk hsmall
