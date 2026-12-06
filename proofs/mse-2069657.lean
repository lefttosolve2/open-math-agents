import OMAStatements.S_mse_2069657

open OMA.S_mse_2069657

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha hj
    have hmul : j * (a * (1 - a)) = 432 := by
      field_simp [ha] at hj
      exact ((div_eq_iff ha).mp hj).symm
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      norm_num at hmul
    field_simp [hj0]
    nlinarith
  · intro k hk
    set s : ℝ := Real.sqrt (4 * k ^ 2 - 1728 ^ 2)
    have hnonneg : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hs2 : s ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hnonneg
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hpos : 0 < d k := by
      change 0 < -(2 * k + s) / 1728
      have : 2 * k + s < 0 := by nlinarith
      linarith
    have hquad : (d k) ^ 2 + k / 432 * d k + 1 = 0 := by
      dsimp [d]
      have hcalc :
          (-(2 * k + s) / 1728) ^ 2 + k / 432 * (-(2 * k + s) / 1728) + 1 =
          (s ^ 2 - (4 * k ^ 2 - 1728 ^ 2)) / 1728 ^ 2 := by ring
      rw [hcalc, hs2]
      ring
    refine ⟨hpos, hquad, ?_⟩
    have hd0 : d k ≠ 0 := ne_of_gt hpos
    field_simp [hd0]
    linarith
