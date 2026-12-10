import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24 in
theorem OMA.solution :
    type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have habs : |basisMatrix.det| = 2 := by decide +kernel
  refine ⟨habs, ?_, by decide +kernel, ?_⟩
  · intro u v w h
    unfold latticeNorm
    by_contra hlt
    rw [not_le] at hlt
    have ha := abs_lt_of_sq_lt_sq' (show (u + v) ^ 2 < 2 ^ 2 by
      nlinarith [sq_nonneg (u + w), sq_nonneg (v + w)]) (by norm_num)
    have hb := abs_lt_of_sq_lt_sq' (show (u + w) ^ 2 < 2 ^ 2 by
      nlinarith [sq_nonneg (u + v), sq_nonneg (v + w)]) (by norm_num)
    have hc := abs_lt_of_sq_lt_sq' (show (v + w) ^ 2 < 2 ^ 2 by
      nlinarith [sq_nonneg (u + v), sq_nonneg (u + w)]) (by norm_num)
    have hA : u + v = -1 ∨ u + v = 0 ∨ u + v = 1 := by omega
    have hB : u + w = -1 ∨ u + w = 0 ∨ u + w = 1 := by omega
    have hC : v + w = -1 ∨ v + w = 0 ∨ v + w = 1 := by omega
    rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;>
      rcases hC with hC | hC | hC <;> rw [hA, hB, hC] at hlt <;>
      (try norm_num at hlt) <;> omega
  · rw [habs]
    have h := Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 (2 / 3)
    rw [Real.rpow_one] at h
    push_cast
    rw [← h]
    norm_num
