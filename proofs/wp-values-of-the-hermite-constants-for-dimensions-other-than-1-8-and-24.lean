import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24

private theorem bound (a b c : ℤ) (h : a^2+b^2+c^2 < 2) : -1 ≤ a ∧ a ≤ 1 := by
  have hx : a^2 < 2 := by nlinarith only [h, sq_nonneg b, sq_nonneg c]
  constructor
  · by_contra! hn
    have ha : a ≤ -2 := by omega
    nlinarith only [hx, mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)]
  · by_contra! hn
    have ha : 2 ≤ a := by omega
    nlinarith only [hx, mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]

theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hd : |basisMatrix.det| = 2 := by
    rw [Matrix.det_fin_three]
    decide +kernel
  refine ⟨hd,?_,by norm_num [latticeNorm],?_⟩
  · intro u v w hz
    by_contra! h
    let a := u+v
    let b := u+w
    let c := v+w
    change a^2+b^2+c^2 < 2 at h
    obtain ⟨ha, ha'⟩ := bound a b c h
    obtain ⟨hb, hb'⟩ := bound b c a (by linarith only [h])
    obtain ⟨hc, hc'⟩ := bound c a b (by linarith only [h])
    have he : a+b+c = 2*(u+v+w) := by dsimp [a,b,c]; ring
    have hh : a = 0 ∧ b = 0 ∧ c = 0 := by
      interval_cases a <;> interval_cases b <;> interval_cases c
      all_goals first | omega | (norm_num at h he ⊢ <;> omega)
    dsimp [a,b,c] at hh
    omega
  · rw [hd]
    norm_cast
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_sub (by norm_num : 0 < (2 : ℝ))]
    norm_num