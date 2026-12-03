import OMAStatements.S_mo_185349

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  rintro ⟨c, hc, g, hg, hb⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hg.eventually_gt_atTop (1 / c))
  have hne : ((N:ℤ) + 1) ^ 4 + 1 ^ 4 - ((N:ℤ) + 1) ^ 4 = 1 := by simp
  have h1 := hb (N + 1) 1 (N + 1) (by rw [hne]; exact one_ne_zero)
  have hH : OMA.S_mo_185349.H ((N:ℤ) + 1) 1 ((N:ℤ) + 1) = N + 1 := by
    unfold OMA.S_mo_185349.H
    have : ((N:ℤ) + 1).natAbs = N + 1 := by omega
    rw [this]; simp
  rw [hH, hne] at h1
  simp only [Int.cast_one, abs_one] at h1
  have h3 := hN (N + 1) (Nat.le_succ N)
  have h4 : c * (1 / c) < c * g (N + 1) := mul_lt_mul_of_pos_left h3 hc
  rw [mul_one_div_cancel (ne_of_gt hc)] at h4
  exact lt_irrefl _ (lt_of_lt_of_le h4 h1)
