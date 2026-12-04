import OMAStatements.S_mo_354779

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c ha
  constructor
  · intro h u v hu hv
    apply (h (u - v)).trans
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.sub_apply]
    split_ifs with hs
    · have hsq : (u i - v i) ^ 2 ≤ (u i) ^ 2 := by
        nlinarith [mul_nonneg (hv i) hs, sq_nonneg (v i), hv i]
      exact (mul_le_mul_of_nonneg_left hsq (ha i).1.le).trans
        (le_add_of_nonneg_right (mul_nonneg (ha i).2.le (sq_nonneg _)))
    · have hsq : (u i - v i) ^ 2 ≤ (v i) ^ 2 := by
        nlinarith [mul_nonneg (hu i) (sub_nonneg.mpr (le_of_not_ge hs)), sq_nonneg (u i), hu i,
          (sub_neg.mp (lt_of_not_ge hs)).le]
      exact (mul_le_mul_of_nonneg_left hsq (ha i).2.le).trans
        (le_add_of_nonneg_left (mul_nonneg (ha i).1.le (sq_nonneg _)))
  · intro h x
    let u : Fin n → ℝ := fun i => max (x i) 0
    let v : Fin n → ℝ := fun i => max (-x i) 0
    have hdiff : u - v = x := by
      ext i
      change max (x i) 0 - max (-x i) 0 = x i
      by_cases hi : 0 ≤ x i
      · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      · simp [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]
    have hdiag : ∀ i, aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2 =
        (if 0 ≤ x i then aPlus i else aMinus i) * (x i) ^ 2 := by
      intro i
      dsimp [u, v]
      split_ifs with hi
      · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      · simp [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]
    simpa only [hdiff, hdiag] using h u v (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
