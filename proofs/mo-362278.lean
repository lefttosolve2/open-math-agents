import OMAStatements.S_mo_362278

open OMA.S_mo_362278

theorem OMA.solution : type_of% @OMA.S_mo_362278.main := by
  intro n R v h hh B hB hR
  let s : ℝ := ∑ j, ‖v j‖ ^ 2
  have hsum : (∑ j : Fin n, ∑ k : Fin n, (‖v j‖ ^ 2 + ‖v k‖ ^ 2)) =
      2 * (n : ℝ) * s := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    change (n : ℝ) * s + (n : ℝ) * s = _
    ring
  have hterm (i j k : Fin n) :
      (-B / 2) * (‖v j‖ ^ 2 + ‖v k‖ ^ 2) ≤
        (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
    have hp : ‖v j‖ * ‖v k‖ ≤ (‖v j‖ ^ 2 + ‖v k‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖v j‖ - ‖v k‖)]
    calc
      _ = -(B * ((‖v j‖ ^ 2 + ‖v k‖ ^ 2) / 2)) := by ring
      _ ≤ -(B * (‖v j‖ * ‖v k‖)) := neg_le_neg (mul_le_mul_of_nonneg_left hp hB)
      _ = -(B * ‖v j‖ * ‖v k‖) := by ring
      _ ≤ -(‖R i j k‖ * ‖v j‖ * ‖v k‖) :=
        neg_le_neg (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hR i j k) (norm_nonneg (v j))) (norm_nonneg (v k)))
      _ = -‖R i j k * v j * (starRingEnd ℂ) (v k)‖ := by simp [norm_mul]
      _ ≤ _ := (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hi (i : Fin n) : -((n : ℝ) * B) * s ≤
      ∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re := by
    calc
      _ = ∑ j : Fin n, ∑ k : Fin n, (-B / 2) * (‖v j‖ ^ 2 + ‖v k‖ ^ 2) := by
        simp only [← Finset.mul_sum, hsum]
        ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm i j k
  change -((n : ℝ) * B) * s * (∑ i, 1 / (1 + h i)) ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [div_eq_mul_inv, one_mul] using div_le_div_of_nonneg_right (hi i) (hh i).le
