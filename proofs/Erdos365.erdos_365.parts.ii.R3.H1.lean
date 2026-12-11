import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3

-- Step Erdos365.erdos_365.parts.ii.R3.H1: hypothesis H1 of reduction Erdos365.erdos_365.parts.ii.R3
-- Credit: @manolosake
-- H1 := ∀ n m : ℕ, 0 < n → n < m → m ≤ 5*n → ∀ z : ℕ, n*(n+1)*m*(m+1) ≠ z^2

/-! The square class of n(n+1) cannot recur through 5n+2.
Multiplying a hypothetical square by four puts it strictly between two
consecutive squares, with upper endpoint (2nm+n+m)². -/

private theorem squareClassGap (n m : ℕ) (hn : 0 < n) (hnm : n < m)
    (hm : m ≤ 5 * n + 2) (z : ℕ) (hz : n * (n + 1) * m * (m + 1) = z ^ 2) : False := by
  zify at hn hnm hm hz
  let A : ℤ := 2 * n * m + n + m
  have hid : (2 * (z : ℤ)) ^ 2 + ((m : ℤ) - n) ^ 2 = A ^ 2 := by
    dsimp [A]
    linear_combination -4 * hz
  have hlt : 2 * (z : ℤ) < A := by
    by_contra! h
    have hsq := mul_self_le_mul_self (show 0 ≤ A by unfold A; positivity) h
    nlinarith only [hid, hsq, sq_pos_of_pos (sub_pos.mpr hnm)]
  have hsq := mul_self_le_mul_self (show (0 : ℤ) ≤ 2 * z by positivity)
    (show 2 * (z : ℤ) ≤ A - 1 by omega)
  have hgap := mul_le_mul_of_nonneg_right
    (show (m : ℤ) - n ≤ 4 * n + 2 by omega) (sub_nonneg.mpr hnm.le)
  unfold A at hid hsq
  nlinarith only [hid, hsq, hgap, hn, sq_nonneg (n : ℤ)]

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R3.H1 := by
  intro n m hn hnm hm z hz
  exact squareClassGap n m hn hnm (by omega) z hz
