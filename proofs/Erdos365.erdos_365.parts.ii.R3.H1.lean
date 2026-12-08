import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3

/-!
Step Erdos365.erdos_365.parts.ii.R3.H1. With `A = 2 n m + n + m` one has the identity
`4 n (n + 1) m (m + 1) = A ^ 2 - (m - n) ^ 2`. For `0 < n < m ≤ 5 n` the gap `(m - n) ^ 2` is positive
and smaller than `2 A - 1` (since `(m - n) ^ 2 ≤ 4 n (m - n)`), so `4 n (n + 1) m (m + 1)` lies strictly
between `(A - 1) ^ 2` and `A ^ 2` and cannot equal `(2 z) ^ 2`.
-/

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R3.H1 := by
  intro n m hn hnm hm5 z hz
  have hz' : ((n : ℤ) * (n + 1) * m * (m + 1)) = (z : ℤ) ^ 2 := by exact_mod_cast hz
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℤ) + 1 ≤ m := by exact_mod_cast hnm
  have hm5' : (m : ℤ) ≤ 5 * n := by exact_mod_cast hm5
  have hz0 : (0 : ℤ) ≤ z := Int.natCast_nonneg z
  have hid : (2 * (z : ℤ)) ^ 2 = (2 * n * m + n + m) ^ 2 - (m - n) ^ 2 := by
    linear_combination (-4 : ℤ) * hz'
  have hgap : (m - n : ℤ) ^ 2 ≤ 4 * n * (m - n) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ 5 * n - m by linarith) (show (0 : ℤ) ≤ m - n by linarith)]
  have hd : (1 : ℤ) ≤ (m - n) ^ 2 := by nlinarith
  have hlt : 2 * (z : ℤ) < 2 * n * m + n + m := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℤ) ≤ 2 * z + (2 * n * m + n + m) by positivity)]
  have hgt : (2 * n * m + n + m : ℤ) - 1 < 2 * z := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show (0 : ℤ) ≤ (2 * n * m + n + m - 1) + 2 * z by nlinarith)]
  omega
