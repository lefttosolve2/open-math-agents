import OMAStatements.S_mo_89054
import Mathlib

theorem OMA.W203.n37 (x y z w : ℤ) (h : 3 * x ^ 2 + 7 * y ^ 2 + 3 * z ^ 2 + 7 * w ^ 2 = 21) : False := by
  have hx1 : x ≤ 2 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]
  have hx2 : -2 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]
  have hz1 : z ≤ 2 := by nlinarith [sq_nonneg y, sq_nonneg x, sq_nonneg w]
  have hz2 : -2 ≤ z := by nlinarith [sq_nonneg y, sq_nonneg x, sq_nonneg w]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w]
  have hw1 : w ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg x]
  have hw2 : -1 ≤ w := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg x]
  interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega

theorem OMA.W203.n313 (x y z w : ℤ)
    (h : 3 * x ^ 2 + x * y + 3 * y ^ 2 + 3 * z ^ 2 + z * w + 3 * w ^ 2 = 21) : False := by
  have hx1 : x ≤ 2 := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (z + 6 * w), sq_nonneg z]
  have hx2 : -2 ≤ x := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (z + 6 * w), sq_nonneg z]
  have hy1 : y ≤ 2 := by nlinarith [sq_nonneg (y + 6 * x), sq_nonneg (z + 6 * w), sq_nonneg z]
  have hy2 : -2 ≤ y := by nlinarith [sq_nonneg (y + 6 * x), sq_nonneg (z + 6 * w), sq_nonneg z]
  have hz1 : z ≤ 2 := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (z + 6 * w), sq_nonneg x]
  have hz2 : -2 ≤ z := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (z + 6 * w), sq_nonneg x]
  have hw1 : w ≤ 2 := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (w + 6 * z), sq_nonneg x]
  have hw2 : -2 ≤ w := by nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (w + 6 * z), sq_nonneg x]
  interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  refine ⟨?_, ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨0, 1, 0, 0, by norm_num⟩, ?_⟩,
    ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨1, 1, 0, 0, by norm_num⟩, ?_⟩⟩
  · rintro A B m n ⟨x1, y1, z1, w1, rfl⟩ ⟨x2, y2, z2, w2, rfl⟩
    exact ⟨x1 * x2 - A * y1 * y2 - B * z1 * z2 - A * B * w1 * w2,
      x1 * y2 + y1 * x2 + B * (z1 * w2 - w1 * z2),
      x1 * z2 + z1 * x2 - A * y1 * w2 + A * w1 * y2,
      x1 * w2 + w1 * x2 + y1 * z2 - z1 * y2, by ring⟩
  · rintro ⟨x, y, z, w, h⟩
    exact OMA.W203.n37 x y z w h
  · rintro ⟨x, y, z, w, h⟩
    exact OMA.W203.n313 x y z w h
