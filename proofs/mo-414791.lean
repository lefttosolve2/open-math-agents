import OMAStatements.S_mo_414791
import Mathlib

/-!
# MO 414791: `n = w⁴ + (x⁴ + y² + z²)/3⁴` for `n ≤ 150`

Explicit witnesses `(w, x, y, z)`, found by search, with `81 n = 81 w⁴ + x⁴ + y² + z²`.
-/

namespace OMA.P414791

theorem main' : ∀ n : ℕ, n ≤ 150 →
    ∃ w x y z : ℕ, (w : ℚ) ^ 4 + ((x : ℚ) ^ 4 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2) / 3 ^ 4 = n := by
  intro n hn
  interval_cases n
  · exact ⟨0, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 0, 0, 9, by norm_num⟩
  · exact ⟨0, 0, 9, 9, by norm_num⟩
  · exact ⟨0, 1, 11, 11, by norm_num⟩
  · exact ⟨0, 0, 0, 18, by norm_num⟩
  · exact ⟨0, 0, 9, 18, by norm_num⟩
  · exact ⟨0, 1, 1, 22, by norm_num⟩
  · exact ⟨1, 1, 1, 22, by norm_num⟩
  · exact ⟨0, 0, 18, 18, by norm_num⟩
  · exact ⟨0, 0, 0, 27, by norm_num⟩
  · exact ⟨0, 0, 9, 27, by norm_num⟩
  · exact ⟨0, 1, 7, 29, by norm_num⟩
  · exact ⟨1, 1, 7, 29, by norm_num⟩
  · exact ⟨0, 0, 18, 27, by norm_num⟩
  · exact ⟨0, 3, 18, 27, by norm_num⟩
  · exact ⟨1, 3, 18, 27, by norm_num⟩
  · exact ⟨0, 0, 0, 36, by norm_num⟩
  · exact ⟨0, 0, 9, 36, by norm_num⟩
  · exact ⟨0, 0, 27, 27, by norm_num⟩
  · exact ⟨0, 1, 13, 37, by norm_num⟩
  · exact ⟨0, 0, 18, 36, by norm_num⟩
  · exact ⟨0, 1, 10, 40, by norm_num⟩
  · exact ⟨0, 1, 10, 41, by norm_num⟩
  · exact ⟨1, 1, 10, 41, by norm_num⟩
  · exact ⟨0, 2, 22, 38, by norm_num⟩
  · exact ⟨0, 0, 0, 45, by norm_num⟩
  · exact ⟨0, 0, 9, 45, by norm_num⟩
  · exact ⟨0, 1, 31, 35, by norm_num⟩
  · exact ⟨1, 1, 31, 35, by norm_num⟩
  · exact ⟨0, 0, 18, 45, by norm_num⟩
  · exact ⟨0, 3, 18, 45, by norm_num⟩
  · exact ⟨1, 3, 18, 45, by norm_num⟩
  · exact ⟨0, 0, 36, 36, by norm_num⟩
  · exact ⟨0, 2, 16, 49, by norm_num⟩
  · exact ⟨0, 0, 27, 45, by norm_num⟩
  · exact ⟨0, 1, 5, 53, by norm_num⟩
  · exact ⟨0, 0, 0, 54, by norm_num⟩
  · exact ⟨0, 0, 9, 54, by norm_num⟩
  · exact ⟨0, 1, 26, 49, by norm_num⟩
  · exact ⟨1, 1, 26, 49, by norm_num⟩
  · exact ⟨0, 0, 18, 54, by norm_num⟩
  · exact ⟨0, 0, 36, 45, by norm_num⟩
  · exact ⟨0, 2, 19, 55, by norm_num⟩
  · exact ⟨0, 1, 1, 59, by norm_num⟩
  · exact ⟨1, 1, 1, 59, by norm_num⟩
  · exact ⟨0, 0, 27, 54, by norm_num⟩
  · exact ⟨0, 1, 2, 61, by norm_num⟩
  · exact ⟨1, 1, 2, 61, by norm_num⟩
  · exact ⟨0, 2, 44, 44, by norm_num⟩
  · exact ⟨0, 0, 0, 63, by norm_num⟩
  · exact ⟨0, 0, 9, 63, by norm_num⟩
  · exact ⟨0, 3, 9, 63, by norm_num⟩
  · exact ⟨0, 0, 36, 54, by norm_num⟩
  · exact ⟨0, 0, 18, 63, by norm_num⟩
  · exact ⟨0, 1, 23, 62, by norm_num⟩
  · exact ⟨1, 1, 23, 62, by norm_num⟩
  · exact ⟨0, 2, 26, 62, by norm_num⟩
  · exact ⟨0, 1, 46, 50, by norm_num⟩
  · exact ⟨0, 0, 27, 63, by norm_num⟩
  · exact ⟨0, 1, 17, 67, by norm_num⟩
  · exact ⟨1, 1, 17, 67, by norm_num⟩
  · exact ⟨0, 0, 45, 54, by norm_num⟩
  · exact ⟨0, 1, 11, 70, by norm_num⟩
  · exact ⟨1, 1, 11, 70, by norm_num⟩
  · exact ⟨0, 0, 0, 72, by norm_num⟩
  · exact ⟨0, 0, 9, 72, by norm_num⟩
  · exact ⟨0, 1, 4, 73, by norm_num⟩
  · exact ⟨0, 1, 49, 55, by norm_num⟩
  · exact ⟨0, 0, 18, 72, by norm_num⟩
  · exact ⟨0, 2, 47, 58, by norm_num⟩
  · exact ⟨0, 1, 38, 65, by norm_num⟩
  · exact ⟨1, 1, 38, 65, by norm_num⟩
  · exact ⟨0, 0, 54, 54, by norm_num⟩
  · exact ⟨0, 0, 27, 72, by norm_num⟩
  · exact ⟨0, 0, 45, 63, by norm_num⟩
  · exact ⟨0, 1, 43, 65, by norm_num⟩
  · exact ⟨1, 1, 43, 65, by norm_num⟩
  · exact ⟨0, 2, 50, 61, by norm_num⟩
  · exact ⟨0, 1, 29, 74, by norm_num⟩
  · exact ⟨1, 1, 29, 74, by norm_num⟩
  · exact ⟨0, 0, 36, 72, by norm_num⟩
  · exact ⟨0, 0, 0, 81, by norm_num⟩
  · exact ⟨0, 0, 9, 81, by norm_num⟩
  · exact ⟨0, 1, 41, 71, by norm_num⟩
  · exact ⟨0, 2, 8, 82, by norm_num⟩
  · exact ⟨0, 0, 18, 81, by norm_num⟩
  · exact ⟨0, 3, 18, 81, by norm_num⟩
  · exact ⟨1, 3, 18, 81, by norm_num⟩
  · exact ⟨0, 6, 54, 54, by norm_num⟩
  · exact ⟨0, 0, 45, 72, by norm_num⟩
  · exact ⟨0, 0, 27, 81, by norm_num⟩
  · exact ⟨0, 3, 27, 81, by norm_num⟩
  · exact ⟨1, 3, 27, 81, by norm_num⟩
  · exact ⟨0, 2, 11, 86, by norm_num⟩
  · exact ⟨0, 5, 10, 83, by norm_num⟩
  · exact ⟨1, 5, 10, 83, by norm_num⟩
  · exact ⟨0, 2, 4, 88, by norm_num⟩
  · exact ⟨0, 0, 36, 81, by norm_num⟩
  · exact ⟨0, 0, 63, 63, by norm_num⟩
  · exact ⟨0, 3, 63, 63, by norm_num⟩
  · exact ⟨0, 0, 0, 90, by norm_num⟩
  · exact ⟨0, 0, 9, 90, by norm_num⟩
  · exact ⟨0, 3, 9, 90, by norm_num⟩
  · exact ⟨1, 3, 9, 90, by norm_num⟩
  · exact ⟨0, 0, 18, 90, by norm_num⟩
  · exact ⟨0, 2, 5, 92, by norm_num⟩
  · exact ⟨0, 0, 45, 81, by norm_num⟩
  · exact ⟨0, 3, 45, 81, by norm_num⟩
  · exact ⟨1, 3, 45, 81, by norm_num⟩
  · exact ⟨0, 0, 27, 90, by norm_num⟩
  · exact ⟨0, 3, 27, 90, by norm_num⟩
  · exact ⟨1, 3, 27, 90, by norm_num⟩
  · exact ⟨2, 2, 4, 88, by norm_num⟩
  · exact ⟨0, 0, 63, 72, by norm_num⟩
  · exact ⟨0, 3, 63, 72, by norm_num⟩
  · exact ⟨0, 1, 17, 95, by norm_num⟩
  · exact ⟨0, 0, 36, 90, by norm_num⟩
  · exact ⟨0, 0, 54, 81, by norm_num⟩
  · exact ⟨0, 3, 54, 81, by norm_num⟩
  · exact ⟨1, 3, 54, 81, by norm_num⟩
  · exact ⟨0, 2, 10, 98, by norm_num⟩
  · exact ⟨0, 0, 0, 99, by norm_num⟩
  · exact ⟨0, 0, 9, 99, by norm_num⟩
  · exact ⟨0, 1, 41, 91, by norm_num⟩
  · exact ⟨1, 1, 41, 91, by norm_num⟩
  · exact ⟨0, 0, 18, 99, by norm_num⟩
  · exact ⟨0, 1, 2, 101, by norm_num⟩
  · exact ⟨1, 1, 2, 101, by norm_num⟩
  · exact ⟨0, 0, 72, 72, by norm_num⟩
  · exact ⟨0, 1, 52, 88, by norm_num⟩
  · exact ⟨0, 0, 27, 99, by norm_num⟩
  · exact ⟨0, 1, 1, 103, by norm_num⟩
  · exact ⟨0, 2, 26, 100, by norm_num⟩
  · exact ⟨0, 1, 44, 94, by norm_num⟩
  · exact ⟨0, 1, 38, 97, by norm_num⟩
  · exact ⟨1, 1, 38, 97, by norm_num⟩
  · exact ⟨0, 0, 54, 90, by norm_num⟩
  · exact ⟨0, 0, 36, 99, by norm_num⟩
  · exact ⟨0, 1, 19, 104, by norm_num⟩
  · exact ⟨0, 1, 43, 97, by norm_num⟩
  · exact ⟨1, 1, 43, 97, by norm_num⟩
  · exact ⟨0, 2, 13, 106, by norm_num⟩
  · exact ⟨0, 5, 26, 101, by norm_num⟩
  · exact ⟨1, 5, 26, 101, by norm_num⟩
  · exact ⟨0, 0, 0, 108, by norm_num⟩
  · exact ⟨0, 0, 9, 108, by norm_num⟩
  · exact ⟨0, 0, 45, 99, by norm_num⟩
  · exact ⟨0, 1, 5, 109, by norm_num⟩
  · exact ⟨0, 0, 18, 108, by norm_num⟩
  · exact ⟨0, 0, 63, 90, by norm_num⟩
  · exact ⟨0, 1, 7, 110, by norm_num⟩

end OMA.P414791

theorem OMA.solution : type_of% @OMA.S_mo_414791.main := OMA.P414791.main'
