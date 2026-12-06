import OMAReductions.R_oeis_a283273_R1
import Mathlib.Tactic

private lemma part1 (n : ℕ) (h1 : 0 ≤ n) (h2 : n ≤ 60) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) : ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · omega
  · exact ⟨0, 1, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-1 : ℤ), 1, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-1 : ℤ), 1, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-2 : ℤ), 1, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨1, 2, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨2, 2, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, (-1 : ℤ), 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-3 : ℤ), 1, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-3 : ℤ), 2, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-3 : ℤ), 2, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨1, 4, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, 3, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, (-3 : ℤ), 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-2 : ℤ), 4, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-3 : ℤ), 3, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-4 : ℤ), 3, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-1 : ℤ), 5, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 1, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-2 : ℤ), 5, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 2, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨2, 5, 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 3, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 3, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨6, 1, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨1, 6, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-6 : ℤ), 2, 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-4 : ℤ), 5, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-3 : ℤ), 5, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-6 : ℤ), 3, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨3, 6, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨6, 3, 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨7, 1, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 5, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨2, 7, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 2, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-2 : ℤ), 7, 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨7, (-3 : ℤ), 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 3, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · omega

private lemma part2 (n : ℕ) (h1 : 61 ≤ n) (h2 : n ≤ 120) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) : ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact ⟨(-6 : ℤ), 5, 0, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨2, 7, 3, by norm_num, 5, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-7 : ℤ), 4, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 4, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 3, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-8 : ℤ), 1, 2, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 6, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨8, (-3 : ℤ), 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 7, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨7, (-5 : ℤ), 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-8 : ℤ), 3, 2, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 5, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨0, 9, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨0, (-1 : ℤ), 9, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 7, 3, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-6 : ℤ), 7, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 6, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-8 : ℤ), 5, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨8, (-5 : ℤ), 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 3, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-8 : ℤ), 5, 2, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨9, (-3 : ℤ), 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨9, (-4 : ℤ), 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 4, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 5, 5, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨10, (-1 : ℤ), 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 2, 7, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨2, 10, 1, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 5, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 5, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨10, 3, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨9, 5, 2, by norm_num, 5, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-7 : ℤ), 8, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-8 : ℤ), 7, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨5, 9, 3, by norm_num, 4, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-10 : ℤ), 4, 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨9, (-6 : ℤ), 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · omega

private lemma part3 (n : ℕ) (h1 : 121 ≤ n) (h2 : n ≤ 180) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) : ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact ⟨(-9 : ℤ), 6, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨11, (-1 : ℤ), 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨11, 1, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-10 : ℤ), 5, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 10, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-8 : ℤ), 7, 4, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨3, 11, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 7, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨6, 9, 4, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 3, 2, by norm_num, 1, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-4 : ℤ), 11, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 4, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 3, 3, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨4, 11, 2, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 6, 5, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨1, 12, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨11, (-5 : ℤ), 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 5, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-10 : ℤ), 7, 0, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 10, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨12, 3, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨12, (-3 : ℤ), 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 5, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-11 : ℤ), 6, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 6, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-12 : ℤ), 1, 4, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 9, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-9 : ℤ), (-1 : ℤ), 9, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-10 : ℤ), 8, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-6 : ℤ), 11, 3, by norm_num, 5, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨12, (-5 : ℤ), 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-1 : ℤ), 13, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-7 : ℤ), 11, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨13, (-2 : ℤ), 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 7, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-8 : ℤ), (-7 : ℤ), 8, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-12 : ℤ), 3, 5, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, 13, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · omega

private lemma part4 (n : ℕ) (h1 : 181 ≤ n) (h2 : n ≤ 240) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) : ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact ⟨(-10 : ℤ), 9, 0, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨9, 10, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨13, 0, 4, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 8, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 3, 3, by norm_num, 1, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-13 : ℤ), 4, 2, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨10, (-9 : ℤ), 3, by norm_num, 1, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-12 : ℤ), 7, 0, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨12, (-7 : ℤ), 1, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 5, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨14, 1, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨1, 14, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨14, (-1 : ℤ), 2, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨3, (-12 : ℤ), 7, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨(-9 : ℤ), 11, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-3 : ℤ), 14, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 6, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-13 : ℤ), 2, 6, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 5, 4, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 9, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨14, 4, 1, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-14 : ℤ), 3, 3, by norm_num, 1, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-8 : ℤ), 12, 3, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 7, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 7, 1, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-11 : ℤ), 10, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨5, 14, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-14 : ℤ), 5, 2, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨(-12 : ℤ), 9, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-1 : ℤ), 15, 1, by norm_num, 4, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨2, 15, 0, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 10, 3, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-8 : ℤ), 13, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨15, (-3 : ℤ), 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨3, 15, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-13 : ℤ), 8, 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 9, 6, by norm_num, 5, Or.inl (by norm_num)⟩
  · omega
  · omega

private lemma part5 (n : ℕ) (h1 : 241 ≤ n) (h2 : n ≤ 300) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) : ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact ⟨(-12 : ℤ), 9, 4, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨15, (-1 : ℤ), 4, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨11, 11, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-14 : ℤ), 7, 0, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨(-14 : ℤ), 1, 7, by norm_num, 3, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨13, (-8 : ℤ), 4, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-5 : ℤ), 15, 0, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 9, 1, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨12, (-10 : ℤ), 3, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-15 : ℤ), 5, 2, by norm_num, 1, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨16, 1, 0, by norm_num, 3, Or.inr (by norm_num)⟩
  · exact ⟨1, 16, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨(-15 : ℤ), 5, 3, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨6, 15, 0, by norm_num, 6, Or.inl (by norm_num)⟩
  · exact ⟨(-15 : ℤ), 6, 1, by norm_num, 0, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨15, (-6 : ℤ), 2, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 12, 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨11, (-11 : ℤ), 5, by norm_num, 2, Or.inl (by norm_num)⟩
  · omega
  · exact ⟨(-10 : ℤ), 13, 0, by norm_num, 4, Or.inl (by norm_num)⟩
  · exact ⟨13, 10, 1, by norm_num, 6, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-2 : ℤ), (-13 : ℤ), 10, by norm_num, 1, Or.inr (by norm_num)⟩
  · exact ⟨15, (-7 : ℤ), 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-15 : ℤ), 7, 1, by norm_num, 1, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-14 : ℤ), 9, 0, by norm_num, 2, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 10, 3, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-9 : ℤ), 14, 2, by norm_num, 5, Or.inl (by norm_num)⟩
  · exact ⟨16, (-5 : ℤ), 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-15 : ℤ), 7, 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-16 : ℤ), 5, 2, by norm_num, 0, Or.inl (by norm_num)⟩
  · exact ⟨15, (-6 : ℤ), 5, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-15 : ℤ), 8, 0, by norm_num, 1, Or.inl (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 11, 0, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨(-11 : ℤ), 13, 1, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega
  · exact ⟨(-2 : ℤ), 17, 0, by norm_num, 4, Or.inr (by norm_num)⟩
  · exact ⟨17, (-2 : ℤ), 1, by norm_num, 4, Or.inl (by norm_num)⟩
  · omega
  · omega
  · exact ⟨(-14 : ℤ), 10, 1, by norm_num, 3, Or.inl (by norm_num)⟩
  · exact ⟨15, (-8 : ℤ), 3, by norm_num, 2, Or.inr (by norm_num)⟩
  · exact ⟨(-13 : ℤ), 11, 3, by norm_num, 3, Or.inr (by norm_num)⟩
  · omega

theorem OMA.solution : OMA.R_oeis_a283273_R1.H1 := by
  intro n h300 h4 h8
  if hc1 : n ≤ 60 then exact part1 n (by omega) hc1 h4 h8
  else if hc2 : n ≤ 120 then exact part2 n (by omega) hc2 h4 h8
  else if hc3 : n ≤ 180 then exact part3 n (by omega) hc3 h4 h8
  else if hc4 : n ≤ 240 then exact part4 n (by omega) hc4 h4 h8
  else exact part5 n (by omega) h300 h4 h8
