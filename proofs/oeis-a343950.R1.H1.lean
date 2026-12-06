import OMAReductions.R_oeis_a343950_R1
import Mathlib.Tactic

private lemma part1 (n : ℕ) (h1 : 8 ≤ n) (h2 : n ≤ 55) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2) := by
  interval_cases n
  · exact ⟨2, 2, 4, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 10, rfl⟩
  · exact ⟨4, 1, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 10, rfl⟩
  · exact ⟨4, 4, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 10, rfl⟩
  · exact ⟨5, 2, 4, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 11, rfl⟩
  · exact ⟨8, 2, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 10, rfl⟩
  · exact ⟨10, 2, 1, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 11, rfl⟩
  · exact ⟨7, 5, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 13, rfl⟩
  · exact ⟨2, 2, 11, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 25, rfl⟩
  · exact ⟨10, 2, 4, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 14, rfl⟩
  · exact ⟨9, 4, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 15, rfl⟩
  · exact ⟨8, 2, 8, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 20, rfl⟩
  · exact ⟨10, 2, 7, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 19, rfl⟩
  · exact ⟨8, 10, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 22, rfl⟩
  · exact ⟨7, 10, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 23, rfl⟩
  · exact ⟨10, 4, 8, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 22, rfl⟩
  · exact ⟨7, 8, 8, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inl rfl⟩, 25, rfl⟩
  · exact ⟨11, 11, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 25, rfl⟩
  · exact ⟨3, 2, 20, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 45, rfl⟩
  · exact ⟨7, 17, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 35, rfl⟩
  · exact ⟨17, 2, 8, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 25, rfl⟩
  · exact ⟨15, 11, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 27, rfl⟩
  · exact ⟨15, 2, 12, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 31, rfl⟩
  · exact ⟨13, 15, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 33, rfl⟩
  · exact ⟨11, 16, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 35, rfl⟩
  · exact ⟨8, 2, 22, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 50, rfl⟩
  · exact ⟨2, 2, 29, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 65, rfl⟩
  · exact ⟨12, 20, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 42, rfl⟩
  · exact ⟨25, 2, 8, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 31, rfl⟩
  · exact ⟨9, 25, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 51, rfl⟩
  · exact ⟨9, 4, 24, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 55, rfl⟩
  · exact ⟨20, 16, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 38, rfl⟩
  · exact ⟨30, 4, 5, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 33, rfl⟩
  · exact ⟨16, 20, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 44, rfl⟩
  · exact ⟨29, 4, 8, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 35, rfl⟩
  · exact ⟨14, 20, 8, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inr rfl⟩, 46, rfl⟩
  · exact ⟨30, 2, 11, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 39, rfl⟩
  · exact ⟨22, 2, 20, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 50, rfl⟩
  · exact ⟨27, 2, 16, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 45, rfl⟩
  · exact ⟨14, 16, 16, by omega, by omega, by omega, rfl, ⟨4, by omega, Or.inl rfl⟩, 50, rfl⟩
  · exact ⟨10, 2, 35, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 79, rfl⟩
  · exact ⟨11, 35, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 71, rfl⟩
  · exact ⟨15, 26, 8, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inr rfl⟩, 57, rfl⟩
  · exact ⟨40, 2, 8, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 44, rfl⟩
  · exact ⟨42, 2, 7, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 45, rfl⟩
  · exact ⟨30, 2, 20, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 54, rfl⟩
  · exact ⟨9, 40, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 81, rfl⟩
  · exact ⟨27, 25, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 57, rfl⟩
  · exact ⟨31, 4, 20, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 55, rfl⟩

private lemma part2 (n : ℕ) (h1 : 56 ≤ n) (h2 : n ≤ 105) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2) := by
  interval_cases n
  · exact ⟨42, 2, 12, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 50, rfl⟩
  · exact ⟨10, 4, 43, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 97, rfl⟩
  · exact ⟨25, 31, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 67, rfl⟩
  · exact ⟨19, 36, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 75, rfl⟩
  · exact ⟨29, 29, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 65, rfl⟩
  · exact ⟨41, 4, 16, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 55, rfl⟩
  · exact ⟨13, 47, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 95, rfl⟩
  · exact ⟨46, 4, 13, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 55, rfl⟩
  · exact ⟨16, 4, 44, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 100, rfl⟩
  · exact ⟨10, 2, 53, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 119, rfl⟩
  · exact ⟨48, 2, 16, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 60, rfl⟩
  · exact ⟨29, 30, 8, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inr rfl⟩, 69, rfl⟩
  · exact ⟨8, 2, 58, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 130, rfl⟩
  · exact ⟨47, 2, 20, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 65, rfl⟩
  · exact ⟨23, 45, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 93, rfl⟩
  · exact ⟨42, 8, 21, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inl rfl⟩, 65, rfl⟩
  · exact ⟨18, 50, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 102, rfl⟩
  · exact ⟨58, 2, 13, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 65, rfl⟩
  · exact ⟨20, 52, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 106, rfl⟩
  · exact ⟨10, 4, 61, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 137, rfl⟩
  · exact ⟨40, 2, 34, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 86, rfl⟩
  · exact ⟨42, 2, 33, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 85, rfl⟩
  · exact ⟨15, 61, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 123, rfl⟩
  · exact ⟨22, 2, 55, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 125, rfl⟩
  · exact ⟨2, 2, 76, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 170, rfl⟩
  · exact ⟨54, 4, 23, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 75, rfl⟩
  · exact ⟨58, 8, 16, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inl rfl⟩, 70, rfl⟩
  · exact ⟨43, 8, 32, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inl rfl⟩, 85, rfl⟩
  · exact ⟨48, 2, 34, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 90, rfl⟩
  · exact ⟨28, 53, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 110, rfl⟩
  · exact ⟨60, 4, 22, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 78, rfl⟩
  · exact ⟨5, 2, 80, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 179, rfl⟩
  · exact ⟨41, 45, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 99, rfl⟩
  · exact ⟨23, 2, 64, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 145, rfl⟩
  · exact ⟨54, 4, 32, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 90, rfl⟩
  · exact ⟨50, 4, 37, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 97, rfl⟩
  · exact ⟨28, 32, 32, by omega, by omega, by omega, rfl, ⟨5, by omega, Or.inl rfl⟩, 100, rfl⟩
  · exact ⟨83, 2, 8, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 85, rfl⟩
  · exact ⟨20, 4, 70, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 158, rfl⟩
  · exact ⟨77, 2, 16, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 85, rfl⟩
  · exact ⟨80, 2, 14, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 86, rfl⟩
  · exact ⟨5, 4, 88, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 197, rfl⟩
  · exact ⟨35, 61, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 127, rfl⟩
  · exact ⟨18, 8, 73, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inl rfl⟩, 165, rfl⟩
  · exact ⟨70, 2, 28, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 94, rfl⟩
  · exact ⟨29, 4, 68, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 155, rfl⟩
  · exact ⟨29, 71, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 145, rfl⟩
  · exact ⟨55, 4, 44, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 113, rfl⟩
  · exact ⟨10, 2, 92, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 206, rfl⟩
  · exact ⟨60, 41, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 102, rfl⟩

private lemma part3 (n : ℕ) (h1 : 106 ≤ n) (h2 : n ≤ 150) : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ (∃ k : ℕ, 1 ≤ k ∧ (y = 2 ^ k ∨ z = 2 ^ k)) ∧ IsSquare (x ^ 2 + 4 * y ^ 2 + 5 * z ^ 2) := by
  interval_cases n
  · exact ⟨18, 80, 8, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inr rfl⟩, 162, rfl⟩
  · exact ⟨59, 4, 44, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 115, rfl⟩
  · exact ⟨40, 66, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 138, rfl⟩
  · exact ⟨9, 4, 96, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 215, rfl⟩
  · exact ⟨43, 65, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 137, rfl⟩
  · exact ⟨52, 55, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 122, rfl⟩
  · exact ⟨58, 2, 52, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 130, rfl⟩
  · exact ⟨17, 92, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 185, rfl⟩
  · exact ⟨31, 81, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 165, rfl⟩
  · exact ⟨70, 2, 43, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 119, rfl⟩
  · exact ⟨19, 95, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 191, rfl⟩
  · exact ⟨65, 8, 44, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inl rfl⟩, 119, rfl⟩
  · exact ⟨38, 72, 8, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inr rfl⟩, 150, rfl⟩
  · exact ⟨75, 4, 40, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 117, rfl⟩
  · exact ⟨58, 58, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 130, rfl⟩
  · exact ⟨90, 2, 29, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 111, rfl⟩
  · exact ⟨82, 8, 32, by omega, by omega, by omega, rfl, ⟨3, by omega, Or.inl rfl⟩, 110, rfl⟩
  · exact ⟨77, 2, 44, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 125, rfl⟩
  · exact ⟨26, 94, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 190, rfl⟩
  · exact ⟨75, 2, 48, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 131, rfl⟩
  · exact ⟨44, 80, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 166, rfl⟩
  · exact ⟨10, 4, 113, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 253, rfl⟩
  · exact ⟨71, 55, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 131, rfl⟩
  · exact ⟨30, 2, 97, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 219, rfl⟩
  · exact ⟨28, 100, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 202, rfl⟩
  · exact ⟨73, 2, 56, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 145, rfl⟩
  · exact ⟨96, 4, 32, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 120, rfl⟩
  · exact ⟨19, 110, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 221, rfl⟩
  · exact ⟨65, 67, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 149, rfl⟩
  · exact ⟨53, 78, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 165, rfl⟩
  · exact ⟨40, 2, 94, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 214, rfl⟩
  · exact ⟨65, 68, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 151, rfl⟩
  · exact ⟨21, 115, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 231, rfl⟩
  · exact ⟨130, 2, 7, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 131, rfl⟩
  · exact ⟨102, 2, 36, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 130, rfl⟩
  · exact ⟨52, 85, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 178, rfl⟩
  · exact ⟨84, 16, 42, by omega, by omega, by omega, rfl, ⟨4, by omega, Or.inl rfl⟩, 130, rfl⟩
  · exact ⟨95, 4, 44, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 137, rfl⟩
  · exact ⟨122, 2, 20, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 130, rfl⟩
  · exact ⟨78, 2, 65, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 165, rfl⟩
  · exact ⟨40, 2, 104, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inl rfl⟩, 236, rfl⟩
  · exact ⟨35, 108, 4, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inr rfl⟩, 219, rfl⟩
  · exact ⟨45, 101, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 207, rfl⟩
  · exact ⟨125, 4, 20, by omega, by omega, by omega, rfl, ⟨2, by omega, Or.inl rfl⟩, 133, rfl⟩
  · exact ⟨60, 88, 2, by omega, by omega, by omega, rfl, ⟨1, by omega, Or.inr rfl⟩, 186, rfl⟩

theorem OMA.solution : OMA.R_oeis_a343950_R1.H1 := by
  intro n h150 h7
  if hc1 : n ≤ 55 then exact part1 n (by omega) hc1
  else if hc2 : n ≤ 105 then exact part2 n (by omega) hc2
  else exact part3 n (by omega) h150
