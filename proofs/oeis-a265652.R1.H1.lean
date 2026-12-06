import OMAReductions.R_oeis_a265652_R1
import Mathlib.Tactic

open OMA.S_oeis_a265652

private lemma part1 (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 50) (hn2 : m ≠ 2) (hn5 : m ≠ 5) : ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m := by
  interval_cases m
  · exact ⟨1, 1, by omega, by omega, by decide⟩
  · omega
  · exact ⟨2, 1, by omega, by omega, by decide⟩
  · exact ⟨3, 1, by omega, by omega, by decide⟩
  · omega
  · exact ⟨3, 2, by omega, by omega, by decide⟩
  · exact ⟨4, 1, by omega, by omega, by decide⟩
  · exact ⟨5, 2, by omega, by omega, by decide⟩
  · exact ⟨5, 3, by omega, by omega, by decide⟩
  · exact ⟨4, 3, by omega, by omega, by decide⟩
  · exact ⟨7, 3, by omega, by omega, by decide⟩
  · exact ⟨5, 4, by omega, by omega, by decide⟩
  · exact ⟨7, 5, by omega, by omega, by decide⟩
  · exact ⟨7, 4, by omega, by omega, by decide⟩
  · exact ⟨8, 1, by omega, by omega, by decide⟩
  · exact ⟨6, 4, by omega, by omega, by decide⟩
  · exact ⟨6, 5, by omega, by omega, by decide⟩
  · exact ⟨8, 3, by omega, by omega, by decide⟩
  · exact ⟨7, 6, by omega, by omega, by decide⟩
  · exact ⟨8, 5, by omega, by omega, by decide⟩
  · exact ⟨9, 6, by omega, by omega, by decide⟩
  · exact ⟨8, 7, by omega, by omega, by decide⟩
  · exact ⟨11, 6, by omega, by omega, by decide⟩
  · exact ⟨8, 6, by omega, by omega, by decide⟩
  · exact ⟨10, 7, by omega, by omega, by decide⟩
  · exact ⟨11, 8, by omega, by omega, by decide⟩
  · exact ⟨9, 8, by omega, by omega, by decide⟩
  · exact ⟨12, 1, by omega, by omega, by decide⟩
  · exact ⟨11, 10, by omega, by omega, by decide⟩
  · exact ⟨10, 8, by omega, by omega, by decide⟩
  · exact ⟨13, 10, by omega, by omega, by decide⟩
  · exact ⟨15, 6, by omega, by omega, by decide⟩
  · exact ⟨12, 5, by omega, by omega, by decide⟩
  · exact ⟨16, 3, by omega, by omega, by decide⟩
  · exact ⟨12, 7, by omega, by omega, by decide⟩
  · exact ⟨12, 8, by omega, by omega, by decide⟩
  · exact ⟨12, 9, by omega, by omega, by decide⟩
  · exact ⟨15, 8, by omega, by omega, by decide⟩
  · exact ⟨12, 11, by omega, by omega, by decide⟩
  · exact ⟨16, 6, by omega, by omega, by decide⟩
  · exact ⟨13, 12, by omega, by omega, by decide⟩
  · exact ⟨16, 11, by omega, by omega, by decide⟩
  · exact ⟨12, 10, by omega, by omega, by decide⟩
  · exact ⟨16, 13, by omega, by omega, by decide⟩
  · exact ⟨17, 12, by omega, by omega, by decide⟩
  · exact ⟨16, 10, by omega, by omega, by decide⟩
  · exact ⟨15, 14, by omega, by omega, by decide⟩
  · exact ⟨15, 12, by omega, by omega, by decide⟩
  · exact ⟨14, 12, by omega, by omega, by decide⟩
  · exact ⟨18, 11, by omega, by omega, by decide⟩

private lemma part2 (m : ℕ) (h1 : 51 ≤ m) (h2 : m ≤ 100) (hn2 : m ≠ 2) (hn5 : m ≠ 5) : ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m := by
  interval_cases m
  · exact ⟨18, 8, by omega, by omega, by decide⟩
  · exact ⟨16, 12, by omega, by omega, by decide⟩
  · exact ⟨20, 11, by omega, by omega, by decide⟩
  · exact ⟨16, 15, by omega, by omega, by decide⟩
  · exact ⟨18, 12, by omega, by omega, by decide⟩
  · exact ⟨18, 17, by omega, by omega, by decide⟩
  · exact ⟨22, 14, by omega, by omega, by decide⟩
  · exact ⟨19, 18, by omega, by omega, by decide⟩
  · exact ⟨18, 15, by omega, by omega, by decide⟩
  · exact ⟨18, 14, by omega, by omega, by decide⟩
  · exact ⟨20, 19, by omega, by omega, by decide⟩
  · exact ⟨21, 16, by omega, by omega, by decide⟩
  · exact ⟨20, 12, by omega, by omega, by decide⟩
  · exact ⟨22, 16, by omega, by omega, by decide⟩
  · exact ⟨23, 20, by omega, by omega, by decide⟩
  · exact ⟨20, 16, by omega, by omega, by decide⟩
  · exact ⟨18, 16, by omega, by omega, by decide⟩
  · exact ⟨27, 21, by omega, by omega, by decide⟩
  · exact ⟨24, 9, by omega, by omega, by decide⟩
  · exact ⟨26, 16, by omega, by omega, by decide⟩
  · exact ⟨24, 11, by omega, by omega, by decide⟩
  · exact ⟨22, 18, by omega, by omega, by decide⟩
  · exact ⟨21, 20, by omega, by omega, by decide⟩
  · exact ⟨32, 11, by omega, by omega, by decide⟩
  · exact ⟨22, 20, by omega, by omega, by decide⟩
  · exact ⟨24, 16, by omega, by omega, by decide⟩
  · exact ⟨24, 17, by omega, by omega, by decide⟩
  · exact ⟨20, 18, by omega, by omega, by decide⟩
  · exact ⟨24, 19, by omega, by omega, by decide⟩
  · exact ⟨24, 15, by omega, by omega, by decide⟩
  · exact ⟨24, 14, by omega, by omega, by decide⟩
  · exact ⟨32, 19, by omega, by omega, by decide⟩
  · exact ⟨24, 23, by omega, by omega, by decide⟩
  · exact ⟨30, 8, by omega, by omega, by decide⟩
  · exact ⟨29, 28, by omega, by omega, by decide⟩
  · exact ⟨28, 25, by omega, by omega, by decide⟩
  · exact ⟨24, 18, by omega, by omega, by decide⟩
  · exact ⟨24, 21, by omega, by omega, by decide⟩
  · exact ⟨28, 22, by omega, by omega, by decide⟩
  · exact ⟨25, 24, by omega, by omega, by decide⟩
  · exact ⟨28, 20, by omega, by omega, by decide⟩
  · exact ⟨28, 18, by omega, by omega, by decide⟩
  · exact ⟨24, 22, by omega, by omega, by decide⟩
  · exact ⟨32, 21, by omega, by omega, by decide⟩
  · exact ⟨24, 20, by omega, by omega, by decide⟩
  · exact ⟨27, 24, by omega, by omega, by decide⟩
  · exact ⟨30, 25, by omega, by omega, by decide⟩
  · exact ⟨32, 20, by omega, by omega, by decide⟩
  · exact ⟨26, 24, by omega, by omega, by decide⟩
  · exact ⟨30, 16, by omega, by omega, by decide⟩

private lemma part3 (m : ℕ) (h1 : 101 ≤ m) (h2 : m ≤ 150) (hn2 : m ≠ 2) (hn5 : m ≠ 5) : ∃ n k : ℕ, 1 ≤ k ∧ k ≤ n ∧ T n k = m := by
  interval_cases m
  · exact ⟨30, 29, by omega, by omega, by decide⟩
  · exact ⟨32, 26, by omega, by omega, by decide⟩
  · exact ⟨31, 30, by omega, by omega, by decide⟩
  · exact ⟨33, 24, by omega, by omega, by decide⟩
  · exact ⟨30, 22, by omega, by omega, by decide⟩
  · exact ⟨36, 10, by omega, by omega, by decide⟩
  · exact ⟨34, 28, by omega, by omega, by decide⟩
  · exact ⟨30, 27, by omega, by omega, by decide⟩
  · exact ⟨28, 24, by omega, by omega, by decide⟩
  · exact ⟨33, 32, by omega, by omega, by decide⟩
  · exact ⟨30, 26, by omega, by omega, by decide⟩
  · exact ⟨32, 28, by omega, by omega, by decide⟩
  · exact ⟨38, 28, by omega, by omega, by decide⟩
  · exact ⟨34, 32, by omega, by omega, by decide⟩
  · exact ⟨36, 16, by omega, by omega, by decide⟩
  · exact ⟨33, 30, by omega, by omega, by decide⟩
  · exact ⟨38, 24, by omega, by omega, by decide⟩
  · exact ⟨36, 27, by omega, by omega, by decide⟩
  · exact ⟨36, 21, by omega, by omega, by decide⟩
  · exact ⟨30, 24, by omega, by omega, by decide⟩
  · exact ⟨36, 25, by omega, by omega, by decide⟩
  · exact ⟨36, 31, by omega, by omega, by decide⟩
  · exact ⟨34, 30, by omega, by omega, by decide⟩
  · exact ⟨36, 22, by omega, by omega, by decide⟩
  · exact ⟨30, 28, by omega, by omega, by decide⟩
  · exact ⟨36, 20, by omega, by omega, by decide⟩
  · exact ⟨40, 37, by omega, by omega, by decide⟩
  · exact ⟨37, 36, by omega, by omega, by decide⟩
  · exact ⟨38, 30, by omega, by omega, by decide⟩
  · exact ⟨36, 26, by omega, by omega, by decide⟩
  · exact ⟨41, 40, by omega, by omega, by decide⟩
  · exact ⟨32, 30, by omega, by omega, by decide⟩
  · exact ⟨42, 37, by omega, by omega, by decide⟩
  · exact ⟨43, 36, by omega, by omega, by decide⟩
  · exact ⟨36, 33, by omega, by omega, by decide⟩
  · exact ⟨42, 35, by omega, by omega, by decide⟩
  · exact ⟨40, 33, by omega, by omega, by decide⟩
  · exact ⟨36, 35, by omega, by omega, by decide⟩
  · exact ⟨40, 28, by omega, by omega, by decide⟩
  · exact ⟨36, 28, by omega, by omega, by decide⟩
  · exact ⟨40, 34, by omega, by omega, by decide⟩
  · exact ⟨36, 34, by omega, by omega, by decide⟩
  · exact ⟨39, 36, by omega, by omega, by decide⟩
  · exact ⟨40, 30, by omega, by omega, by decide⟩
  · exact ⟨40, 39, by omega, by omega, by decide⟩
  · exact ⟨49, 40, by omega, by omega, by decide⟩
  · exact ⟨36, 32, by omega, by omega, by decide⟩
  · exact ⟨38, 36, by omega, by omega, by decide⟩
  · exact ⟨46, 45, by omega, by omega, by decide⟩
  · exact ⟨50, 24, by omega, by omega, by decide⟩

theorem OMA.solution : OMA.R_oeis_a265652_R1.H1 := by
  intro m h150 h0 hn2 hn5
  if hc1 : m ≤ 50 then exact part1 m (by omega) hc1 hn2 hn5
  else if hc2 : m ≤ 100 then exact part2 m (by omega) hc2 hn2 hn5
  else exact part3 m (by omega) h150 hn2 hn5
