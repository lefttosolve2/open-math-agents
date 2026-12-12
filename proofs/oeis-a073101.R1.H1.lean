import OMAReductions.R_oeis_a073101_R1
import Mathlib.Tactic
-- Step oeis-a073101.R1.H1: hypothesis H1 of reduction oeis-a073101.R1
-- Credit: @ehsanmok
-- Classical Erdos-Straus families for 4/n = 1/x + 1/y + 1/z: n even, n = 3m, n = 3 mod 4,
-- n = 2 mod 3 and n = 5 mod 8 each have an explicit solution; together they cover n mod 24 != 1.

theorem OMA.solution : OMA.R_oeis_a073101_R1.H1 := by
  intro n hn h24
  by_cases h2 : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact ⟨m, 2 * m, 2 * m, by omega, by omega, by omega, by ring⟩
  by_cases h3 : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    exact ⟨m, 4 * m, 12 * m, by omega, by omega, by omega, by ring⟩
  by_cases h4 : n % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    refine ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1), by omega, by positivity,
      by positivity, by ring⟩
  by_cases h32 : n % 3 = 2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    exact ⟨3 * k + 2, k + 1, (3 * k + 2) * (k + 1), by omega, by omega, by positivity, by ring⟩
  by_cases h8 : n % 8 = 5
  · obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 5 := ⟨n / 8, by omega⟩
    exact ⟨2 * k + 2, (8 * k + 5) * (k + 1), 2 * (8 * k + 5) * (k + 1), by omega, by positivity,
      by positivity, by ring⟩
  exfalso
  omega
