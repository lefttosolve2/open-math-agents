import OMAReductions.R_oeis_a075248_R2
import Mathlib.Tactic
-- Step oeis-a075248.R2.H1: hypothesis H1 of reduction oeis-a075248.R2
-- Credit: @ehsanmok
-- Explicit families for 5/n = 1/x + 1/y + 1/z: n even, n = 3m, n = 5m, n = 2, 3, 4 mod 5 (via
-- x = (n + r)/5), and n = 11 mod 30 (x = (n + 4)/5, y = n x / 3, z = n x); together they cover
-- n mod 30 != 1.

theorem OMA.solution : OMA.R_oeis_a075248_R2.H1 := by
  intro n hn h30
  by_cases h2 : n % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact ⟨m, m, 2 * m, by omega, by omega, by omega, by ring⟩
  by_cases h3 : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    exact ⟨m, 2 * m, 6 * m, by omega, by omega, by omega, by ring⟩
  by_cases h5 : n % 5 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 * m := ⟨n / 5, by omega⟩
    exact ⟨2 * m, 3 * m, 6 * m, by omega, by omega, by omega, by ring⟩
  by_cases h54 : n % 5 = 4
  · obtain ⟨k, rfl⟩ : ∃ k, n = 5 * k + 4 := ⟨n / 5, by omega⟩
    exact ⟨k + 1, 2 * (5 * k + 4) * (k + 1), 2 * (5 * k + 4) * (k + 1), by omega, by positivity,
      by positivity, by ring⟩
  by_cases h53 : n % 5 = 3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 5 * k + 3 := ⟨n / 5, by omega⟩
    exact ⟨k + 1, (5 * k + 3) * (k + 1), (5 * k + 3) * (k + 1), by omega, by positivity,
      by positivity, by ring⟩
  by_cases h52 : n % 5 = 2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 10 * k + 7 := ⟨n / 10, by omega⟩
    exact ⟨2 * k + 2, (10 * k + 7) * (2 * k + 2), (10 * k + 7) * (k + 1), by omega, by positivity,
      by positivity, by ring⟩
  have h32 : n % 3 = 2 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 30 * k + 11 := ⟨n / 30, by omega⟩
  exact ⟨6 * k + 3, (30 * k + 11) * (2 * k + 1), (30 * k + 11) * (6 * k + 3), by omega, by positivity,
    by positivity, by ring⟩
