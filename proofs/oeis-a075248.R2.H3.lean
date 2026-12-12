import OMAReductions.R_oeis_a075248_R2
import Mathlib.Tactic
-- Step oeis-a075248.R2.H3: hypothesis H3 of reduction oeis-a075248.R2
-- Credit: @ehsanmok
-- Explicit parametric solutions for 5/n with n = 1 mod 30 and n = 0, 7, 8 mod 11: on each residue class n = M t + r the
-- witnesses x, y, z are integer polynomials in t (x = (n + a)/k, then y, z from a divisor of (n x)^2),
-- and the identity is checked by ring.

theorem OMA.solution : OMA.R_oeis_a075248_R2.H3 := by
  intro n hmod hq
  rcases hq with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 11 * m := ⟨n / 11, by omega⟩
    have hm : 0 < m := by omega
    exact ⟨3 * m, 9 * m, 99 * m, by omega, by omega, by omega, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 330 * t + 271 := ⟨n / 330, by omega⟩
    exact ⟨55 + 66 * t, 3729 + 9009 * t + 5445 * t ^ 2, 5052795 + 24423399 * t + 44274879 * t ^ 2 + 35675640 * t ^ 3 + 10781100 * t ^ 4, by positivity, by positivity, by positivity, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 330 * t + 151 := ⟨n / 330, by omega⟩
    exact ⟨33 + 66 * t, 363 + 1518 * t + 1584 * t ^ 2, 18271 + 79794 * t + 87120 * t ^ 2, by positivity, by positivity, by positivity, by ring⟩
