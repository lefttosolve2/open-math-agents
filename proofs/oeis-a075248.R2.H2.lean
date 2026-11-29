import OMAReductions.R_oeis_a075248_R2
import Mathlib.Tactic
-- Step oeis-a075248.R2.H2: hypothesis H2 of reduction oeis-a075248.R2
-- Credit: @ehsanmok
-- Explicit parametric solutions for 5/n with n = 1 mod 30 and n = 0, 3, 5 mod 7: on each residue class n = M t + r the
-- witnesses x, y, z are integer polynomials in t (x = (n + a)/k, then y, z from a divisor of (n x)^2),
-- and the identity is checked by ring.

theorem OMA.solution : OMA.R_oeis_a075248_R2.H2 := by
  intro n hmod hq
  rcases hq with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    have hm : 0 < m := by omega
    exact ⟨2 * m, 5 * m, 70 * m, by omega, by omega, by omega, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 210 * t + 31 := ⟨n / 210, by omega⟩
    exact ⟨7 + 42 * t, 56 + 693 * t + 2205 * t ^ 2, 1736 + 43659 * t + 413343 * t ^ 2 + 1746360 * t ^ 3 + 2778300 * t ^ 4, by positivity, by positivity, by positivity, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 210 * t + 61 := ⟨n / 210, by omega⟩
    exact ⟨14 + 42 * t, 98 + 630 * t + 1008 * t ^ 2, 2989 + 20538 * t + 35280 * t ^ 2, by positivity, by positivity, by positivity, by ring⟩
