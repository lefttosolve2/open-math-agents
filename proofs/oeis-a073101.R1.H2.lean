import OMAReductions.R_oeis_a073101_R1
import Mathlib.Tactic
-- Step oeis-a073101.R1.H2: hypothesis H2 of reduction oeis-a073101.R1
-- Credit: @ehsanmok
-- Explicit parametric solutions for 4/n with n = 1 mod 24 and n = 0, 2, 3 mod 5: on each residue class n = M t + r the
-- witnesses x, y, z are integer polynomials in t (x = (n + a)/k, then y, z from a divisor of (n x)^2),
-- and the identity is checked by ring.

theorem OMA.solution : OMA.R_oeis_a073101_R1.H2 := by
  intro n hmod hq
  rcases hq with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 * m := ⟨n / 5, by omega⟩
    have hm : 0 < m := by omega
    exact ⟨2 * m, 4 * m, 20 * m, by omega, by omega, by omega, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 120 * t + 97 := ⟨n / 120, by omega⟩
    exact ⟨25 + 30 * t, 810 + 1970 * t + 1200 * t ^ 2, 392850 + 1912870 * t + 3493740 * t ^ 2 + 2836800 * t ^ 3 + 864000 * t ^ 4, by positivity, by positivity, by positivity, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 120 * t + 73 := ⟨n / 120, by omega⟩
    exact ⟨20 + 30 * t, 220 + 690 * t + 540 * t ^ 2, 4015 + 13170 * t + 10800 * t ^ 2, by positivity, by positivity, by positivity, by ring⟩
