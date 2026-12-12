import OMAReductions.R_oeis_a073101_R1
import Mathlib.Tactic
-- Step oeis-a073101.R1.H3: hypothesis H3 of reduction oeis-a073101.R1
-- Credit: @ehsanmok
-- Explicit parametric solutions for 4/n with n = 1 mod 24 and n = 0, 3, 5, 6 mod 7: on each residue class n = M t + r the
-- witnesses x, y, z are integer polynomials in t (x = (n + a)/k, then y, z from a divisor of (n x)^2),
-- and the identity is checked by ring.

theorem OMA.solution : OMA.R_oeis_a073101_R1.H3 := by
  intro n hmod hq
  rcases hq with h | h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
    have hm : 0 < m := by omega
    exact ⟨2 * m, 15 * m, 210 * m, by omega, by omega, by omega, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 168 * t + 73 := ⟨n / 168, by omega⟩
    exact ⟨20 + 42 * t, 219 + 942 * t + 1008 * t ^ 2, 4380 + 28038 * t + 59724 * t ^ 2 + 42336 * t ^ 3, by positivity, by positivity, by positivity, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 168 * t + 145 := ⟨n / 168, by omega⟩
    exact ⟨38 + 42 * t, 798 + 1794 * t + 1008 * t ^ 2, 57855 + 197097 * t + 223776 * t ^ 2 + 84672 * t ^ 3, by positivity, by positivity, by positivity, by ring⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 168 * t + 97 := ⟨n / 168, by omega⟩
    exact ⟨26 + 42 * t, 364 + 1212 * t + 1008 * t ^ 2, 35308 + 178716 * t + 301392 * t ^ 2 + 169344 * t ^ 3, by positivity, by positivity, by positivity, by ring⟩
