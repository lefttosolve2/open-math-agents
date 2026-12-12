import OMAReductions.R_oeis_a060355_R1
import Mathlib.Tactic
-- Step oeis-a060355.R1.H2: hypothesis H2 of reduction oeis-a060355.R1
-- Credit: @ehsanmok
-- Under the residue condition, one of n, n+1, n+2 is 3 or 6 mod 9, so 3 divides it exactly once, so it is not powerful.

namespace OMA.Aoeis_a060355H2

open OMA.S_oeis_a060355

theorem np (n : ℕ) (h : n % 9 = 3 ∨ n % 9 = 6) : ¬ IsPowerful n := by
  rintro ⟨-, h'⟩
  have h3 := Nat.mod_eq_zero_of_dvd (h' 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero (by omega)))
  norm_num at h3
  omega

end OMA.Aoeis_a060355H2

open OMA.S_oeis_a060355 OMA.Aoeis_a060355H2

theorem OMA.solution : OMA.R_oeis_a060355_R1.H2 := by
  intro n h0 h7 h8 ⟨ha, hb, hc⟩
  have : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 := by omega
  rcases this with h | h | h | h | h | h
  · exact np (n + 2) (by omega) hc
  · exact np (n + 1) (by omega) hb
  · exact np n (by omega) ha
  · exact np (n + 2) (by omega) hc
  · exact np (n + 1) (by omega) hb
  · exact np n (by omega) ha
