import OMAReductions.R_oeis_a060355_R1
import Mathlib.Tactic
-- Step oeis-a060355.R1.H1: hypothesis H1 of reduction oeis-a060355.R1
-- Credit: @ehsanmok
-- Under the residue condition, one of n, n+1, n+2 is 2 mod 4, so 2 divides it exactly once, so it is not powerful.

namespace OMA.Aoeis_a060355H1

open OMA.S_oeis_a060355

theorem np (n : ℕ) (h : n % 4 = 2) : ¬ IsPowerful n := by
  rintro ⟨-, h'⟩
  have h2 := Nat.mod_eq_zero_of_dvd (h' 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero (by omega)))
  norm_num at h2
  omega

end OMA.Aoeis_a060355H1

open OMA.S_oeis_a060355 OMA.Aoeis_a060355H1

theorem OMA.solution : OMA.R_oeis_a060355_R1.H1 := by
  intro n hn ⟨ha, hb, hc⟩
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 by omega) with h | h | h
  · exact np (n + 2) (by omega) hc
  · exact np (n + 1) (by omega) hb
  · exact np n h ha
