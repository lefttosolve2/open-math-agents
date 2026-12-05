import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q h0 h1 hd
  have hq0 : (0 : ℚ) < q := by exact_mod_cast h0
  have hq1 : q < 1 := by exact_mod_cast h1
  have hmul : q * q.den = q.num := Rat.mul_den_eq_num q
  have hn0 : 0 < q.num := Rat.num_pos.mpr hq0
  have hdpos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hnd : (q.num : ℚ) < q.den := by rw [← hmul]; nlinarith
  have hnd' : q.num < (q.den : ℤ) := by exact_mod_cast hnd
  have hden1 : 1 ≤ q.den := q.den_pos
  have key : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hval : q = 1 / 2 ∨ q = 1 / 3 ∨ q = 2 / 3 := by
    generalize hD : q.den = D at hnd' hden1 hd key
    generalize hN : q.num = N at hn0 hnd' key
    interval_cases D <;> interval_cases N <;> rw [key] <;> norm_num
  rcases hval with rfl | rfl | rfl
  · refine ⟨2, by norm_num, ?_⟩
    rw [Nat.totient_prime Nat.prime_two]; norm_num
  · refine ⟨6, by norm_num, ?_⟩
    rw [show Nat.totient 6 = 2 by decide]; norm_num
  · refine ⟨3, by norm_num, ?_⟩
    rw [Nat.totient_prime Nat.prime_three]; norm_num
