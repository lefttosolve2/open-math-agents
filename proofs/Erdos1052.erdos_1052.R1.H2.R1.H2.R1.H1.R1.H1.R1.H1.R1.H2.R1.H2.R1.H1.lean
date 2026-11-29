import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1:
-- the a = 64 mod 128 layer of the thick 223 family in which 137089 is a repeated prime of n with ODD exponent.
-- This case is impossible, so any bound works: 5 is a simple prime of n (every repeated odd prime is at least 128)
-- and it would have two sources in the product formula, namely 1 + 19 = 20 and 1 + 137089^e (e odd), because
-- 137089 + 1 = 2 * 5 * 13709.  Then 5^2 divides n, so 5 is a repeated prime below 128.

namespace S10E1052F6Odd

-- If 19 is a simple prime of n and 137089 divides n with odd exponent, then 5^2 divides n.
-- The two lemmas used, square_from_two and residue_dvd, are proved in the reduction file that defines this step.
theorem five_sq_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h19 : 19 ∣ n) (h19s : ¬ 19 ^ 2 ∣ n)
    (hr : 137089 ∣ n) (he : n.factorization 137089 % 2 = 1) : 5 ^ 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hp19 : Nat.Prime 19 := by norm_num
  have hpos : 1 ≤ n.factorization 19 :=
    (hp19.pow_dvd_iff_le_factorization hn0).mp (by simpa using h19)
  have hlt := mt (hp19.pow_dvd_iff_le_factorization hn0).mpr h19s
  have heq : n.factorization 19 = 1 := by omega
  refine Fermat6New.square_from_two (p := 5) h hp19 (by norm_num : Nat.Prime 137089) h19 hr
    (by decide) (by decide) ?_ ?_
  · rw [heq]
    decide
  · exact Fermat6New.residue_dvd (d := 1) (by simpa using he) (by decide)

end S10E1052F6Odd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hsq S hS hsizes hadm h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hm hr hodd hf
  exfalso
  have hrn : 137089 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr
  have h19s : ¬ 19 ^ 2 ∣ n := by
    intro hd
    have h128 : 128 ≤ 19 := (hsizes 19 ((hS 19).mpr ⟨by norm_num, by decide, hd⟩)).1
    exact absurd h128 (by decide)
  have h25 := S10E1052F6Odd.five_sq_dvd h h19 h19s hrn hodd
  have h128 : 128 ≤ 5 := (hsizes 5 ((hS 5).mpr ⟨by norm_num, by decide, h25⟩)).1
  exact absurd h128 (by decide)
