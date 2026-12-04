import OMAReductions.R_oeis_a339929_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a339929_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    have : (0 : ℝ) < k := this.trans hk
    exact_mod_cast this
  obtain ⟨B, hB⟩ := h k hk1
  refine ⟨max B 1, fun n hn1 hn2 => ?_⟩
  have h1 := hB n ((le_max_left B 1).trans hn1) ((le_max_left B 1).trans hn2)
  have han_pos : (0 : ℝ) < (OMA.S_oeis_a339929.a n : ℝ) := by
    have : 1 ≤ OMA.S_oeis_a339929.a n := (le_max_right B 1).trans hn1
    exact_mod_cast this
  have hle1 : (k : ℝ) * (OMA.S_oeis_a339929.a (n + 1) : ℝ) ≤
      ((k : ℝ) + 1) * (OMA.S_oeis_a339929.a n : ℝ) := by
    exact_mod_cast h1.1
  have hle2 : (k : ℝ) * (OMA.S_oeis_a339929.a n : ℝ) ≤
      ((k : ℝ) + 1) * (OMA.S_oeis_a339929.a (n + 1) : ℝ) := by
    exact_mod_cast h1.2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h1k : 1 < ε * k := (div_lt_iff₀ hε).mp hk |>.trans_eq (mul_comm _ _)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ han_pos]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ han_pos]
    nlinarith
