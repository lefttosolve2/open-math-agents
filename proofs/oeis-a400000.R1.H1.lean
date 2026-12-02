import OMAReductions.R_oeis_a400000_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a400000_R1.H1 := by
  unfold OMA.R_oeis_a400000_R1.H1
  intro h a ha ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h a ha m, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ((m : ℝ) + 1) * (((∑ k ∈ Finset.range n, a k : ℕ) : ℕ) : ℝ) ≤ (3 * ((m : ℝ) + 1) + 1) * (n : ℝ) := by
    exact_mod_cast hn
  have hε' : 1 < ε * ((m : ℝ) + 1) := by rwa [div_lt_iff₀ hm1] at hm
  rw [div_le_iff₀ hn']
  have key : ((m : ℝ) + 1) * (((∑ k ∈ Finset.range n, a k : ℕ) : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * ((3 + ε) * (n : ℝ)) := by
    nlinarith [mul_lt_mul_of_pos_right hε' hn']
  exact le_of_mul_le_mul_left key hm1
