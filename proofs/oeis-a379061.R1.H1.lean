import OMAReductions.R_oeis_a379061_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  unfold OMA.R_oeis_a379061_R1.H1
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [h1 m, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hε' : 1 < ε * ((m : ℝ) + 1) := by rwa [div_lt_iff₀ hm1] at hm
    have h' : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have key : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 1) * ((1 + ε) * (n : ℝ)) := by
      nlinarith [mul_lt_mul_of_pos_right hε' hn']
    exact le_of_mul_le_mul_left key hm1
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h2 m).and_eventually (Filter.eventually_ge_atTop 1)).mono ?_
    rintro n ⟨hn, hn1⟩
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hε' : 1 < ε * ((m : ℝ) + 1) := by rwa [div_lt_iff₀ hm1] at hm
    have h' : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have key : ((m : ℝ) + 1) * ((1 - ε) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      nlinarith [mul_lt_mul_of_pos_right hε' hn']
    exact le_of_mul_le_mul_left key hm1
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [h3 m, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hε' : 1 < ε * ((m : ℝ) + 1) := by rwa [div_lt_iff₀ hm1] at hm
    have h' : -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have key : ((m : ℝ) + 1) * ((-1 - ε) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      nlinarith [mul_lt_mul_of_pos_right hε' hn']
    exact le_of_mul_le_mul_left key hm1
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ((h4 m).and_eventually (Filter.eventually_ge_atTop 1)).mono ?_
    rintro n ⟨hn, hn1⟩
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hε' : 1 < ε * ((m : ℝ) + 1) := by rwa [div_lt_iff₀ hm1] at hm
    have h' : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have key : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 1) * ((-1 + ε) * (n : ℝ)) := by
      nlinarith [mul_lt_mul_of_pos_right hε' hn']
    exact le_of_mul_le_mul_left key hm1
