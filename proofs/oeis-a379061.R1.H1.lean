import OMAReductions.R_oeis_a379061_R1
import Mathlib

/-!
# Integer-core bridge for `limsup a(n)/n = 1` and `liminf a(n)/n = -1` (OEIS A379061)

Given any `ε > 0`, pick `m : ℕ` with `1 / ((m : ℝ) + 1) < ε`. Casting each of the four
integer inequalities along `1 / (m + 1)` to `ℝ` and dividing by `((m : ℝ) + 1) * (n : ℝ) > 0`
for `n ≥ 1` yields the corresponding `ε`-bound eventually or frequently at `Filter.atTop`.
-/

open Filter

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    filter_upwards [h1 m, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnr : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hn
    have hdiv : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ hn_pos hm1]
      linarith
    have hfrac : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
      field_simp [hm1.ne']
      ring
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ((h2 m).and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
    rintro n ⟨hn, hn1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnr : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hdiv : (m : ℝ) / ((m : ℝ) + 1) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hm1 hn_pos]
      linarith
    have hfrac : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
      field_simp [hm1.ne']
      ring
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    filter_upwards [h3 m, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnr : -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hn
    have hdiv : -(((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤ (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) := by
      rw [← neg_div, div_le_div_iff₀ hm1 hn_pos]
      linarith
    have hfrac : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
      field_simp [hm1.ne']
      ring
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ((h4 m).and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
    rintro n ⟨hn, hn1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnr : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by
      exact_mod_cast hn
    have hdiv : (OMA.S_oeis_a379061.a n : ℝ) / (n : ℝ) ≤ -((m : ℝ) / ((m : ℝ) + 1)) := by
      rw [← neg_div, div_le_div_iff₀ hn_pos hm1]
      linarith
    have hfrac : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
      field_simp [hm1.ne']
      ring
    linarith
