import OMAReductions.R_burdzy_twin_peaks_grid_R2

/-!
# Weighted deviations for two roots

Credit: @tyagishubham177
The weights need only be nonnegative. They can couple the roots
arbitrarily, and the centers need not be conditional expectations.
-/

open Finset

private lemma three_steps (x y a b : ℝ) :
    (x - y) ^ 2 ≤ 3 * ((x - a) ^ 2 + (y - b) ^ 2 + (a - b) ^ 2) := by
  nlinarith only [sq_nonneg ((x - a) - (b - y)),
    sq_nonneg ((x - a) - (a - b)), sq_nonneg ((b - y) - (a - b))]

theorem OMA.solution : OMA.R_burdzy_twin_peaks_grid_R2.H1 := by
  intro I V fi fv w X a b t ht hw
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hpos := hw i x y
  by_cases h : t < |X x - X y|
  · rw [if_pos h, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < t ^ 2)).mpr
    have hs : t ^ 2 ≤ (X x - X y) ^ 2 := by
      have hsq := pow_le_pow_left₀ ht.le h.le 2
      rwa [sq_abs] at hsq
    have hi := hs.trans (three_steps (X x) (X y) (a i) (b i))
    nlinarith only [mul_le_mul_of_nonneg_left hi hpos]
  · rw [if_neg h, mul_zero]
    positivity
