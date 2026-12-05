import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1

open Metric

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1.H1 := by
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => ((-2 + (i.val : ℝ) / n : ℝ) : ℂ), ?_⟩
  rintro x ⟨hre, him⟩
  rw [abs_le] at hre
  set t : ℝ := (x.re + 2) * n with ht
  have ht0 : 0 ≤ t := mul_nonneg (by linarith [hre.1]) hn'.le
  have ht4 : t ≤ 4 * n := mul_le_mul_of_nonneg_right (by linarith [hre.2]) hn'.le
  have hk : ⌊t⌋₊ < 4 * n + 1 := by
    have h1 : ⌊t⌋₊ ≤ 4 * n := Nat.floor_le_of_le (by exact_mod_cast ht4)
    omega
  rw [Set.mem_iUnion]
  refine ⟨⟨⌊t⌋₊, hk⟩, ?_⟩
  rw [mem_closedBall, Complex.dist_eq]
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have e : x.re - (-2 + (⌊t⌋₊ : ℝ) / n) = (t - ⌊t⌋₊) / n := by
    rw [ht]
    field_simp
    ring
  have h1 := Nat.floor_le ht0
  have h2 := Nat.lt_floor_add_one t
  have h3 : |x.re - (-2 + (⌊t⌋₊ : ℝ) / n)| ≤ 1 / n := by
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hn'.le)]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have e2 : (2:ℝ) / n = 1 / n + 1 / n := by ring
  rw [e2]
  exact add_le_add h3 him
