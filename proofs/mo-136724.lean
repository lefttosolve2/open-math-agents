import OMAStatements.S_mo_136724
import Mathlib

namespace OMA.P_mo_136724

open Real OMA.S_mo_136724

lemma arcosh_le_log {x q s : ℝ} (hx : 0 < x) (hq : x ≤ q) (hs : 0 ≤ s)
    (hqs : q ^ 2 - 1 ≤ s ^ 2) : arcosh x ≤ log (q + s) := by
  unfold arcosh
  apply log_le_log (by positivity)
  apply add_le_add hq
  rw [sqrt_le_left hs]
  nlinarith

lemma log_le_arcosh {x p s : ℝ} (hp : 0 < p) (hpx : p ≤ x) (hs : 0 ≤ s)
    (hs2 : s ^ 2 ≤ x ^ 2 - 1) : log (p + s) ≤ arcosh x := by
  unfold arcosh
  apply log_le_log (by positivity)
  apply add_le_add hpx
  exact le_sqrt_of_sq_le hs2

lemma log_upper {z : ℝ} (hz : 0 < z) : log z ≤ 0.6931471808 + (z / 2 - 1) := by
  have h1 : log z = log 2 + log (z / 2) := by
    rw [← log_mul (by norm_num) (by positivity)]; ring_nf
  have h2 := log_le_sub_one_of_pos (show 0 < z / 2 by positivity)
  have h3 := log_two_lt_d9
  linarith

lemma log_lower {z : ℝ} (hz : 0 < z) : 0.6931471803 + (1 - 2 / z) ≤ log z := by
  have h1 : log z = log 2 + log (z / 2) := by
    rw [← log_mul (by norm_num) (by positivity)]; ring_nf
  have h2 := one_sub_inv_le_log_of_pos (show 0 < z / 2 by positivity)
  have h3 := log_two_gt_d9
  rw [inv_div] at h2
  linarith

lemma target_bound : (19.73 : ℝ) < regularPolygonPerimeter 12 (4 * π) := by
  unfold regularPolygonPerimeter
  have hc : cos (π / 12) = √2 * (1 + √3) / 4 := by
    rw [show π / 12 = π / 3 - π / 4 by ring, cos_sub, cos_pi_div_three, sin_pi_div_three,
      cos_pi_div_four, sin_pi_div_four]
    ring
  have hy : ((((12 : ℕ) : ℝ) - 2) * π - 4 * π) / (2 * ((12 : ℕ) : ℝ)) = π / 4 := by
    push_cast; ring
  rw [hy, sin_pi_div_four]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hx : cos (π / ((12 : ℕ) : ℝ)) / (√2 / 2) = (1 + √3) / 2 := by
    rw [show ((12 : ℕ) : ℝ) = 12 by norm_num, hc]
    field_simp
    norm_num
  rw [hx]
  have h3 : (1.732 : ℝ) ≤ √3 := by
    rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hl := log_le_arcosh (x := (1 + √3) / 2) (p := 1.366) (s := 0.9305) (by norm_num)
    (by linarith) (by norm_num) (by
      have : ((1 + √3) / 2) ^ 2 - 1 = √3 / 2 := by
        have := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
        nlinarith
      rw [this]; linarith)
  have hl2 := log_lower (z := 1.366 + 0.9305) (by norm_num)
  push_cast
  norm_num at hl hl2 ⊢
  linarith

lemma big_bound :
    regularPolygonPerimeter 16 (4 * π - 4 * (π / 10000)) < 19.071 := by
  unfold regularPolygonPerimeter
  have hy : ((((16 : ℕ) : ℝ) - 2) * π - (4 * π - 4 * (π / 10000))) / (2 * ((16 : ℕ) : ℝ))
      = π / 2 - (3 * (π / 16) - π / 80000) := by
    push_cast; ring
  rw [hy, sin_pi_div_two_sub, show ((16 : ℕ) : ℝ) = 16 by norm_num]
  have hpi := pi_gt_three
  have hcle : cos (3 * (π / 16)) ≤ cos (3 * (π / 16) - π / 80000) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [cos_three_mul, cos_pi_div_sixteen] at hcle
  rw [cos_pi_div_sixteen]
  set r := √(2 + √2) with hr
  have h2 : (1.41421 : ℝ) ≤ √2 := by
    rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr1 : (1.8477 : ℝ) ≤ r := by
    rw [hr, le_sqrt (by norm_num) (by positivity)]; nlinarith
  set c := √(2 + r) / 2 with hc
  have hc2 : c ^ 2 = (2 + r) / 4 := by
    rw [hc, div_pow, sq_sqrt (by positivity)]; norm_num
  have hcpos : 0 < c := by positivity
  have hden : 0 < 4 * c ^ 3 - 3 * c := by
    have : 4 * c ^ 3 - 3 * c = c * (r - 1) := by rw [show c ^ 3 = c * c ^ 2 by ring, hc2]; ring
    rw [this]; apply mul_pos hcpos; linarith
  have hspos : 0 < cos (3 * (π / 16) - π / 80000) := lt_of_lt_of_le hden hcle
  have hx : c / cos (3 * (π / 16) - π / 80000) ≤ 1.1797 := by
    rw [div_le_iff₀ hspos]
    have : c ≤ 1.1797 * (4 * c ^ 3 - 3 * c) := by
      have : 4 * c ^ 3 - 3 * c = c * (r - 1) := by
        rw [show c ^ 3 = c * c ^ 2 by ring, hc2]; ring
      rw [this]; nlinarith
    nlinarith
  have hb := arcosh_le_log (x := c / cos (3 * (π / 16) - π / 80000)) (q := 1.1797) (s := 0.6259)
    (by positivity) hx (by norm_num) (by norm_num)
  have hb2 := log_upper (z := 1.1797 + 0.6259) (by norm_num)
  norm_num at hb hb2 ⊢
  linarith

lemma small_bound : regularPolygonPerimeter 3 (π / 10000) < 0.122 := by
  unfold regularPolygonPerimeter
  have hy : ((((3 : ℕ) : ℝ) - 2) * π - π / 10000) / (2 * ((3 : ℕ) : ℝ))
      = π / 6 - π / 60000 := by
    push_cast; ring
  rw [hy, show ((3 : ℕ) : ℝ) = 3 by norm_num, cos_pi_div_three, sin_sub, sin_pi_div_six,
    cos_pi_div_six]
  set w := π / 60000 with hw
  have hpi := pi_lt_d2
  have hpi3 := pi_gt_three
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 0.0000525 := by rw [hw]; linarith
  have hcw := one_sub_sq_div_two_le_cos (x := w)
  have hsw := sin_le hw0
  have h3 : √3 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hsw0 : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi hw0 (by linarith)
  have hs : (0.49994 : ℝ) ≤ 1 / 2 * cos w - √3 / 2 * sin w := by
    have : √3 / 2 * sin w ≤ sin w := by nlinarith [sqrt_nonneg 3]
    nlinarith
  have hx : 1 / 2 / (1 / 2 * cos w - √3 / 2 * sin w) ≤ 1.0002 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hb := arcosh_le_log (x := 1 / 2 / (1 / 2 * cos w - √3 / 2 * sin w)) (q := 1.0002)
    (s := 0.0201) (by apply div_pos (by norm_num); linarith) hx (by norm_num) (by norm_num)
  have hb2 := log_le_sub_one_of_pos (show (0 : ℝ) < 1.0002 + 0.0201 by norm_num)
  norm_num at hb hb2 ⊢
  linarith

end OMA.P_mo_136724

open OMA.P_mo_136724 OMA.S_mo_136724 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136724.main) := by
  intro h
  have hpi := Real.pi_gt_three
  have key := h 2 le_rfl 5 ![16, 3, 3, 3, 3] (by intro j; fin_cases j <;> decide)
    (by simp [Fin.sum_univ_five])
    ![4 * Real.pi - 4 * (Real.pi / 10000), Real.pi / 10000, Real.pi / 10000, Real.pi / 10000,
      Real.pi / 10000]
    (by intro j; fin_cases j <;> simp <;> linarith)
    (by intro j; fin_cases j <;> simp <;> linarith)
    (by simp [Fin.sum_univ_five]; ring)
  unfold rho at key
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at key
  have e1 : (8 * 2 - 4 : ℕ) = 12 := by norm_num
  have e2 : 2 * Real.pi * (2 * ((2 : ℕ) : ℝ) - 2) = 4 * Real.pi := by push_cast; ring
  rw [e1, e2] at key
  have := target_bound
  have := big_bound
  have := small_bound
  linarith
