import OMAStatements.S_mo_358964
import Mathlib

namespace OMA.P358964

open OMA.S_mo_358964

theorem solution_aux (xf yf a : ℝ) (ha : 0 < a) (hc : xf ^ 2 + yf ^ 2 < 4 * a ^ 2) (x y : ℝ) :
    (P xf yf x y a = 0 ↔
      Real.sqrt (x ^ 2 + y ^ 2) + Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) = 2 * a) := by
  set r1 := Real.sqrt (x ^ 2 + y ^ 2) with hr1
  set r2 := Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) with hr2
  have h1 : r1 ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : r2 ^ 2 = (x - xf) ^ 2 + (y - yf) ^ 2 := Real.sq_sqrt (by positivity)
  have hr1n : 0 ≤ r1 := Real.sqrt_nonneg _
  have hr2n : 0 ≤ r2 := Real.sqrt_nonneg _
  set u := 2 * xf * x + 2 * yf * y - xf ^ 2 - yf ^ 2 with hu
  have hdiff : r1 ^ 2 - r2 ^ 2 = u := by
    rw [h1, h2, hu]
    ring
  have hP : P xf yf x y a = (4 * a * r1) ^ 2 - (4 * a ^ 2 + u) ^ 2 := by
    unfold P
    rw [mul_pow, h1, hu]
    ring
  -- triangle inequality: (r1 - r2)^2 <= xf^2 + yf^2
  have hdot : x * (x - xf) + y * (y - yf) ≤ r1 * r2 := by
    have hsq : (x * (x - xf) + y * (y - yf)) ^ 2 ≤ (r1 * r2) ^ 2 := by
      rw [mul_pow, h1, h2]
      nlinarith [sq_nonneg (x * (y - yf) - y * (x - xf))]
    have hR : 0 ≤ r1 * r2 := mul_nonneg hr1n hr2n
    by_contra hlt
    push_neg at hlt
    nlinarith
  have htri : (r1 - r2) ^ 2 < 4 * a ^ 2 := by
    have : (r1 - r2) ^ 2 ≤ xf ^ 2 + yf ^ 2 := by
      nlinarith [hdot, h1, h2]
    linarith
  rw [hP]
  constructor
  · intro h0
    have hfac : (4 * a * r1 - (4 * a ^ 2 + u)) * (4 * a * r1 + (4 * a ^ 2 + u)) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp hfac with hA | hB
    · -- r2^2 = (r1 - 2a)^2
      have hsq : (r2 - (2 * a - r1)) * (r2 + (2 * a - r1)) = 0 := by
        have hu' : u = 4 * a * r1 - 4 * a ^ 2 := by linarith
        linear_combination (-1 : ℝ) * hdiff - hu'
      rcases mul_eq_zero.mp hsq with h | h
      · linarith
      · exfalso
        have : r1 - r2 = 2 * a := by linarith
        nlinarith [htri, this]
    · have hsq : (r2 - (r1 + 2 * a)) * (r2 + (r1 + 2 * a)) = 0 := by
        have hu' : u = -(4 * a * r1) - 4 * a ^ 2 := by linarith
        linear_combination (-1 : ℝ) * hdiff - hu'
      rcases mul_eq_zero.mp hsq with h | h
      · exfalso
        have : r2 - r1 = 2 * a := by linarith
        nlinarith [htri, this]
      · exfalso
        linarith
  · intro hsum
    have hr2' : r2 = 2 * a - r1 := by linarith
    have hu' : u = 4 * a * r1 - 4 * a ^ 2 := by
      rw [← hdiff, hr2']
      ring
    rw [hu']
    ring

end OMA.P358964

theorem OMA.solution : type_of% @OMA.S_mo_358964.main := by
  intro xf yf a ha hc x y
  exact OMA.P358964.solution_aux xf yf a ha hc x y
