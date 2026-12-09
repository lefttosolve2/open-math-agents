import OMAStatements.S_mse_2780582
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2780582.main := by
  intro x y z hx hy hz
  have hx0 := hx.ne'
  have hy0 := hy.ne'
  have hz0 := hz.ne'
  constructor
  · rintro ⟨h1, h2, h3⟩
    have s1 : 1 / x + 1 / y + 1 / z = 3 / 2014 := by linarith
    have c1 : z * (1 / z) = 1 := mul_one_div_cancel hz0
    have c2 : x * (1 / x) = 1 := mul_one_div_cancel hx0
    have c3 : y * (1 / y) = 1 := mul_one_div_cancel hy0
    rw [show 1 / z = 1 / 2014 - 2 * x + 2 * y by linarith] at c1
    rw [show 1 / x = 1 / 2014 - 2 * y + 2 * z by linarith] at c2
    rw [show 1 / y = 1 / 2014 - 2 * z + 2 * x by linarith] at c3
    have hs : x + y + z = 6042 := by linarith
    have hq : x * y + y * z + z * x = x * y * z * (3 / 2014) := by
      rw [← s1]
      field_simp
      ring
    have key : z * (x - y) ^ 2 + x * (y - z) ^ 2 + y * (z - x) ^ 2 = 0 := by
      have e : z * (x - y) ^ 2 + x * (y - z) ^ 2 + y * (z - x) ^ 2 = (x + y + z) * (x * y + y * z + z * x) - 9 * (x * y * z) := by ring
      rw [e, hq, hs]
      ring
    have t1 : 0 ≤ z * (x - y) ^ 2 := by positivity
    have t2 : 0 ≤ x * (y - z) ^ 2 := by positivity
    have t3 : 0 ≤ y * (z - x) ^ 2 := by positivity
    have a1 : z * (x - y) ^ 2 = 0 := by linarith
    have a2 : x * (y - z) ^ 2 = 0 := by linarith
    have b1 : (x - y) ^ 2 = 0 := by
      rcases mul_eq_zero.mp a1 with h | h
      · exact absurd h hz0
      · exact h
    have b2 : (y - z) ^ 2 = 0 := by
      rcases mul_eq_zero.mp a2 with h | h
      · exact absurd h hx0
      · exact h
    have d1 : x - y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp b1
    have d2 : y - z = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp b2
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
