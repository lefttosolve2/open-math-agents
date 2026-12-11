import OMAStatements.S_mse_394532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_394532.main := by
  intro a b c ha hb hc habc h
  have e : (1 / a + 1 / b + 1 / c - 1 / (a + b + c)) * (a * b * c * (a + b + c)) = (a + b) * (b + c) * (c + a) := by
    first
    | (field_simp; ring)
    | field_simp
  rw [h, sub_self, zero_mul] at e
  have hodd : Odd 2013 := ⟨1006, by norm_num⟩
  rcases mul_eq_zero.mp e.symm with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · have hb' : b ^ 2013 = -a ^ 2013 := by
        rw [show b = -a by linarith, Odd.neg_pow hodd]
      rw [hb', div_neg]
      ring
    · have hc' : c ^ 2013 = -b ^ 2013 := by
        rw [show c = -b by linarith, Odd.neg_pow hodd]
      rw [hc', div_neg]
      ring
  · have hc' : c ^ 2013 = -a ^ 2013 := by
      rw [show c = -a by linarith, Odd.neg_pow hodd]
    rw [hc', div_neg]
    ring
