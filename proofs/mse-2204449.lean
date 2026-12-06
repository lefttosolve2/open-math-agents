import OMAStatements.S_mse_2204449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2204449.main := by
  rintro ⟨x, y⟩ hx ⟨u, v⟩ hu h
  have hx' : 0 < x := hx
  have hu' : 0 < u := hu
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : (x ^ 2 + y ^ 2) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by
    linear_combination (x ^ 2 - y ^ 2 + u ^ 2 - v ^ 2) * h1 + (2 * x * y + 2 * u * v) * h2
  have h4 : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2 :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h3
  have hxu : x = u := (pow_left_inj₀ hx'.le hu'.le two_ne_zero).mp (by linarith)
  subst hxu
  have hyv : y = v := mul_left_cancel₀ (mul_pos two_pos hx').ne' h2
  rw [hyv]
