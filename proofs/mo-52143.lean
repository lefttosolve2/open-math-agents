import OMAStatements.S_mo_52143
import Mathlib

open OMA.S_mo_52143


theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2 u
  have hd : 0 < d₁ + d₂ := by linarith
  have hd2 : 2 * (d₁ + d₂) ≠ 0 := (mul_pos two_pos hd).ne'
  simp only [u]
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y h => ?_⟩
  · have := ((((hasDerivAt_pow 2 x).add_const (y^2)).sub_const 1).const_mul c).div_const (2*(d₁+d₂))
    exact this.congr_deriv (by
      simp only [Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one]
      rw [div_eq_div_iff hd2 hd.ne']; ring)
  · have := ((((hasDerivAt_pow 2 y).const_add (x^2)).sub_const 1).const_mul c).div_const (2*(d₁+d₂))
    exact this.congr_deriv (by
      simp only [Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one]
      rw [div_eq_div_iff hd2 hd.ne']; ring)
  · rw [← add_mul, mul_div_assoc', mul_div_cancel_left₀ c hd.ne']
  · exact (((hasDerivAt_id' x).const_mul c).div_const (d₁+d₂)).congr_deriv (by rw [mul_one])
  · exact (((hasDerivAt_id' y).const_mul c).div_const (d₁+d₂)).congr_deriv (by rw [mul_one])
  · rw [h, sub_self, mul_zero, zero_div]
