import OMAStatements.S_mo_52143
import Mathlib

open OMA.S_mo_52143

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2 u
  have hs : d₁ + d₂ ≠ 0 := by positivity
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y hxy => ?_⟩
  · exact (((((hasDerivAt_pow 2 x).add_const (y^2)).sub_const 1).const_mul c).div_const
      (2*(d₁+d₂))).congr_deriv (by
        rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]
        push_cast
        first | (field_simp; ring1) | field_simp)
  · exact (((((hasDerivAt_pow 2 y).const_add (x^2)).sub_const 1).const_mul c).div_const
      (2*(d₁+d₂))).congr_deriv (by
        rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]
        push_cast
        first | (field_simp; ring1) | field_simp)
  · first | (field_simp; ring1) | field_simp
  · exact (((hasDerivAt_id x).const_mul c).div_const (d₁+d₂)).congr_deriv (by simp)
  · exact (((hasDerivAt_id y).const_mul c).div_const (d₁+d₂)).congr_deriv (by simp)
  · simp only [u]
    rw [hxy]
    simp
