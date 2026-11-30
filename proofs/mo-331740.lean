import OMAStatements.S_mo_331740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331740.main := by
  intro a b
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by rw [mul_comm x a, mul_comm y b]; exact h⟩
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by rw [mul_comm a x, mul_comm b y]; exact h⟩
