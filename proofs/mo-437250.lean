import OMAStatements.S_mo_437250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb h₁ h₂
  have h : b₁ * (w₁^(q^n) * w₂^(q^m) - w₁^(q^m) * w₂^(q^n)) = 0 := by
    linear_combination h₁ * w₂^(q^m) - h₂ * w₂^(q^n)
  have hz : w₁^(q^n) * w₂^(q^m) - w₁^(q^m) * w₂^(q^n) = 0 :=
    (mul_eq_zero.mp h).resolve_left hb
  exact sub_eq_zero.mp hz
